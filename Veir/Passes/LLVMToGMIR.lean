module

public import Veir.Pass
import all Veir.DataLayout.RISCV64
import all Veir.Interfaces.DataLayoutInterfaces
import all Veir.Dialects.LLVM.OpInfo
import Veir.Interfaces.ConstantLikeInterfaces
import Veir.Interfaces.FunctionInterfaces
import all Veir.Passes.InstructionSelection.Common
import Veir.Passes.LLVMToGMIR.Aggregates
import Veir.Passes.LLVMToGMIR.Branches
import Veir.Passes.LLVMToGMIR.Switches
import Veir.Passes.Matching
import Veir.Passes.DCE.dce
import all Veir.PatternRewriter.Puddle.Frontend.Builders
import Veir.PatternRewriter.Puddle.Execution.InPlace
import all Veir.OpCode

namespace Veir

/-!
  # LLVMToGMIR pass

  This file replicates LLVM's GlobalISel IRTranslator pass.

  All properties on LLVM IR operations are carried over to gMIR, similar to
  upstream's `MachineInstr::copyFlagsFromInstruction`

  This lowering differs from the upstream implementation in the following ways:
  - Upstream converts all poison values to undef values; we only have poison but no undef, and
    translate `llvm.mlir.poison` to `g_poison`, which LLVM is introducing to replace undef.
    `llvm.mlir.undef` becomes `g_freeze` of `g_poison`, which refines it.
  - Some information represented as operation properties (e.g. the icmp condition code) is
    represented as special operands in upstream gMIR. This includes all operands with type `immediate`
    or `unknown` in upstream's llvm/include/llvm/Target/GenericOpcodes.td.
  - GEP indices are normalized here, but GEP address arithmetic remains in the LLVM dialect
    until instruction selection. The currently supported pointer index width is 64 bits.
  - Only naturally aligned loads and stores of `i1`/`i8`/`i16`/`i32`/`i64` and pointers become
    `g_load` and `g_store`; the others stay in the LLVM dialect (see `memOperand?`). We do not
    support misaligned loads and stores. As in LLVM, an `i1` access has a 1-bit memory size.
    TODO: Translate odd-sized ones once the legalizer can split them, as LLVM's `lowerLoad` and
    `lowerStore`.
  - Only arrays of integers or pointers are split into their elements, and only in the cases
    clang's coercion of small structs passed by value needs (see `splitAggregates`).
  - A static alloca is lowered directly to `riscv_stack.alloca` rather than to a frame index,
    using the RISC-V 64 data layout; this is the one target-specific lowering here.
-/

/-! ## Lowering Patterns -/

namespace LLVMToGMIR

open Puddle.Scoped Puddle.Frontend

abbrev Lowering := MatchM Rewrite

private abbrev PropHandle (op : OpCode) := Puddle.Handle OpCode (.prop op)
private abbrev TypeHandle := Puddle.Handle OpCode .type

/-- Transform the matched properties while changing the opcode they belong to. -/
private def convertProps {src : OpCode} (dst : OpCode) (p : Property src)
    (convert : propertiesOf src → Option (propertiesOf dst)) : CreateM (Property dst) :=
  native (I := PropHandle src) (O := PropHandle dst) p convert

private def intOfByte (t : Ty) : CreateM Ty :=
  native (I := TypeHandle) (O := TypeHandle) t TypeAttr.intOfByte?

/--
  GMIR lowerings with Puddle for binary operations on values that gMIR can represent, i.e. whose
  types have an `LLT`. (This is intended to guard against matching byte type operands.)
-/
def lowerBinop (lOp : Llvm) (gOp : GMIR)
    (h : propertiesOf (OpCode.llvm lOp) = propertiesOf (OpCode.gmir gOp) := by rfl) : Lowering := do
  let lhsType ← typeOf TypeAttr fun t => (LLT.ofType? t).isSome
  let rhsType ← typeOf TypeAttr fun t => (LLT.ofType? t).isSome
  let resultType ← typeOf TypeAttr fun t => (LLT.ofType? t).isSome
  let lhs ← value lhsType
  let rhs ← value rhsType
  let r := root (.llvm lOp) [lhs, rhs] [resultType]
  rewriteRoot r do
    let props ← convertProps (.gmir gOp) r.properties (fun p => some (cast h p))
    let result ← createOp (.gmir gOp) [lhs, rhs] [resultType] props
    replace [result.get 0]

def g_add := pattern (lowerBinop .add .g_add)

def g_sub := pattern (lowerBinop .sub .g_sub)

def g_icmp := pattern (lowerBinop .icmp .g_icmp)

def g_and := pattern (lowerBinop .and .g_and)

def g_or := pattern (lowerBinop .or .g_or)

def g_xor := pattern (lowerBinop .xor .g_xor)

def g_shl := pattern (lowerBinop .shl .g_shl)

def g_lshr := pattern (lowerBinop .lshr .g_lshr)

def g_ashr := pattern (lowerBinop .ashr .g_ashr)

def g_mul := pattern (lowerBinop .mul .g_mul)

def g_smulh := pattern (lowerBinop .intr__smulh .g_smulh)

def g_umulh := pattern (lowerBinop .intr__umulh .g_umulh)

def g_sdiv := pattern (lowerBinop .sdiv .g_sdiv)

def g_udiv := pattern (lowerBinop .udiv .g_udiv)

def g_srem := pattern (lowerBinop .srem .g_srem)

def g_urem := pattern (lowerBinop .urem .g_urem)

/--
  GMIR lowerings with Puddle for unary operations on values that gMIR can represent, whose
  properties satisfy `guard` and are converted with `convert`.
-/
def lowerUnop (lOp : Llvm) (gOp : GMIR)
    (convert : propertiesOf (OpCode.llvm lOp) → propertiesOf (OpCode.gmir gOp))
    (guard : propertiesOf (OpCode.llvm lOp) → Bool := fun _ => true) : Lowering := do
  let operandType ← typeOf TypeAttr fun t => (LLT.ofType? t).isSome
  let resultType ← typeOf TypeAttr fun t => (LLT.ofType? t).isSome
  let operand ← value operandType
  let r := root (.llvm lOp) [operand] [resultType] guard
  rewriteRoot r do
    let props ← convertProps (.gmir gOp) r.properties (fun p => some (convert p))
    let result ← createOp (.gmir gOp) [operand] [resultType] props
    replace [result.get 0]

/- As in LLVM, a `ctlz`/`cttz` whose zero input is poison becomes a `_zero_poison` count. -/
def g_ctlz := pattern (lowerUnop .intr__ctlz .g_ctlz (fun _ => ()) (!·.is_zero_poison))

def g_cttz := pattern (lowerUnop .intr__cttz .g_cttz (fun _ => ()) (!·.is_zero_poison))

def g_ctlz_zero_poison :=
  pattern (lowerUnop .intr__ctlz .g_ctlz_zero_poison (fun _ => ()) (·.is_zero_poison))

def g_cttz_zero_poison :=
  pattern (lowerUnop .intr__cttz .g_cttz_zero_poison (fun _ => ()) (·.is_zero_poison))

def g_ctpop := pattern (lowerUnop .intr__ctpop .g_ctpop id)

def g_bswap := pattern (lowerUnop .intr__bswap .g_bswap id)

def g_bitreverse := pattern (lowerUnop .intr__bitreverse .g_bitreverse id)

def g_smax := pattern (lowerBinop .intr__smax .g_smax)

def g_smin := pattern (lowerBinop .intr__smin .g_smin)

def g_umax := pattern (lowerBinop .intr__umax .g_umax)

def g_umin := pattern (lowerBinop .intr__umin .g_umin)

/- LLVM translates `abs` to `G_ABS` and drops `is_int_min_poison`, which `g_abs` refines. -/
def g_abs := pattern (lowerUnop .intr__abs .g_abs fun _ => ())

def g_saddsat := pattern (lowerBinop .intr__sadd__sat .g_saddsat)

def g_uaddsat := pattern (lowerBinop .intr__uadd__sat .g_uaddsat)

def g_ssubsat := pattern (lowerBinop .intr__ssub__sat .g_ssubsat)

def g_usubsat := pattern (lowerBinop .intr__usub__sat .g_usubsat)

def g_sshlsat := pattern (lowerBinop .intr__sshl__sat .g_sshlsat)

def g_ushlsat := pattern (lowerBinop .intr__ushl__sat .g_ushlsat)

/--
  `llvm.intr.scmp`/`llvm.intr.ucmp` -> `g_scmp`/`g_ucmp`, as LLVM's `IRTranslator`. Only operands
  and results of at most 64 bits are translated; wider ones stay in the LLVM dialect.
-/
def lowerThreeWayCmp (lOp : Llvm) (gOp : GMIR) : Lowering := do
  let operandType ← typeOf IntegerType (·.bitwidth ≤ 64)
  let resultType ← typeOf IntegerType (·.bitwidth ≤ 64)
  let lhs ← value operandType
  let rhs ← value operandType
  let r := root (.llvm lOp) [lhs, rhs] [resultType]
  rewriteRoot r do
    let result ← createOp (.gmir gOp) [lhs, rhs] [resultType]
    replace [result.get 0]

def g_scmp := pattern (lowerThreeWayCmp .intr__scmp .g_scmp)

def g_ucmp := pattern (lowerThreeWayCmp .intr__ucmp .g_ucmp)

/--
  `llvm.intr.fshl`/`llvm.intr.fshr` -> `g_fshl`/`g_fshr`, except for `i32` and `i64`: instruction
  selection still matches those widths in the LLVM dialect (as rotates or LLVM's
  `expandFunnelShift`), while the legalizer lowers the other widths to shifts.
-/
def lowerFunnelShift (lOp : Llvm) (gOp : GMIR) : Lowering := do
  let type ← typeOf IntegerType
    fun t => t.bitwidth ≠ 32 && t.bitwidth ≠ 64
  let x ← value type
  let y ← value type
  let z ← value type
  let r := root (.llvm lOp) [x, y, z] [type]
  rewriteRoot r do
    let result ← createOp (.gmir gOp) [x, y, z] [type]
    replace [result.get 0]

def g_fshl := pattern (lowerFunnelShift .intr__fshl .g_fshl)

def g_fshr := pattern (lowerFunnelShift .intr__fshr .g_fshr)

/-- Whether `type` is an integer or a pointer type. -/
private def isIntegerOrPointer (type : TypeAttr) : Bool :=
  type.val matches .integerType _ | .llvmPointerType _

/--
  `llvm.select` -> `g_select`, as in LLVM's `IRTranslator::translateSelect`. The `i1` condition
  selects as `g_select` does, see `Data.GMIR.selectNonzero_one`. The values are integers or
  pointers.
-/
def lowerSelect : Lowering := do
  let condType ← typeOf IntegerType (·.bitwidth = 1)
  let type ← typeOf TypeAttr isIntegerOrPointer
  let cond ← value condType
  let tval ← value type
  let fval ← value type
  let r := root (.llvm .select) [cond, tval, fval] [type]
  rewriteRoot r do
    let result ← createOp (.gmir .g_select) [cond, tval, fval] [type]
    replace [result.get 0]

def g_select := pattern lowerSelect

/--
  GMIR lowerings with Puddle for integer casts.
-/
def lowerIntegerCast (lOp : Llvm) (gOp : GMIR)
    (h : propertiesOf (OpCode.llvm lOp) = propertiesOf (OpCode.gmir gOp) := by rfl) : Lowering := do
  let operandType ← typeOf IntegerType
  let resultType ← typeOf IntegerType
  let operand ← value operandType
  let r := root (.llvm lOp) [operand] [resultType]
  rewriteRoot r do
    let props ← convertProps (.gmir gOp) r.properties (fun p => some (cast h p))
    let result ← createOp (.gmir gOp) [operand] [resultType] props
    replace [result.get 0]

def g_sext := pattern (lowerIntegerCast .sext .g_sext)

def g_zext := pattern (lowerIntegerCast .zext .g_zext)

def g_trunc := pattern (lowerIntegerCast .trunc .g_trunc)

/--
  Normalize dynamic GEP indices to the current 64-bit pointer index type, as in
  LLVM's `IRTranslator::translateGetElementPtr`: sign-extend narrower indices
  and truncate wider ones before scaling them. Rewrite a dynamic index that is a
  constant as an `i64` constant instead. Preserve constant indices and GEP flags. Plain truncation may refine poison from a violated GEP no-wrap flag.
-/
private def normalizeGEPIndices : LocalRewritePattern OpCode := fun ctx op => do
  let some (ptr, indices, props) := matchGetelementptrIndices op ctx.raw | return (ctx, none)
  let mut ctx := ctx
  let mut ops := #[]
  let mut operands := #[ptr]
  for index in indices do
    if let .integerType type := (index.getType! ctx.raw).val then
      if type.bitwidth ≠ 0 && type.bitwidth ≠ 64 then
        /- Fold a constant index into an `i64` `g_constant`, so that load/store selection can
           still fold it into the access's immediate offset. -/
        let constant := matchConstantIntVal index ctx.raw <|> matchGConstantIntVal index ctx.raw
        let (ctx', castOp) ← if let some value := constant then
            WfRewriter.createOp! ctx GMIR.g_constant #[IntegerType.signless 64] #[] #[] #[]
                (GMIRConstantProperties.mk (.ofInt (BitVec.ofInt 64 value).toInt (.signless 64)))
                none
          else if type.bitwidth < 64 then
            WfRewriter.createOp! ctx GMIR.g_sext #[IntegerType.signless 64]
                #[index] #[] #[] () none
          else
            WfRewriter.createOp! ctx GMIR.g_trunc #[IntegerType.signless 64]
                #[index] #[] #[] (NswNuwProperties.mk false false) none
        ctx := ctx'
        ops := ops.push castOp
        operands := operands.push (castOp.getResult 0)
        continue
    operands := operands.push index
  if ops.isEmpty then return (ctx, none)
  let (ctx', gep) ← WfRewriter.createOp! ctx Llvm.getelementptr (op.getResultTypes! ctx.raw)
      operands #[] #[] props none
  return (ctx', some (ops.push gep, #[gep.getResult 0]))

/--
  The properties of the fixed RISC-V stack object for the `llvm.alloca` `op`, or `none` if it is
  not a constant-count allocation in the entry block of its function, or its size or alignment
  does not fit the object. The checks on its own opcode, operand and result counts, `inalloca`,
  and result type are made by `lowerStaticAlloca_pattern`.
-/
private def staticAllocaProperties? (ctx : IRContext OpCode) (op : OperationPtr) :
    Option RISCVStackAllocaProperties := do
  let properties := op.getProperties! ctx Llvm.alloca
  let some parentOp := op.getParentOp! ctx | none
  let some funcOp := FunctionOp.of? parentOp ctx | none
  let some entry := funcOp.getEntryBlock? | none
  if (op.getParent! ctx) != some entry then none
  let some (.int _ (.val count)) := (op.getOperands! ctx)[0]!.constantValue ctx | none
  let some layout := DataLayout.riscv64.query properties.elem_type.val | none
  let size := count.toNat * layout.allocSize
  /- Do not silently wrap the fixed object's size to a signed 64-bit value. -/
  if size >= 2 ^ 63 then none
  let alignment : Int := if properties.alignment.value = 0 then layout.preferredAlignment
    else properties.alignment.value
  if !isValidLLVMAlignment alignment || alignment >= 2 ^ 63 then none
  return { size := BitVec.ofNat 64 size
           alignment := BitVec.ofInt 64 alignment }

/--
  Lower a constant-count entry-block allocation to a fixed RISC-V stack object, as
  `IRTranslator` turns a static alloca into a frame index. Dynamic allocations and
  `inalloca` need additional stack-lifetime support in the backend. This must run before
  legalization, which can hide a narrow constant count behind `g_trunc`.
-/
private def lowerStaticAlloca_pattern : Lowering := do
  let countType ← typeOf TypeAttr
  let resultType ← typeOf TypeAttr
    fun t => t.val matches .llvmPointerType _
  let count ← value countType
  let r := root (.llvm .alloca) [count] [resultType]
    fun props => !props.inalloca
  let props ← inspectOperation (O := PropHandle (.riscv_stack .alloca)) r.op staticAllocaProperties?
  rewriteRoot r do
    let regType ← createType (RegisterType.mk .int none)
    let stackOp ← createOp (.riscv_stack .alloca) [] [regType] props
    let result ← createOp (.builtin .unrealized_conversion_cast)
      [stackOp.get 0] [resultType]
    replace [result.get 0]

private def lowerStaticAlloca := pattern lowerStaticAlloca_pattern

/--
  The memory operand of a load or store of `type`, if it is a naturally aligned access of an `i8`,
  `i16`, `i32`, `i64` or pointer (see `memAccessWidth?`), or an access of an `i1`. As in LLVM's
  IRTranslator, the memory size of an `i1` access is 1 bit. The legalizer lowers an `i1` store to a
  byte store, while an `i1` load stays legal and is selected as `lbu` (see `riscv64LegalizerInfo`).
  A missing alignment is the ABI one. Byte
  accesses are not translated, since gMIR would lose their per-bit poison (LLVM lowers them to
  `G_LOAD` and `G_STORE` anyway, see LangRef's byte type). They were not selected from our LLVM
  dialect either.
-/
def memOperand? (type : TypeAttr) (alignment : IntegerAttr) (syncscope : Option StringAttr)
    (volatile_ nontemporal invariant : Bool) : Option MachineMemOperand := do
  let (width, size) ← match type.val with
    | .integerType ⟨1, _⟩ => some (1, 1)
    | _ => (memAccessWidth? type).map fun width => (width, 8 * width)
  -- Only atomic accesses have a `syncscope`; we do not model them.
  guard syncscope.isNone
  let alignment ← if alignment.value = 0
    then (DataLayout.riscv64.query type.val).map (·.abiAlignment)
    else some alignment.value.toNat
  guard (width ≤ alignment)
  return { size := .ofNat 64 size, alignment := .ofNat 64 alignment, volatile_,
           nontemporal, invariant }

/-- The memory operand of the `g_load` for an `llvm.load` of `type` (see `memOperand?`). -/
def loadMemOperand? (type : TypeAttr) (props : LoadProperties) : Option MachineMemOperand :=
  memOperand? type props.alignment props.syncscope props.volatile_ props.nontemporal
    props.invariant

/-- What `loadMemOperand?` accepts, and the memory operand it builds. -/
theorem loadMemOperand?_some {type : TypeAttr} {props : LoadProperties} {mmo : MachineMemOperand}
    (h : loadMemOperand? type props = some mmo) :
    mmo.alignment.toNat = Llvm.accessAlignment .riscv64 props.alignment type.val % 2 ^ 64 ∧
    ((∃ w s, (w = 1 ∨ w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) ∧
        type.val = .integerType ⟨w, s⟩ ∧ mmo.size.toNat = w) ∨
     (∃ p, type.val = .llvmPointerType p ∧ mmo.size.toNat = 64)) := by
  obtain ⟨t, ht⟩ := type
  simp only [loadMemOperand?, memOperand?, memAccessWidth?] at h
  cases t
  case integerType it =>
    obtain ⟨w, sg⟩ := it
    by_cases h1 : w = 1
    · subst h1
      simp [Option.bind_eq_some_iff, DataLayout.riscv64,
        DataLayout.queryRISCV64, DataLayout.scalarInfo, DataLayout.rv64IntegerAlignment,
        Llvm.accessAlignment, DataLayout.getTypeABIAlignment, -Attribute.integerType_eq_of,
        -Attribute.llvmPointerType_eq_of] at h ⊢
      split at h <;> simp [guard, failure, Option.bind_eq_some_iff] at h <;> grind
    · split at h
      · grind
      · simp [Option.bind_eq_some_iff, DataLayout.getTypeSize, DataLayout.riscv64,
          DataLayout.queryRISCV64, DataLayout.scalarInfo, DataLayout.rv64IntegerAlignment,
          Llvm.accessAlignment, DataLayout.getTypeABIAlignment, -Attribute.integerType_eq_of,
          -Attribute.llvmPointerType_eq_of] at h ⊢
        obtain ⟨a, b, ⟨hw8, sz, ⟨_, ⟨hw0, rfl⟩, rfl⟩, hsz, rfl, rfl⟩, -, h⟩ := h
        simp [guard, failure] at hw8 hsz
        have hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := by omega
        rcases hw with rfl | rfl | rfl | rfl <;>
          (split at h <;> simp [guard, failure, Option.bind_eq_some_iff] at h <;> grind)
  case llvmPointerType pt =>
    simp [Option.bind_eq_some_iff, DataLayout.getTypeSize, DataLayout.riscv64,
      DataLayout.queryRISCV64, DataLayout.scalarInfo, Llvm.accessAlignment,
      DataLayout.getTypeABIAlignment, -Attribute.integerType_eq_of,
      -Attribute.llvmPointerType_eq_of] at h ⊢
    obtain ⟨a, b, ⟨-, rfl, rfl⟩, -, h⟩ := h
    split at h <;> simp [guard, failure, Option.bind_eq_some_iff] at h <;> grind
  all_goals grind

/-- The `g_load` of an integer reads as many bits as the integer has. -/
theorem loadMemOperand?_size {type : TypeAttr} {props : LoadProperties} {mmo : MachineMemOperand}
    (h : loadMemOperand? type props = some mmo) (w : Nat) (s : IntegerType.Signedness)
    (ht : type.val = .integerType ⟨w, s⟩) : mmo.size.toNat = w := by
  grind [loadMemOperand?_some h]

/-- The memory operand of the `g_store` for an `llvm.store` of a value of `type` (see
  `memOperand?`). -/
def storeMemOperand? (type : TypeAttr) (props : StoreProperties) : Option MachineMemOperand :=
  memOperand? type props.alignment props.syncscope props.volatile_ props.nontemporal false

/-- `llvm.load` -> `gmir.g_load`, for the loads `loadMemOperand?` accepts. -/
def lowerLoad_pattern : Lowering := do
  let addrType ← typeOf TypeAttr
  let resultType ← typeOf TypeAttr
  let addr ← value addrType
  let r := root (.llvm .load) [addr] [resultType]
  matchNative (resultType, r.properties)
    fun (type, props) => (loadMemOperand? type props).isSome
  rewriteRoot r do
    let mmo ← native (I := TypeHandle × PropHandle (.llvm .load))
      (O := PropHandle (.gmir .g_load)) (resultType.pair r.properties)
      fun (type, props) => loadMemOperand? type props
    let result ← createOp (.gmir .g_load) [addr] [resultType] mmo
    replace [result.get 0]

def g_load := pattern lowerLoad_pattern

/-- `llvm.store` -> `gmir.g_store`, for the stores `storeMemOperand?` accepts. -/
def lowerStore_pattern : Lowering := do
  let valueType ← typeOf TypeAttr
  let addrType ← typeOf TypeAttr
  let stored ← value valueType
  let addr ← value addrType
  let r := root (.llvm .store) [stored, addr] []
  matchNative (valueType, r.properties)
    fun (type, props) => (storeMemOperand? type props).isSome
  rewriteRoot r do
    let mmo ← native (I := TypeHandle × PropHandle (.llvm .store))
      (O := PropHandle (.gmir .g_store)) (valueType.pair r.properties)
      fun (type, props) => storeMemOperand? type props
    let _ ← createOp (.gmir .g_store) [stored, addr] [] mmo
    replace []

def g_store := pattern lowerStore_pattern

/-- `llvm.mlir.constant` (integer) -> `gmir.g_constant`. -/
def lowerIntegerConstant : Lowering := do
  let resultType ← typeOf IntegerType
  let r := root (.llvm .mlir__constant) [] [resultType]
    (fun props => props.value matches .integer _)
  rewriteRoot r do
    let props ← convertProps (.gmir .g_constant) r.properties fun props =>
      match props.value with
      | .integer value => some (GMIRConstantProperties.mk value)
      | _ => none
    let result ← createOp (.gmir .g_constant) [] [resultType] props
    replace [result.get 0]

def g_constant := pattern lowerIntegerConstant

/-- `llvm.mlir.zero` (integer up to `i64` or pointer) -> `gmir.g_constant 0`. -/
def lowerZero : Lowering := do
  let resultType ← typeOf TypeAttr fun t =>
    match LLT.ofType? t with
    | some (.scalar width) => width ≤ 64
    | some (.pointer _) => true
    | some (.float _) | none => false
  let r := root (.llvm .mlir__zero) [] [resultType]
  rewriteRoot r do
    let props ← native (I := TypeHandle) (O := PropHandle (.gmir .g_constant)) resultType
      fun type => do
        let valueType ← match type.val with
          | .integerType t => some t
          | .llvmPointerType _ => some (IntegerType.signless 64)
          | _ => none
        return { value := .ofInt 0 valueType }
    let result ← createOp (.gmir .g_constant) [] [resultType] props
    replace [result.get 0]

def g_zero := pattern lowerZero

/--
  `llvm.mlir.poison` (integer or pointer) -> `gmir.g_poison`, as LLVM's IRTranslator turns poison
  of any type into `G_IMPLICIT_DEF`. Byte poison is translated by `lowerBytePoison`.
-/
def lowerPoison : Lowering := do
  let resultType ← typeOf TypeAttr isIntegerOrPointer
  let r := root (.llvm .mlir__poison) [] [resultType]
  rewriteRoot r do
    let result ← createOp (.gmir .g_poison) [] [resultType]
    replace [result.get 0]

def g_poison := pattern lowerPoison

/--
  `llvm.mlir.undef` (integer) -> `gmir.g_freeze` of a `gmir.g_poison`. gMIR has no undef: a frozen
  poison is one arbitrary but fixed value, which refines undef's fresh arbitrary value at every use.
  LLVM's IRTranslator instead turns undef into `G_IMPLICIT_DEF`, like poison.
-/
def lowerUndef : Lowering := do
  let type ← typeOf IntegerType
  let r := root (.llvm .mlir__undef) [] [type]
  rewriteRoot r do
    let poison ← createOp (.gmir .g_poison) [] [type]
    let result ← createOp (.gmir .g_freeze) [poison.get 0] [type]
    replace [result.get 0]

def g_undef := pattern lowerUndef

/-- `llvm.mlir.addressof` -> `gmir.g_global_value`. -/
def lowerAddressof : Lowering := do
  let resultType ← typeOf TypeAttr
  let r := root (.llvm .mlir__addressof) [] [resultType]
  rewriteRoot r do
    let props ← convertProps (.gmir .g_global_value) r.properties some
    let result ← createOp (.gmir .g_global_value) [] [resultType] props
    replace [result.get 0]

def g_global_value := pattern lowerAddressof

/-- `llvm.freeze` (integer) -> `gmir.g_freeze`. -/
def lowerIntegerFreeze : Lowering := do
  let type ← typeOf IntegerType
  let x ← value type
  let r := root (.llvm .freeze) [x] [type]
  rewriteRoot r do
    let result ← createOp (.gmir .g_freeze) [x] [type]
    replace [result.get 0]

def g_freeze := pattern lowerIntegerFreeze

/-- `llvm.ptrtoint` (pointer to `i64`) -> `gmir.g_ptrtoint`. Other widths stay in LLVM. -/
def lowerPtrToInt : Lowering := do
  let operandType ← typeOf LLVM.PointerType
  let resultType ← typeOf IntegerType (·.bitwidth = 64)
  let operand ← value operandType
  let r := root (.llvm .ptrtoint) [operand] [resultType]
  rewriteRoot r do
    let result ← createOp (.gmir .g_ptrtoint) [operand] [resultType]
    replace [result.get 0]

def g_ptrtoint := pattern lowerPtrToInt

/-- `llvm.inttoptr` (`i64` to pointer) -> `gmir.g_inttoptr`. Other widths stay in LLVM. -/
def lowerIntToPtr : Lowering := do
  let operandType ← typeOf IntegerType (·.bitwidth = 64)
  let resultType ← typeOf LLVM.PointerType
  let operand ← value operandType
  let r := root (.llvm .inttoptr) [operand] [resultType]
  rewriteRoot r do
    let result ← createOp (.gmir .g_inttoptr) [operand] [resultType]
    replace [result.get 0]

def g_inttoptr := pattern lowerIntToPtr

/--
  `llvm.trunc` on bytes -> `gmir.g_trunc` on integers of the same widths, between
  `builtin.unrealized_conversion_cast`s.
  LLVM converts all byte types to integer types of the same width when translating to gMIR
  (see `getLLTForType`); this mirrors that conversion.
  The `g_trunc` has no `nsw` or `nuw` flag: `llvm.trunc` ignores them on bytes, and a `g_trunc`
  that kept them would be poison where the `trunc` of the byte is not.
-/
def lowerByteTrunc : Lowering := do
  let operandType ← typeOf LLVM.ByteType
  let resultType ← typeOf LLVM.ByteType
  let operand ← value operandType
  let r := root (.llvm .trunc) [operand] [resultType]
  rewriteRoot r do
    let intOperandType ← intOfByte operandType
    let intResultType ← intOfByte resultType
    let castOp ← createOp (.builtin .unrealized_conversion_cast)
      [operand] [intOperandType]
    let newOp ← createOp (.gmir .g_trunc) [castOp.get 0]
      [intResultType] (.literal { nsw := false, nuw := false })
    let result ← createOp (.builtin .unrealized_conversion_cast) [newOp.get 0]
      [resultType]
    replace [result.get 0]

/--
  `llvm.mlir.poison` (byte) -> `gmir.g_poison` on the integer of the same width, cast back to the
  byte type, as in `lowerByteTrunc`. An integer poison casts to a wholly poison byte
  (see `LLVM.Byte.fromInt`).
-/
def lowerBytePoison : Lowering := do
  let resultType ← typeOf LLVM.ByteType
  let r := root (.llvm .mlir__poison) [] [resultType]
  rewriteRoot r do
    let intType ← intOfByte resultType
    let poison ← createOp (.gmir .g_poison) [] [intType]
    let result ← createOp (.builtin .unrealized_conversion_cast) [poison.get 0]
      [resultType]
    replace [result.get 0]

def g_bytePoison := pattern lowerBytePoison

def g_truncByte := pattern lowerByteTrunc

/--
  A shift of a byte by an integer amount -> `gOp` on the integer of the same width, between
  `builtin.unrealized_conversion_cast`s, as in `lowerByteTrunc`.
-/
def lowerByteShift (lOp : Llvm) (gOp : GMIR)
    (h : propertiesOf (OpCode.llvm lOp) = propertiesOf (OpCode.gmir gOp) := by rfl) : Lowering := do
  let byteType ← typeOf LLVM.ByteType
  let amountType ← typeOf IntegerType
  let byte ← value byteType
  let amount ← value amountType
  let r := root (.llvm lOp) [byte, amount] [byteType]
  rewriteRoot r do
    let intType ← intOfByte byteType
    let castOp ← createOp (.builtin .unrealized_conversion_cast)
      [byte] [intType]
    let props ← convertProps (.gmir gOp) r.properties (fun p => some (cast h p))
    let newOp ← createOp (.gmir gOp) [castOp.get 0, amount]
      [intType] props
    let result ← createOp (.builtin .unrealized_conversion_cast) [newOp.get 0]
      [byteType]
    replace [result.get 0]

def g_shlByte := pattern (lowerByteShift .shl .g_shl)

def g_lshrByte := pattern (lowerByteShift .lshr .g_lshr)

/--
  Whether `opType` and `resType` are a byte and an integer type of the same width. As in the
  verifier of `llvm.bitcast` (`checkIsNonNullIntegerType`), the integer is signless and not `i0`.
-/
def isByteIntBitcast (opType resType : TypeAttr) : Bool :=
  match opType.val, resType.val with
  | .byteType b, .integerType i | .integerType i, .byteType b =>
    b.bitwidth = i.bitwidth && i.bitwidth ≠ 0 && i.signedness = .signless
  | _, _ => false

/--
  `llvm.bitcast` between a byte and an integer of the same width -> `builtin.unrealized_conversion_cast`.
  LLVM reuses the source register for these (see `translateBitCast`).
-/
def lowerByteIntBitcast : Lowering := do
  let operandType ← typeOf TypeAttr
  let resultType ← typeOf TypeAttr
  let operand ← value operandType
  let r := root (.llvm .bitcast) [operand] [resultType]
  matchNative (operandType, resultType)
    fun (operandType, resultType) => isByteIntBitcast operandType resultType
  rewriteRoot r do
    let result ← createOp (.builtin .unrealized_conversion_cast) [operand] [resultType]
    replace [result.get 0]

def byteIntBitcast := pattern lowerByteIntBitcast

/-- Remove the outer cast of an integer-to-byte-to-integer round trip.
The final DCE step can then remove the dead inner cast. -/
def intToByteRoundTrip := pattern do
  let inputType ← typeOf TypeAttr
  let interType ← typeOf TypeAttr
  let input ← value inputType
  let parent ← operation (.builtin .unrealized_conversion_cast) [input] [interType]
  let cast := root (.builtin .unrealized_conversion_cast) [parent.res 0] [inputType]
  matchNative (inputType, interType) fun (x, y) => isIntToByteRoundTrip x y
  rewriteRoot cast do replace [input]

/-- Priority within each root opcode follows the original greedy pass. -/
def loweringRules : List PatternDef :=
  [g_add, g_sub, g_icmp, g_select, g_sext, g_zext, g_trunc,
    g_and, g_or, g_xor, g_shl, g_lshr, g_ashr,
    g_mul, g_smulh, g_umulh, g_sdiv, g_udiv, g_srem, g_urem,
    g_bswap, g_bitreverse,
    g_smax, g_smin, g_umax, g_umin, g_scmp, g_ucmp, g_abs, g_fshl, g_fshr,
    g_saddsat, g_uaddsat, g_ssubsat, g_usubsat, g_sshlsat, g_ushlsat,
    g_ctlz, g_cttz, g_ctlz_zero_poison, g_cttz_zero_poison, g_ctpop,
    g_constant, g_zero, g_poison, g_undef, g_bytePoison, g_freeze, g_truncByte,
    g_shlByte, g_lshrByte, byteIntBitcast, lowerStaticAlloca, g_global_value, g_load, g_store,
    g_ptrtoint, g_inttoptr, intToByteRoundTrip]

/-- The alternatives for a single opcode differ in type or properties.
Keep them in one ordered leaf unless a producer test can separate them. -/
def loweringConfig : Many.Config := { strategy := .tree }

-- Reserve slot zero for the cast round trip. Other dialects miss immediately.
@[inline] private def rootSlot : OpCode → Option Nat
  | .llvm c => some (c.ctorIdx + 1)
  | .builtin .unrealized_conversion_cast => some 0
  | _ => none

private def rootCode : Nat → OpCode
  | 0 => .builtin .unrealized_conversion_cast
  | i + 1 => .llvm (Llvm.ofNat i)

private theorem rootCode_slot (c : OpCode) (i : Nat) (h : rootSlot c = some i) :
    rootCode i = c := by
  unfold rootSlot at h
  split at h <;> simp at h <;> subst i <;> simp [rootCode, Llvm.ofNat_ctorIdx]

-- Keep the slot function visible to the inliner at the lookup site.
def loweringIndex :=
  (Many.compileFused loweringRules loweringConfig).toDense ⟨rootSlot, rootCode, rootCode_slot⟩

/-- The index selects the same first matching rule as a sequential search. -/
theorem compile_eq :
    loweringIndex.run = RewritePattern.GreedyRewritePattern
      #[RewritePattern.fromLocalRewrite (Many.ordered (loweringRules.map PatternDef.lower))] := by
  rw [loweringIndex, Many.Fused.toDense_eq, Many.fused_eq]

/-- An in-place step has a matching single-operation allocation in the
ordered rules. All other steps use the original greedy semantics. -/
theorem inPlace_correct (rw : PatternRewriter OpCode) (op : OperationPtr)
    (h : op.InBounds rw.ctx.raw) :
    Many.Step (Many.ordered (loweringRules.map PatternDef.lower)) rw op h
      (loweringIndex.runInPlace rw op h) :=
  Many.inPlace_correct loweringRules loweringConfig _ rw op h

/-- Only GEP uses a handwritten rule. Keep its greedy driver off the indexed path. -/
def rewrite : RewritePattern OpCode := fun rw op h =>
  match op.getOpType! rw.ctx.raw with
  | .llvm .getelementptr =>
    RewritePattern.GreedyRewritePattern #[.fromLocalRewrite normalizeGEPIndices] rw op h
  | _ => loweringIndex.runInPlace rw op h

end LLVMToGMIR

/-!
  ## Overflow intrinsics

  The overflow step of the `llvm-to-gmir` pass replaces every
  `llvm.intr.{s,u}{add,sub,mul}.with.overflow` by the gMIR operation with two
  results: the value and the `i1` overflow bit (as LLVM's
  `IRTranslator::translateOverflowIntrinsic`)

  In LLVM IR these intrinsics return a struct `{iN, i1}`, whose fields are read
  with `extractvalue`, and the IRTranslator unfolds a struct value into one virtual
  register per field. We do the same, and replace each `llvm.extractvalue`
  of the struct by the matching result of the gMIR operation.
  These structs and their unfolding are the only supported case at the moment:
  an intrinsic whose struct is used in any other way is left unlowered.

  TODO: write this step as a Puddle pattern, once Puddle supports replacing
    nodes with operations with multiple return values and replacing nodes
    that are not root.
-/

/-- The gMIR operation that computes the two fields of an LLVM overflow intrinsic. -/
@[single_eq]
def Llvm.overflowOpcode? : Llvm → Option GMIR
  | .intr__sadd__with__overflow => some .g_saddo
  | .intr__uadd__with__overflow => some .g_uaddo
  | .intr__ssub__with__overflow => some .g_ssubo
  | .intr__usub__with__overflow => some .g_usubo
  | .intr__smul__with__overflow => some .g_smulo
  | .intr__umul__with__overflow => some .g_umulo
  | _ => none

/-- The gMIR operation that replaces `op`, if `op` is an LLVM overflow intrinsic. -/
def OperationPtr.overflowOpcode? (op : OperationPtr) (ctx : IRContext OpCode) : Option GMIR :=
  match op.getOpType! ctx with
  | .llvm opcode => opcode.overflowOpcode?
  | _ => none

/-- Whether every use of `struct` is an `llvm.extractvalue`. -/
def hasOnlyExtractvalueUses (ctx : IRContext OpCode) (struct : ValuePtr) : Bool := Id.run do
  let mut maybeUse := struct.getFirstUse! ctx
  while let some use := maybeUse do
    if use.op.getOpType! ctx ≠ .llvm .extractvalue then
      return false
    maybeUse := use.getNextUse! ctx
  return true

/--
  Replace every use of `struct`, the result of an overflow intrinsic, by the
  result of `newOp` for the field it reads. Each use must be an
  `llvm.extractvalue` of field `0` or `1`, which is erased. Every step erases an
  operation, so `fuel` is bounded by the number of operations.
-/
def unfoldOverflowStruct (fuel : Nat) (ctx : WfIRContext OpCode) (struct : ValuePtr)
    (newOp : OperationPtr) : Except String (WfIRContext OpCode) :=
  match fuel with
  | 0 => throw "llvm-to-gmir: cannot unfold a with.overflow result"
  | fuel + 1 =>
    match struct.getFirstUse! ctx.raw with
    | none => return ctx
    | some use => do
      let user := use.op
      if user.getOpType! ctx.raw ≠ .llvm .extractvalue then
        throw "llvm-to-gmir: unsupported use of a with.overflow result"
      let props : LLVMPositionProperties := user.getProperties! ctx.raw (OpCode.llvm .extractvalue)
      let field ← match props.position.values with
        | #[0] => pure 0
        | #[1] => pure 1
        | _ => throw "llvm-to-gmir: unsupported position in a with.overflow result"
      let ctx := WfRewriter.replaceValue! ctx (user.getResult 0) (newOp.getResult field)
      unfoldOverflowStruct fuel (WfRewriter.eraseOp! ctx user) struct newOp

/--
  Replace `op` by a gMIR overflow operation if it is an LLVM overflow intrinsic
  on scalar integers, and leave any other operation alone. An intrinsic whose
  result has a use other than an `llvm.extractvalue` (e.g. the struct is returned
  as a whole) is left unlowered. The operations that an earlier step erased are
  skipped.
-/
def convertLLVMOverflowIntrinsic (ctx : WfIRContext OpCode) (op : OperationPtr) :
    Except String (WfIRContext OpCode) := do
  if ¬ op.InBounds ctx.raw then
    return ctx
  let some opcode := op.overflowOpcode? ctx.raw
    | return ctx
  -- The verifier ensures that the intrinsic has two operands and one result.
  let operands := op.getOperands! ctx.raw
  let type := operands[0]!.getType! ctx.raw
  let .integerType _ := type.val
    | throw "llvm-to-gmir: overflow intrinsics are only supported on scalar integers"
  -- Only the `extractvalue`s of the struct can be unfolded: leave the intrinsic otherwise.
  if ¬ hasOnlyExtractvalueUses ctx.raw (op.getResult 0) then
    return ctx
  let fuel := ctx.raw.operations.size
  -- The properties of the six gMIR operations are all `Unit`, which the match shows.
  let created := match opcode with
    | .g_saddo => WfRewriter.createOp! ctx GMIR.g_saddo #[type, IntegerType.signless 1]
        operands #[] #[] () (some (.before op))
    | .g_uaddo => WfRewriter.createOp! ctx GMIR.g_uaddo #[type, IntegerType.signless 1]
        operands #[] #[] () (some (.before op))
    | .g_ssubo => WfRewriter.createOp! ctx GMIR.g_ssubo #[type, IntegerType.signless 1]
        operands #[] #[] () (some (.before op))
    | .g_usubo => WfRewriter.createOp! ctx GMIR.g_usubo #[type, IntegerType.signless 1]
        operands #[] #[] () (some (.before op))
    | .g_smulo => WfRewriter.createOp! ctx GMIR.g_smulo #[type, IntegerType.signless 1]
        operands #[] #[] () (some (.before op))
    | .g_umulo => WfRewriter.createOp! ctx GMIR.g_umulo #[type, IntegerType.signless 1]
        operands #[] #[] () (some (.before op))
    | _ => none
  let some (ctx, newOp) := created
    | throw "llvm-to-gmir: cannot create a gMIR overflow operation"
  let ctx ← unfoldOverflowStruct fuel ctx (op.getResult 0) newOp
  return WfRewriter.eraseOp! ctx op

/--
  Replace every LLVM overflow intrinsic of the module by a gMIR overflow
  operation. The operations to visit are fixed up front, so the operations the
  step creates are not visited.
-/
def convertLLVMOverflowIntrinsics (ctx : WfIRContext OpCode) :
    Except String (WfIRContext OpCode) :=
  ctx.raw.operations.keys.foldlM convertLLVMOverflowIntrinsic ctx

/-! ## Pass implementation -/

def LLVMToGMIRPass.impl (ctx : WfIRContext OpCode) (op : OperationPtr)
    (_ : op.InBounds ctx.raw) : ExceptT String IO (WfIRContext OpCode) := do
  -- Switches become chains of gMIR tests first.
  let ctx ← ExceptT.mk (pure (convertLLVMSwitches ctx))
  -- Branches are translated by a separate step, which is proved to refine the module.
  let ctx ← ExceptT.mk (pure (convertLLVMBranches ctx))
  -- The overflow intrinsics and the `extractvalue`s of their results are unfolded by a step of
  -- their own, which is not proved: the LLVM operations have no semantics yet.
  let ctx ← ExceptT.mk (pure (convertLLVMOverflowIntrinsics ctx))
  -- Aggregates get one value per element, so that later steps only see scalars.
  let ctx ← ExceptT.mk (pure (splitAggregates ctx))
  match RewritePattern.applyToFunctions LLVMToGMIR.rewrite ctx op with
  | none => throw "Error while applying llvm-to-gmir translation"
  | some ctx =>
    -- A local rewrite may only erase the matched cast, so the folded first cast is left dead.
    match RewritePattern.applyInContext (RewritePattern.GreedyRewritePattern #[eliminateDeadOp]) ctx op with
    | none => throw "Error while applying DCE after llvm-to-gmir translation"
    | some ctx => pure ctx

public def LLVMToGMIRPass : Pass OpCode :=
  { name := "llvm-to-gmir"
    description := "Lower llvm dialect operations to the gmir dialect."
    run := fun _ => LLVMToGMIRPass.impl }

end Veir
