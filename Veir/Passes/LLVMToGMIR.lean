module

public import Veir.Pass
import Veir.Passes.GlobalISel.MachineIRBuilder
import Veir.DataLayout.RISCV64
import Veir.Interfaces.ConstantLikeInterfaces
import Veir.Interfaces.FunctionInterfaces
import Veir.Passes.InstructionSelection.Common
import Veir.Passes.LLVMToGMIR.Branches
import Veir.Passes.LLVMToGMIR.Switches
import Veir.Passes.Matching
import Veir.Passes.CastsReconciliation.Reconciliation
import Veir.Passes.DCE.dce
import Veir.PatternRewriter.Puddle.Builders
import Veir.PatternRewriter.Puddle.Execution

namespace Veir

/-!
  # LLVMToGMIR pass

  This file replicates LLVM's GlobalISel IRTranslator pass.

  All properties on LLVM IR operations are carried over to gMIR, similar to
  upstream's `MachineInstr::copyFlagsFromInstruction`

  This lowering differs from the upstream implementation in the following ways:
  - Upstream converts all poison values to undef values; we only have poison but no undef, and
    translate `llvm.mlir.poison` to `g_poison`, which LLVM is introducing to replace undef.
  - Some information represented as operation properties (e.g. the icmp condition code) is
    represented as special operands in upstream gMIR. This includes all operands with type `immediate`
    or `unknown` in upstream's llvm/include/llvm/Target/GenericOpcodes.td.
  - A GEP becomes `g_ptr_add`s without flags, as we do not model `nuw`, `nusw` or `inbounds`.
  - Only naturally aligned loads and stores of `i1`/`i8`/`i16`/`i32`/`i64` and pointers become
    `g_load` and `g_store`; the others stay in the LLVM dialect (see `memOperand?`). We do not
    support misaligned loads and stores. As in LLVM, an `i1` access has a 1-bit memory size.
    TODO: Translate odd-sized ones once the legalizer can split them, as LLVM's `lowerLoad` and
    `lowerStore`.
  - A static alloca is lowered directly to `riscv_stack.alloca` rather than to a frame index,
    using the RISC-V 64 data layout; this is the one target-specific lowering here.
-/

/-! ## Lowering Patterns -/

/--
  GMIR lowerings with Puddle for binary operations on values that gMIR can represent, i.e. whose
  types have an `LLT`. (This is intended to guard against matching byte type operands.)
-/
def lowerBinop (lOp : Llvm) (gOp : GMIR)
    (h : propertiesOf (OpCode.llvm lOp) = propertiesOf (OpCode.gmir gOp) := by rfl) :
    Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let lhsType ← Puddle.MatchProg.type (Attr := TypeAttr) fun t => (LLT.ofType? t).isSome
      let rhsType ← Puddle.MatchProg.type (Attr := TypeAttr) fun t => (LLT.ofType? t).isSome
      let resultType ← Puddle.MatchProg.type (Attr := TypeAttr) fun t => (LLT.ofType? t).isSome
      let lhs ← Puddle.MatchProg.value lhsType
      let rhs ← Puddle.MatchProg.value rhsType
      let root ← Puddle.MatchProg.root (.llvm lOp) #[lhs, rhs] #[resultType]
      return (resultType, lhs, rhs, root))
    (fun (resultType, lhs, rhs, root) => do
      let props ← Puddle.CreateProg.applyNative root.properties
                    (fun p => some (cast h p))
      let newOp ← Puddle.CreateProg.operation (.gmir gOp) #[lhs, rhs] #[resultType] (.inr props)
      return newOp)
    (fun newOp => newOp)

def g_add := (lowerBinop .add .g_add).compile

def g_sub := (lowerBinop .sub .g_sub).compile

def g_icmp := (lowerBinop .icmp  .g_icmp).compile

def g_and := (lowerBinop .and .g_and).compile

def g_or := (lowerBinop .or .g_or).compile

def g_xor := (lowerBinop .xor .g_xor).compile

def g_shl := (lowerBinop .shl .g_shl).compile

def g_lshr := (lowerBinop .lshr .g_lshr).compile

def g_ashr := (lowerBinop .ashr .g_ashr).compile

def g_mul := (lowerBinop .mul .g_mul).compile

def g_smulh := (lowerBinop .intr__smulh .g_smulh).compile

def g_umulh := (lowerBinop .intr__umulh .g_umulh).compile

def g_sdiv := (lowerBinop .sdiv .g_sdiv).compile

def g_udiv := (lowerBinop .udiv .g_udiv).compile

def g_srem := (lowerBinop .srem .g_srem).compile

def g_urem := (lowerBinop .urem .g_urem).compile

/--
  GMIR lowerings with Puddle for unary operations on values that gMIR can represent, whose
  properties satisfy `guard` and are converted with `convert`.
-/
def lowerUnop (lOp : Llvm) (gOp : GMIR)
    (convert : propertiesOf (OpCode.llvm lOp) → propertiesOf (OpCode.gmir gOp))
    (guard : propertiesOf (OpCode.llvm lOp) → Bool := fun _ => true) :
    Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let operandType ← Puddle.MatchProg.type (Attr := TypeAttr) fun t => (LLT.ofType? t).isSome
      let resultType ← Puddle.MatchProg.type (Attr := TypeAttr) fun t => (LLT.ofType? t).isSome
      let operand ← Puddle.MatchProg.value operandType
      let root ← Puddle.MatchProg.root (.llvm lOp) #[operand] #[resultType]
      Puddle.MatchProg.matchNative root.properties guard
      return (resultType, operand, root))
    (fun (resultType, operand, root) => do
      let props ← Puddle.CreateProg.applyNative root.properties (fun p => some (convert p))
      Puddle.CreateProg.operation (.gmir gOp) #[operand] #[resultType] (.inr props))
    (fun newOp => newOp)

/- As in LLVM, a `ctlz`/`cttz` whose zero input is poison becomes a `_zero_poison` count. -/
def g_ctlz := (lowerUnop .intr__ctlz .g_ctlz (fun _ => ()) (!·.is_zero_poison)).compile

def g_cttz := (lowerUnop .intr__cttz .g_cttz (fun _ => ()) (!·.is_zero_poison)).compile

def g_ctlz_zero_poison :=
  (lowerUnop .intr__ctlz .g_ctlz_zero_poison (fun _ => ()) (·.is_zero_poison)).compile

def g_cttz_zero_poison :=
  (lowerUnop .intr__cttz .g_cttz_zero_poison (fun _ => ()) (·.is_zero_poison)).compile

def g_ctpop := (lowerUnop .intr__ctpop .g_ctpop id).compile

def g_bswap := (lowerUnop .intr__bswap .g_bswap id).compile

def g_bitreverse := (lowerUnop .intr__bitreverse .g_bitreverse id).compile

def g_smax := (lowerBinop .intr__smax .g_smax).compile

def g_smin := (lowerBinop .intr__smin .g_smin).compile

def g_umax := (lowerBinop .intr__umax .g_umax).compile

def g_umin := (lowerBinop .intr__umin .g_umin).compile

/- LLVM translates `abs` to `G_ABS` and drops `is_int_min_poison`, which `g_abs` refines. -/
def g_abs := (lowerUnop .intr__abs .g_abs fun _ => ()).compile

def g_saddsat := (lowerBinop .intr__sadd__sat .g_saddsat).compile

def g_uaddsat := (lowerBinop .intr__uadd__sat .g_uaddsat).compile

def g_ssubsat := (lowerBinop .intr__ssub__sat .g_ssubsat).compile

def g_usubsat := (lowerBinop .intr__usub__sat .g_usubsat).compile

def g_sshlsat := (lowerBinop .intr__sshl__sat .g_sshlsat).compile

def g_ushlsat := (lowerBinop .intr__ushl__sat .g_ushlsat).compile

/--
  `llvm.intr.scmp`/`llvm.intr.ucmp` -> `g_scmp`/`g_ucmp`, as LLVM's `IRTranslator`. Only operands
  and results of at most 64 bits are translated; wider ones stay in the LLVM dialect.
-/
def lowerThreeWayCmp (lOp : Llvm) (gOp : GMIR) : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let operandType ← Puddle.MatchProg.type (Attr := IntegerType) (·.bitwidth ≤ 64)
      let resultType ← Puddle.MatchProg.type (Attr := IntegerType) (·.bitwidth ≤ 64)
      let lhs ← Puddle.MatchProg.value operandType
      let rhs ← Puddle.MatchProg.value operandType
      let _ ← Puddle.MatchProg.root (.llvm lOp) #[lhs, rhs] #[resultType]
      return (resultType, lhs, rhs))
    (fun (resultType, lhs, rhs) =>
      Puddle.CreateProg.operation (.gmir gOp) #[lhs, rhs] #[resultType])
    (fun newOp => newOp)

def g_scmp := (lowerThreeWayCmp .intr__scmp .g_scmp).compile

def g_ucmp := (lowerThreeWayCmp .intr__ucmp .g_ucmp).compile

/--
  `llvm.intr.fshl`/`llvm.intr.fshr` -> `g_fshl`/`g_fshr`, except for `i32` and `i64`: instruction
  selection still matches those widths in the LLVM dialect (as rotates or LLVM's
  `expandFunnelShift`), while the legalizer lowers the other widths to shifts.
-/
def lowerFunnelShift (lOp : Llvm) (gOp : GMIR) : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let type ← Puddle.MatchProg.type (Attr := IntegerType)
        fun t => t.bitwidth ≠ 32 && t.bitwidth ≠ 64
      let x ← Puddle.MatchProg.value type
      let y ← Puddle.MatchProg.value type
      let z ← Puddle.MatchProg.value type
      let _ ← Puddle.MatchProg.root (.llvm lOp) #[x, y, z] #[type]
      return (type, x, y, z))
    (fun (type, x, y, z) => Puddle.CreateProg.operation (.gmir gOp) #[x, y, z] #[type])
    (fun newOp => newOp)

def g_fshl := (lowerFunnelShift .intr__fshl .g_fshl).compile

def g_fshr := (lowerFunnelShift .intr__fshr .g_fshr).compile

/--
  `llvm.select` -> `g_select`, as in LLVM's `IRTranslator::translateSelect`. The `i1` condition
  selects as `g_select` does, see `Data.GMIR.selectNonzero_one`. The values are integers or
  pointers.
-/
def lowerSelect : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let condType ← Puddle.MatchProg.type (Attr := IntegerType) (·.bitwidth = 1)
      let type ← Puddle.MatchProg.type (Attr := TypeAttr) fun t => (LLT.ofType? t).isSome
      let cond ← Puddle.MatchProg.value condType
      let tval ← Puddle.MatchProg.value type
      let fval ← Puddle.MatchProg.value type
      let _ ← Puddle.MatchProg.root (.llvm .select) #[cond, tval, fval] #[type]
      return (type, cond, tval, fval))
    (fun (type, cond, tval, fval) =>
      Puddle.CreateProg.operation (.gmir .g_select) #[cond, tval, fval] #[type])
    (fun newOp => newOp)

def g_select := lowerSelect.compile

/--
  GMIR lowerings with Puddle for integer casts.
-/
def lowerIntegerCast (lOp : Llvm) (gOp : GMIR)
    (h : propertiesOf (OpCode.llvm lOp) = propertiesOf (OpCode.gmir gOp) := by rfl) :
    Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let operandType ← Puddle.MatchProg.type (Attr := IntegerType)
      let resultType ← Puddle.MatchProg.type (Attr := IntegerType)
      let operand ← Puddle.MatchProg.value operandType
      let root ← Puddle.MatchProg.root (.llvm lOp) #[operand] #[resultType]
      return (resultType, operand, root))
    (fun (resultType, operand, root) => do
      let props ← Puddle.CreateProg.applyNative root.properties
                    (fun p => some (cast h p))
      let newOp ← Puddle.CreateProg.operation (.gmir gOp) #[operand] #[resultType] (.inr props)
      return newOp)
    (fun newOp => newOp)

def g_sext := (lowerIntegerCast .sext .g_sext).compile

def g_zext := (lowerIntegerCast .zext .g_zext).compile

def g_trunc := (lowerIntegerCast .trunc .g_trunc).compile

/-! ### `getelementptr` -/

/-- A dynamic operand of a `getelementptr`, of the bit width `width`: an index, or a `g_constant`
  of the signed value `value`. -/
inductive GEPOperand where
  | index (width : Nat)
  | constant (width : Nat) (value : Int)
  deriving Inhabited

/-- `layout.gepSteps` of a `getelementptr` over `elemType` with the raw constant indices `raw`
  and the dynamic `operands`, whose constants count as constant indices. The step of each
  remaining index holds its width. -/
def gepSteps? (layout : DataLayout) (raw : Array Int) (elemType : Attribute)
    (operands : Array GEPOperand) : Option (Array (GEPStep Nat) × Int) := do
  let indexWidth ← layout.getIndexWidth?
  let indices := GEPIndex.decode raw operands
  guard ((indices.filter (· matches .dynamic _)).size = operands.size)
  layout.gepSteps elemType <| indices.map fun
    | .dynamic (.index width) => .dynamic width
    -- Like any index, a constant is sign-extended or truncated to the index width, so constants
    -- that do not fit 64 bits are folded too, as in SelectionDAG.
    -- TODO: Upstream to `IRTranslator::translateGetElementPtr`, which does not fold them.
    | .dynamic (.constant _ value) | .const value => .const (BitVec.ofInt indexWidth value).toInt

/--
  `llvm.getelementptr` -> `g_ptr_add`s of each step's offset and scaled index, then of the offset
  `after`, as in `IRTranslator::translateGetElementPtr`. Offsets have `indexWidth` bits, and
  constant `operands` are matched by value.
  TODO: Prove that the `g_ptr_add`s refine the `getelementptr`.
-/
def lowerGetelementptr (layout : DataLayout) (indexWidth : Nat) (operands : Array GEPOperand)
    (steps : Array (GEPStep Nat)) (after : Int) : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let base ← Puddle.MatchProg.value (← Puddle.MatchProg.type (Attr := TypeAttr))
      let values ← operands.mapM fun
        | .index width => do
          let type ← Puddle.MatchProg.type (Attr := IntegerType) (·.bitwidth = width)
          Puddle.MatchProg.value type
        | .constant width value => do
          let type ← Puddle.MatchProg.type (Attr := IntegerType) (·.bitwidth = width)
          let constant ← Puddle.MatchProg.operation (.gmir .g_constant) #[] #[type] fun props =>
            (BitVec.ofInt width props.value.value).toInt == value
          return constant.res[0]!
      let resultType ← Puddle.MatchProg.type (Attr := TypeAttr)
      let _ ← Puddle.MatchProg.root (.llvm .getelementptr) (#[base] ++ values) #[resultType]
        fun gep => gepSteps? layout gep.rawConstantIndices.values gep.elem_type.val operands =
          some (steps, after)
      let indices := (operands.zip values).filterMap fun (operand, value) =>
        if operand matches .index _ then some value else none
      return (base, indices, resultType))
    (fun (base, indices, resultType) => do
      let offsetType ← Puddle.CreateProg.type (IntegerType.signless indexWidth)
      let ptrAdd addr offset := do
        let op ← Puddle.CreateProg.operation (.gmir .g_ptr_add) #[addr, offset] #[resultType]
        return op.res[0]!
      /- As in LLVM, a zero offset and a stride of one add no operation. -/
      let ptrAddConst addr offset := do
        if offset = 0 then return addr
        ptrAdd addr (← createConstant offsetType offset).res[0]!
      let mul index stride := do
        if stride = 1 then return index
        let size ← createConstant offsetType stride
        let op ← Puddle.CreateProg.operation (.gmir .g_mul) #[index, size.res[0]!] #[offsetType]
        return op.res[0]!
      let mut addr := base
      for (step, index) in steps.zip indices do
        addr ← ptrAddConst addr step.before
        let index ← createSExtOrTrunc offsetType index (srcWidth := step.index)
          (dstWidth := indexWidth)
        addr ← ptrAdd addr (← mul index step.stride)
      ptrAddConst addr after)
    (fun addr => addr)

/--
  The `lowerGetelementptr` rule for `op`, if it is an `llvm.getelementptr` that only indexes into
  arrays and structs of types `layout` can size.
-/
def getelementptrRules (layout : DataLayout) (ctx : WfIRContext OpCode) (op : OperationPtr) :
    List (Puddle.Pattern OpCode) := Id.run do
  let some indexWidth := layout.getIndexWidth? | return []
  let some (_, indices, props) := matchGetelementptrIndices op ctx.raw | return []
  let operand? (index : ValuePtr) : Option GEPOperand := do
    let .integerType type := (index.getType! ctx.raw).val | none
    guard (type.bitwidth ≠ 0)
    if let some value := matchGConstantIntVal index ctx.raw then
      return .constant type.bitwidth value
    return .index type.bitwidth
  let some operands := indices.mapM operand? | return []
  let some (steps, after) :=
    gepSteps? layout props.rawConstantIndices.values props.elem_type.val operands | return []
  return [lowerGetelementptr layout indexWidth operands steps after]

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
private def lowerStaticAlloca_pattern : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let countType ← Puddle.MatchProg.type (Attr := TypeAttr)
      let resultType ← Puddle.MatchProg.type (Attr := TypeAttr)
          fun t => t.val matches .llvmPointerType _
      let count ← Puddle.MatchProg.value countType
      let root ← Puddle.MatchProg.root (.llvm .alloca) #[count] #[resultType]
          fun props => !props.inalloca
      let props ← Puddle.MatchProg.inspectOperation
          (Outputs := Puddle.Handle OpCode (.prop (.riscv_stack .alloca))) root.op
          staticAllocaProperties?
      return (resultType, props))
    (fun (resultType, props) => do
      let regType ← Puddle.CreateProg.type (RegisterType.mk .int none)
      let stackOp ← Puddle.CreateProg.operation (.riscv_stack .alloca) #[] #[regType] (.inr props)
      Puddle.CreateProg.operation (.builtin .unrealized_conversion_cast)
          #[stackOp.res[0]!] #[resultType])
    (fun castBackOp => castBackOp)

private def lowerStaticAlloca := lowerStaticAlloca_pattern.compile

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

/-- The memory operand of the `g_store` for an `llvm.store` of a value of `type` (see
  `memOperand?`). -/
def storeMemOperand? (type : TypeAttr) (props : StoreProperties) : Option MachineMemOperand :=
  memOperand? type props.alignment props.syncscope props.volatile_ props.nontemporal false

/-- `llvm.load` -> `gmir.g_load`, for the loads `loadMemOperand?` accepts. -/
def lowerLoad_pattern : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let addrType ← Puddle.MatchProg.type (Attr := TypeAttr)
      let resultType ← Puddle.MatchProg.type (Attr := TypeAttr)
      let addr ← Puddle.MatchProg.value addrType
      let root ← Puddle.MatchProg.root (.llvm .load) #[addr] #[resultType]
      Puddle.MatchProg.matchNative (resultType, root.properties)
          fun (type, props) => (loadMemOperand? type props).isSome
      return (resultType, addr, root.properties))
    (fun (resultType, addr, props) => do
      let mmo ← Puddle.CreateProg.applyNative
          (Outputs := Puddle.Handle OpCode (.prop (.gmir .g_load))) (resultType, props)
          fun (type, props) => loadMemOperand? type props
      Puddle.CreateProg.operation (.gmir .g_load) #[addr] #[resultType] mmo)
    (fun load => load)

def g_load := lowerLoad_pattern.compile

/-- `llvm.store` -> `gmir.g_store`, for the stores `storeMemOperand?` accepts. -/
def lowerStore_pattern : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let valueType ← Puddle.MatchProg.type (Attr := TypeAttr)
      let addrType ← Puddle.MatchProg.type (Attr := TypeAttr)
      let value ← Puddle.MatchProg.value valueType
      let addr ← Puddle.MatchProg.value addrType
      let root ← Puddle.MatchProg.root (.llvm .store) #[value, addr] #[]
      Puddle.MatchProg.matchNative (valueType, root.properties)
          fun (type, props) => (storeMemOperand? type props).isSome
      return (valueType, value, addr, root.properties))
    (fun (valueType, value, addr, props) => do
      let mmo ← Puddle.CreateProg.applyNative
          (Outputs := Puddle.Handle OpCode (.prop (.gmir .g_store))) (valueType, props)
          fun (type, props) => storeMemOperand? type props
      let _ ← Puddle.CreateProg.operation (.gmir .g_store) #[value, addr] #[] mmo
      return ())
    (fun () => ⟨#[]⟩)

def g_store := lowerStore_pattern.compile

/-- `llvm.mlir.constant` (integer) -> `gmir.g_constant`. -/
def lowerIntegerConstant : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let resultType ← Puddle.MatchProg.type (Attr := IntegerType)
      let root ← Puddle.MatchProg.root (.llvm .mlir__constant) #[] #[resultType]
          (fun props => props.value matches .integer _)
      return (resultType, root))
    (fun (resultType, root) => do
      let props ← Puddle.CreateProg.applyNative root.properties fun props =>
        match props.value with
        | .integer value => some (GMIRConstantProperties.mk value)
        | _ => none
      Puddle.CreateProg.operation (.gmir .g_constant) #[] #[resultType] (.inr props))
    (fun newOp => newOp)

def g_constant := lowerIntegerConstant.compile

/-- `llvm.mlir.zero` (integer up to `i64` or pointer) -> `gmir.g_constant 0`. -/
def lowerZero : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let resultType ← Puddle.MatchProg.type (Attr := TypeAttr) fun t =>
        match LLT.ofType? t with
        | some (.scalar width) => width ≤ 64
        | some (.pointer _) => true
        | none => false
      let _ ← Puddle.MatchProg.root (.llvm .mlir__zero) #[] #[resultType]
      return resultType)
    (fun resultType => createConstant resultType 0)
    (fun newOp => newOp)

def g_zero := lowerZero.compile

/--
  `llvm.mlir.poison` (integer or pointer) -> `gmir.g_poison`, as LLVM's IRTranslator turns poison
  of any type into `G_IMPLICIT_DEF`. Byte poison is translated by `lowerBytePoison`.
-/
def lowerPoison : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let resultType ← Puddle.MatchProg.type (Attr := TypeAttr) fun t => (LLT.ofType? t).isSome
      let _ ← Puddle.MatchProg.root (.llvm .mlir__poison) #[] #[resultType]
      return resultType)
    (fun resultType => Puddle.CreateProg.operation (.gmir .g_poison) #[] #[resultType])
    (fun newOp => newOp)

def g_poison := lowerPoison.compile

/-- `llvm.mlir.addressof` -> `gmir.g_global_value`. -/
def lowerAddressof : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let resultType ← Puddle.MatchProg.type (Attr := TypeAttr)
      let root ← Puddle.MatchProg.root (.llvm .mlir__addressof) #[] #[resultType]
      return (resultType, root))
    (fun (resultType, root) => do
      let props ← Puddle.CreateProg.applyNative
        (Outputs := Puddle.Handle OpCode (.prop (.gmir .g_global_value))) root.properties some
      Puddle.CreateProg.operation (.gmir .g_global_value) #[] #[resultType] (.inr props))
    (fun newOp => newOp)

def g_global_value := lowerAddressof.compile

/-- `llvm.freeze` (integer) -> `gmir.g_freeze`. -/
def lowerIntegerFreeze : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let type ← Puddle.MatchProg.type (Attr := IntegerType)
      let x ← Puddle.MatchProg.value type
      let _ ← Puddle.MatchProg.root (.llvm .freeze) #[x] #[type]
      return (type, x))
    (fun (type, x) => Puddle.CreateProg.operation (.gmir .g_freeze) #[x] #[type])
    (fun newOp => newOp)

def g_freeze := lowerIntegerFreeze.compile

/-- `llvm.ptrtoint` (pointer to `i64`) -> `gmir.g_ptrtoint`. Other widths stay in LLVM. -/
def lowerPtrToInt : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let operandType ← Puddle.MatchProg.type (Attr := LLVM.PointerType)
      let resultType ← Puddle.MatchProg.type (Attr := IntegerType) (·.bitwidth = 64)
      let operand ← Puddle.MatchProg.value operandType
      let _ ← Puddle.MatchProg.root (.llvm .ptrtoint) #[operand] #[resultType]
      return (resultType, operand))
    (fun (resultType, operand) =>
      Puddle.CreateProg.operation (.gmir .g_ptrtoint) #[operand] #[resultType])
    (fun newOp => newOp)

def g_ptrtoint := lowerPtrToInt.compile

/-- `llvm.inttoptr` (`i64` to pointer) -> `gmir.g_inttoptr`. Other widths stay in LLVM. -/
def lowerIntToPtr : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let operandType ← Puddle.MatchProg.type (Attr := IntegerType) (·.bitwidth = 64)
      let resultType ← Puddle.MatchProg.type (Attr := LLVM.PointerType)
      let operand ← Puddle.MatchProg.value operandType
      let _ ← Puddle.MatchProg.root (.llvm .inttoptr) #[operand] #[resultType]
      return (resultType, operand))
    (fun (resultType, operand) =>
      Puddle.CreateProg.operation (.gmir .g_inttoptr) #[operand] #[resultType])
    (fun newOp => newOp)

def g_inttoptr := lowerIntToPtr.compile

/--
  The integer type with the same width as the byte type `type`.
  Returns `none` if `type` is not a byte type.
-/
def TypeAttr.intOfByte? (type : TypeAttr) : Option TypeAttr := do
  let type ← type.cast? LLVM.ByteType
  return IntegerType.signless type.bitwidth

/--
  `lOp` on bytes -> `gOp` on integers of the same widths, between `builtin.unrealized_conversion_cast`s.
  LLVM converts all byte types to integer types of the same width when translating to gMIR
  (see `getLLTForType`); this mirrors that conversion.
-/
def lowerUnaryByteOp (lOp : Llvm) (gOp : GMIR)
    (h : propertiesOf (OpCode.llvm lOp) = propertiesOf (OpCode.gmir gOp) := by rfl) :
    Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let operandType ← Puddle.MatchProg.type (Attr := LLVM.ByteType)
      let resultType ← Puddle.MatchProg.type (Attr := LLVM.ByteType)
      let operand ← Puddle.MatchProg.value operandType
      let root ← Puddle.MatchProg.root (.llvm lOp) #[operand] #[resultType]
      return (operandType, resultType, operand, root))
    (fun (operandType, resultType, operand, root) => do
      let intOperandType ← Puddle.CreateProg.applyNative (Outputs := Puddle.Handle OpCode .type)
          operandType TypeAttr.intOfByte?
      let intResultType ← Puddle.CreateProg.applyNative (Outputs := Puddle.Handle OpCode .type)
          resultType TypeAttr.intOfByte?
      let castOp ← Puddle.CreateProg.operation (.builtin .unrealized_conversion_cast)
          #[operand] #[intOperandType]
      let props ← Puddle.CreateProg.applyNative root.properties (fun p => some (cast h p))
      let newOp ← Puddle.CreateProg.operation (.gmir gOp) #[castOp.res[0]!]
          #[intResultType] (.inr props)
      Puddle.CreateProg.operation (.builtin .unrealized_conversion_cast) #[newOp.res[0]!]
          #[resultType])
    (fun castBackOp => castBackOp)

/--
  `llvm.mlir.poison` (byte) -> `gmir.g_poison` on the integer of the same width, cast back to the
  byte type, as in `lowerUnaryByteOp`. An integer poison casts to a wholly poison byte
  (see `LLVM.Byte.fromInt`).
-/
def lowerBytePoison : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let resultType ← Puddle.MatchProg.type (Attr := LLVM.ByteType)
      let _ ← Puddle.MatchProg.root (.llvm .mlir__poison) #[] #[resultType]
      return resultType)
    (fun resultType => do
      let intType ← Puddle.CreateProg.applyNative (Outputs := Puddle.Handle OpCode .type)
          resultType TypeAttr.intOfByte?
      let poison ← Puddle.CreateProg.operation (.gmir .g_poison) #[] #[intType]
      Puddle.CreateProg.operation (.builtin .unrealized_conversion_cast) #[poison.res[0]!]
          #[resultType])
    (fun castOp => castOp)

def g_bytePoison := lowerBytePoison.compile

def g_truncByte := (lowerUnaryByteOp .trunc .g_trunc).compile

/--
  A shift of a byte by an integer amount -> `gOp` on the integer of the same width, between
  `builtin.unrealized_conversion_cast`s, as in `lowerUnaryByteOp`.
-/
def lowerByteShift (lOp : Llvm) (gOp : GMIR)
    (h : propertiesOf (OpCode.llvm lOp) = propertiesOf (OpCode.gmir gOp) := by rfl) :
    Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let byteType ← Puddle.MatchProg.type (Attr := LLVM.ByteType)
      let amountType ← Puddle.MatchProg.type (Attr := IntegerType)
      let value ← Puddle.MatchProg.value byteType
      let amount ← Puddle.MatchProg.value amountType
      let root ← Puddle.MatchProg.root (.llvm lOp) #[value, amount] #[byteType]
      return (byteType, value, amount, root))
    (fun (byteType, value, amount, root) => do
      let intType ← Puddle.CreateProg.applyNative (Outputs := Puddle.Handle OpCode .type)
          byteType TypeAttr.intOfByte?
      let castOp ← Puddle.CreateProg.operation (.builtin .unrealized_conversion_cast)
          #[value] #[intType]
      let props ← Puddle.CreateProg.applyNative root.properties (fun p => some (cast h p))
      let newOp ← Puddle.CreateProg.operation (.gmir gOp) #[castOp.res[0]!, amount]
          #[intType] (.inr props)
      Puddle.CreateProg.operation (.builtin .unrealized_conversion_cast) #[newOp.res[0]!]
          #[byteType])
    (fun castBackOp => castBackOp)

def g_shlByte := (lowerByteShift .shl .g_shl).compile

def g_lshrByte := (lowerByteShift .lshr .g_lshr).compile

/-- Whether `opType` and `resType` are a byte and an integer type of the same width. -/
def isByteIntBitcast (opType resType : TypeAttr) : Bool :=
  match opType.val, resType.val with
  | .byteType b, .integerType i | .integerType i, .byteType b => b.bitwidth = i.bitwidth
  | _, _ => false

/--
  `llvm.bitcast` between a byte and an integer of the same width -> `builtin.unrealized_conversion_cast`.
  LLVM reuses the source register for these (see `translateBitCast`).
-/
def lowerByteIntBitcast : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let operandType ← Puddle.MatchProg.type (Attr := TypeAttr)
      let resultType ← Puddle.MatchProg.type (Attr := TypeAttr)
      let operand ← Puddle.MatchProg.value operandType
      let _ ← Puddle.MatchProg.root (.llvm .bitcast) #[operand] #[resultType]
      Puddle.MatchProg.matchNative (operandType, resultType)
          fun (operandType, resultType) => isByteIntBitcast operandType resultType
      return (resultType, operand))
    (fun (resultType, operand) => do
      Puddle.CreateProg.operation (.builtin .unrealized_conversion_cast) #[operand] #[resultType])
    (fun castOp => castOp)

def byteIntBitcast := lowerByteIntBitcast.compile

/--
  Whether `iN -> !llvm.byte<N> -> iN` is the identity (see `LLVM.Byte.toFrozenInt_fromInt`).
  The round trip from a byte freezes its poison bits, so it is not folded.
-/
def isIntToByteRoundTrip (inputType interType : TypeAttr) : Bool :=
  match inputType.val, interType.val with
  | .integerType i, .byteType b => i.bitwidth = b.bitwidth && 0 < i.bitwidth
  | _, _ => false

def intToByteRoundTrip := (reconcilePairingCast isIntToByteRoundTrip).compile

/-! ## Pass implementation -/

def LLVMToGMIRPass.impl (ctx : WfIRContext OpCode) (op : OperationPtr)
    (_ : op.InBounds ctx.raw) : ExceptT String IO (WfIRContext OpCode) := do
  -- Switches become chains of gMIR tests first.
  let ctx ← ExceptT.mk (pure (convertLLVMSwitches ctx))
  -- Branches are translated by a separate step, which is proved to refine the module.
  let ctx ← ExceptT.mk (pure (convertLLVMBranches ctx))
  let pattern := RewritePattern.GreedyRewritePattern #[
    g_add.run, g_sub.run, g_icmp.run, g_select.run, g_sext.run, g_zext.run, g_trunc.run,
    g_and.run, g_or.run, g_xor.run, g_shl.run, g_lshr.run, g_ashr.run,
    g_mul.run, g_smulh.run, g_umulh.run, g_sdiv.run, g_udiv.run, g_srem.run, g_urem.run,
    g_bswap.run, g_bitreverse.run,
    g_smax.run, g_smin.run, g_umax.run, g_umin.run, g_scmp.run, g_ucmp.run, g_abs.run, g_fshl.run, g_fshr.run,
    g_saddsat.run, g_uaddsat.run, g_ssubsat.run, g_usubsat.run, g_sshlsat.run, g_ushlsat.run,
    g_ctlz.run, g_cttz.run, g_ctlz_zero_poison.run, g_cttz_zero_poison.run, g_ctpop.run,
    g_constant.run, g_zero.run, g_poison.run, g_bytePoison.run, g_freeze.run, g_truncByte.run, g_shlByte.run, g_lshrByte.run, byteIntBitcast.run,
    -- TODO: Use the module's data layout instead of RV64's.
    RewritePattern.ofRules (getelementptrRules DataLayout.riscv64),
    lowerStaticAlloca.run, g_global_value.run, g_load.run, g_store.run,
    g_ptrtoint.run, g_inttoptr.run,
    intToByteRoundTrip.run
  ]
  match RewritePattern.applyToFunctions pattern ctx op with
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
