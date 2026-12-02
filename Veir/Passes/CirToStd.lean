module

public import Veir.Pass
public import Veir.PatternRewriter.Basic
public import Veir.Rewriter.ContextExtension
import Veir.Passes.Matching

namespace Veir

/-!
  # CirToStd pass

  Lowers the `cir` dialect's integer core into the `arith`, `cf` and `llvm` dialects.
  `cir.func` and `cir.return` stay in place: the rewriter cannot change an operation's
  opcode or move its region, so the function operation keeps its `cir` spelling.

  Since VeIR has no dialect-conversion framework, this pass follows `mod-arith-to-arith`:
  each `cir` value operation is rewritten in place, casting its operands to the builtin type
  with `builtin.unrealized_conversion_cast`, emitting the `arith` operation, and casting the
  result back. Branches are lowered to `cf` together with the arguments of the blocks they
  target, as `isel-br-riscv64` does, since a branch's operand types must match its
  successor's argument types. The function boundary is left to
  `coerce-cir-function-boundaries` and the cast round trips to `reconcile-cast`; the `cir`
  pass group chains them.

  Operations the pass cannot lower (unmodelled types, constant values or cast kinds,
  saturating arithmetic) are left in place. By default the pass then fails, since the `cir`
  pipeline expects a complete lowering; with `cir-to-std{strict=false}` they survive alongside
  the lowered operations, which is how ClangIR output with unmodelled pieces is explored.
-/

/-! ## Types -/

/-- The builtin type a `cir` type lowers to, or `none` for types this pass leaves alone. -/
def cirTypeToStd (t : TypeAttr) : Option TypeAttr :=
  match t.val with
  | .cirIntType it => some (IntegerType.signless it.width : TypeAttr)
  | .cirBoolType _ => some (IntegerType.signless 1 : TypeAttr)
  | _ => none

/-- The signedness of a `!cir.int` type; `!cir.bool` counts as unsigned. -/
def cirIsSigned (t : TypeAttr) : Bool :=
  match t.val with
  | .cirIntType it => it.isSigned
  | _ => false

/-! ## Casts and helpers -/

/-- Emit `unrealized_conversion_cast v : !cir.* → builtin`. -/
def castToStd (rewriter : PatternRewriter OpCode) (v : ValuePtr) (ip : InsertPoint) 
    (hVIn : v.InBounds rewriter.ctx.raw := by grind)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) :
    Option (PatternRewriter.ValueResult rewriter) := do
  rlet! stdType ← cirTypeToStd (v.getType rewriter.ctx.raw)
  rlet! (rewriter, castOp) ← rewriter.createOp (.builtin .unrealized_conversion_cast)
    #[stdType] #[v] #[] #[] () (some ip)
  return { rewriter, value := (castOp.getResult 0 : ValuePtr) }

/-- Emit `unrealized_conversion_cast x : builtin → ty`, where `ty` is a `cir` type. -/
def castToCir (rewriter : PatternRewriter OpCode) (x : ValuePtr) (ty : TypeAttr)
    (ip : InsertPoint) 
    (hXIn : x.InBounds rewriter.ctx.raw := by grind)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) : Option (PatternRewriter.ValueResult rewriter) := do
  rlet! (rewriter, castOp) ← rewriter.createOp (.builtin .unrealized_conversion_cast)
    #[ty] #[x] #[] #[] () (some ip)
  return { rewriter, value := (castOp.getResult 0 : ValuePtr) }

/-- Emit `arith.constant c : i<width>`. -/
def emitStdConstant (rewriter : PatternRewriter OpCode) (c : Int) (width : Nat)
    (ip : InsertPoint) 
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) : Option (PatternRewriter.ValueResult rewriter) := do
  let ty : TypeAttr := IntegerType.signless width
  let props : ArithConstantProperties := .int (IntegerAttr.ofInt c (IntegerType.signless width))
  rlet! (rewriter, c) ← rewriter.createOp (.arith .constant) #[ty] #[] #[] #[] props (some ip)
  return { rewriter, value := (c.getResult 0 : ValuePtr) }

/-- Emit an `arith` operation `arithOp` with result type `ty` on `operands`. -/
def emitArith (rewriter : PatternRewriter OpCode) (arithOp : Arith)
    (props : Arith.propertiesOf arithOp) (ty : TypeAttr) (operands : Array ValuePtr)
    (ip : InsertPoint) 
    (hOperandsIn : ∀ ptr ∈ operands, ptr.InBounds rewriter.ctx.raw := by grind)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) : Option (PatternRewriter.ValueResult rewriter) := do
  rlet! (rewriter, r) ← rewriter.createOp (.arith arithOp) #[ty] operands #[] #[] props (some ip)
  return { rewriter, value := (r.getResult 0 : ValuePtr) }

def noOverflow : ArithIntegerOverflowFlagsProperties := { attr := { nsw := false, nuw := false } }

/-- Bring an integer value to `width` bits, zero-extending or truncating as needed. -/
def resizeUnsigned (rewriter : PatternRewriter OpCode) (v : ValuePtr) (width : Nat)
    (ip : InsertPoint) 
    (hVIn : v.InBounds rewriter.ctx.raw := by grind)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) : Option (PatternRewriter.ValueResult rewriter) := do
  let .integerType vt := (v.getType rewriter.ctx.raw).val | none
  let ty : TypeAttr := IntegerType.signless width
  if vt.bitwidth < width then
    emitArith rewriter .extui { nneg := false } ty #[v] ip
  else if vt.bitwidth > width then
    emitArith rewriter .trunci noOverflow ty #[v] ip
  else
    return { rewriter, value := v }

/-! ## Value operations

A `StdBuilder` receives the operands already cast to their builtin types, the original
`cir` operand types (for signedness), and the builtin result type, and emits the builtin
computation.
-/

abbrev StdBuilder (arity : Nat) :=
  (rewriter : PatternRewriter OpCode) → (operands : Array ValuePtr) →
  (cirOperandTypes : Array TypeAttr) → (resultType : TypeAttr) → (ip : InsertPoint) →
  (∀ v ∈ operands, v.InBounds rewriter.ctx.raw) → operands.size = arity →
  cirOperandTypes.size = arity → ip.InBounds rewriter.ctx.raw → Option (PatternRewriter.ValueResult rewriter)

private def castStdOperands (rewriter : PatternRewriter OpCode) (operands : List ValuePtr)
    (ip : InsertPoint) (hoper : ∀ v ∈ operands, v.InBounds rewriter.ctx.raw)
    (hip : ip.InBounds rewriter.ctx.raw) :
    Option (PatternRewriter.ValuesResult rewriter operands.length) := do
  match hlist : operands with
  | [] => return { rewriter, values := #[], size := by simp [hlist] }
  | v :: vs =>
    have hhead : v.InBounds rewriter.ctx.raw := hoper v (by simp [hlist])
    have htail : ∀ value ∈ vs, value.InBounds rewriter.ctx.raw := by
      intro value hv
      exact hoper value (by simp [hlist, hv])
    let ⟨rewriter, v, hPreserves, hValue⟩ ← castToStd rewriter v ip
    let ⟨rewriter, rest, hPreserves, hValues, hsize⟩ ← castStdOperands rewriter vs ip
      (by intro value hv; have h := htail value hv; bounds) (by bounds)
    return {
      rewriter
      values := #[v] ++ rest
      preserves := by intro ptr hp; bounds
      valuesIn := by
        intro value hmem
        simp only [Array.mem_append, Array.mem_singleton] at hmem
        rcases hmem with rfl | hmem
        · bounds
        · exact hValues value hmem
      size := by simp [hlist, hsize, Nat.add_comm] }

/--
  Lower a single-result `cir` operation `cirOp` with `numOperands` operands: cast the operands
  to builtin types, run `build`, cast the result back to the operation's `cir` result type,
  and erase the operation. The operation is left in place when `supported` rejects its
  properties or when one of its types has no builtin counterpart; the pass reports such
  leftovers in strict mode. `build` returning `none` is an internal failure that aborts the
  pass.
-/
def lowerValueOpIf (cirOp : Cir) (numOperands : Nat)
    (supported : Cir.propertiesOf cirOp → Bool) (build : Cir.propertiesOf cirOp → StdBuilder numOperands)
    (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (_opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  rlet some (operands, props) := matchOp op rewriter.ctx.raw cirOp numOperands
    | return rewriter
  if !supported props then return rewriter
  let ip := InsertPoint.before op
  let cirResultType := (op.getResult 0 : ValuePtr).getType rewriter.ctx.raw
  rlet some stdResultType := cirTypeToStd cirResultType | return rewriter
  have hoper : ∀ v ∈ operands, v.InBounds rewriter.ctx.raw := by grind
  let cirOperandTypes := operands.attach.map fun v =>
    v.val.getType rewriter.ctx.raw (hoper v.val v.property)
  if cirOperandTypes.any (fun t => (cirTypeToStd t).isNone) then return rewriter
  have hsize : operands.size = numOperands := by grind
  let ⟨rewriter, stdOperands, hPreserves, hValues, hStdSize⟩ ←
    castStdOperands rewriter operands.toList ip (by simpa using hoper) (by bounds)
  let ⟨rewriter, result, hPreserves, hValue⟩ ←
    build props rewriter stdOperands cirOperandTypes stdResultType ip hValues
      (by simpa using hStdSize.trans (by simpa using hsize))
      (by simpa [cirOperandTypes] using hsize) (by bounds)
  let ⟨rewriter, back, hPreserves, hValue⟩ ← castToCir rewriter result cirResultType ip
  return ← rewriter.replaceOpWithValues op #[back] (by bounds) (by bounds)

/-- `lowerValueOpIf` for operations whose every property variant is supported. -/
def lowerValueOp (cirOp : Cir) (numOperands : Nat) (build : Cir.propertiesOf cirOp → StdBuilder numOperands) :=
  lowerValueOpIf cirOp numOperands (fun _ => true) build

/-- `cir.const` → `arith.constant`; unmodelled constant values are left in place. -/
def lowerConst := lowerValueOpIf .const 0 (fun props => props.value matches .int _ | .bool _)
    fun props rewriter _ _ resultType ip hoper hsize _hctypes hip => do
  let .integerType rt := resultType.val | none
  match props.value with
  | .int attr => emitStdConstant rewriter attr.value rt.bitwidth ip
  | .bool attr => emitStdConstant rewriter (if attr.value then 1 else 0) rt.bitwidth ip
  | .other _ => none

/-- `cir.add` → `arith.addi`; the saturating form is left in place. -/
def lowerAdd := lowerValueOpIf .add 2 (fun props => !props.flagSet "saturated")
    fun _ rewriter operands _ resultType ip hoper hsize _hctypes hip =>
  emitArith rewriter .addi noOverflow resultType operands ip

/-- `cir.sub` → `arith.subi`; the saturating form is left in place. -/
def lowerSub := lowerValueOpIf .sub 2 (fun props => !props.flagSet "saturated")
    fun _ rewriter operands _ resultType ip hoper hsize _hctypes hip =>
  emitArith rewriter .subi noOverflow resultType operands ip

/-- A binary operation whose `arith` counterpart does not depend on signedness. -/
def lowerBinOp (cirOp : Cir) (arithOp : Arith) (props : Arith.propertiesOf arithOp) :=
  lowerValueOp cirOp 2 fun _ rewriter operands _ resultType ip hoper hsize _hctypes hip =>
    emitArith rewriter arithOp props resultType operands ip

def lowerMul := lowerBinOp .mul .muli noOverflow
def lowerAnd := lowerBinOp .and .andi ()
def lowerOr := lowerBinOp .or .ori { disjoint := false }
def lowerXor := lowerBinOp .xor .xori ()

/-- A binary operation whose `arith` counterpart is chosen by the operands' signedness. -/
def lowerSignedBinOp (cirOp : Cir) (signedOp unsignedOp : Arith)
    (signedProps : Arith.propertiesOf signedOp) (unsignedProps : Arith.propertiesOf unsignedOp) :=
  lowerValueOp cirOp 2 fun _ rewriter operands cirTypes resultType ip hoper hsize _hctypes hip =>
    if cirIsSigned (cirTypes[0]'(by grind)) then
      emitArith rewriter signedOp signedProps resultType operands ip
    else
      emitArith rewriter unsignedOp unsignedProps resultType operands ip

def lowerDiv := lowerSignedBinOp .div .divsi .divui { exact := false } { exact := false }
def lowerRem := lowerSignedBinOp .rem .remsi .remui () ()
def lowerMin := lowerSignedBinOp .min .minsi .minui () ()
def lowerMax := lowerSignedBinOp .max .maxsi .maxui () ()

/-- `cir.shift` → `arith.shli`, or `shrsi`/`shrui` by the value's signedness. -/
def lowerShift := lowerValueOp .shift 2 fun props rewriter operands cirTypes resultType ip hoper hsize _hctypes hip => do
  let .integerType rt := resultType.val | none
  let ⟨rewriter, amount, hPreserves, hValue⟩ ← resizeUnsigned rewriter (operands[1]'(by grind)) rt.bitwidth ip
  let operands := #[(operands[0]'(by grind)), amount]
  let ⟨rewriter, value, hPreserves, hValue⟩ ←
    if props.isShiftleft then
      emitArith rewriter .shli noOverflow resultType operands ip
    else if cirIsSigned (cirTypes[0]'(by grind)) then
      emitArith rewriter .shrsi { exact := false } resultType operands ip
    else
      emitArith rewriter .shrui { exact := false } resultType operands ip
  return { rewriter, value }

/-- `cir.not` → `arith.xori` with all ones. -/
def lowerNot := lowerValueOp .not 1 fun _ rewriter operands _ resultType ip hoper hsize _hctypes hip => do
  let .integerType rt := resultType.val | none
  let ⟨rewriter, ones, hPreserves, hValue⟩ ← emitStdConstant rewriter (-1) rt.bitwidth ip
  let ⟨rewriter, value, hPreserves, hValue⟩ ← emitArith rewriter .xori () resultType #[(operands[0]'(by grind)), ones] ip
  return { rewriter, value }

/-- `cir.minus` → `arith.subi` from zero. -/
def lowerMinus := lowerValueOp .minus 1 fun _ rewriter operands _ resultType ip hoper hsize _hctypes hip => do
  let .integerType rt := resultType.val | none
  let ⟨rewriter, zero, hPreserves, hValue⟩ ← emitStdConstant rewriter 0 rt.bitwidth ip
  let ⟨rewriter, value, hPreserves, hValue⟩ ← emitArith rewriter .subi noOverflow resultType #[zero, (operands[0]'(by grind))] ip
  return { rewriter, value }

/-- The `arith.cmpi` predicate for a `cir.cmp` kind on operands of the given signedness. -/
def cmpPredicate (kind : CirCmpKind) (signed : Bool) : Data.LLVM.IntPred :=
  match kind, signed with
  | .eq, _ => .eq
  | .ne, _ => .ne
  | .lt, true => .slt
  | .lt, false => .ult
  | .le, true => .sle
  | .le, false => .ule
  | .gt, true => .sgt
  | .gt, false => .ugt
  | .ge, true => .sge
  | .ge, false => .uge

/-- `cir.cmp` → `arith.cmpi`. -/
def lowerCmp := lowerValueOp .cmp 2 fun props rewriter operands cirTypes resultType ip hoper hsize _hctypes hip =>
  emitArith rewriter .cmpi { predicate := cmpPredicate props.kind (cirIsSigned (cirTypes[0]'(by grind))) }
    resultType operands ip

/-- `cir.select` → `arith.select`. -/
def lowerSelect := lowerValueOp .select 3 fun _ rewriter operands _ resultType ip hoper hsize _hctypes hip =>
  emitArith rewriter .select () resultType operands ip

/-- `cir.cast` for the integral, int_to_bool and bool_to_int kinds; other kinds are left in place. -/
def lowerCast := lowerValueOpIf .cast 1
    (fun props => props.kind matches .integral | .int_to_bool | .bool_to_int)
    fun props rewriter operands cirTypes resultType ip hoper hsize _hctypes hip => do
  let src := (operands[0]'(by grind))
  let .integerType st := (src.getType rewriter.ctx.raw).val | none
  let .integerType rt := resultType.val | none
  match props.kind with
  | .integral | .bool_to_int =>
    if st.bitwidth = rt.bitwidth then
      return { rewriter, value := src }
    else if st.bitwidth < rt.bitwidth then
      if cirIsSigned (cirTypes[0]'(by grind)) then
        emitArith rewriter .extsi () resultType #[src] ip
      else
        emitArith rewriter .extui { nneg := false } resultType #[src] ip
    else
      emitArith rewriter .trunci noOverflow resultType #[src] ip
  | .int_to_bool =>
    let ⟨rewriter, zero, hPreserves, hValue⟩ ← emitStdConstant rewriter 0 st.bitwidth ip
    let ⟨rewriter, value, hPreserves, hValue⟩ ← emitArith rewriter .cmpi { predicate := .ne } resultType #[src, zero] ip
    return { rewriter, value }
  | .other _ => none

/-! ## Terminators -/

/-- `cir.br` → `cf.br`, forwarding the operands unchanged. -/
def lowerBr (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (_opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  if op.getOpType rewriter.ctx.raw ≠ .cir .br then return rewriter
  rlet! (rewriter, _) ← rewriter.createOp (.cf .br) #[] (op.getOperands rewriter.ctx.raw)
    (op.getSuccessors rewriter.ctx.raw) #[] () (some (InsertPoint.before op))
  return ← rewriter.tryEraseOp op

/-- `cir.brcond` → `cf.cond_br`, casting only the condition. -/
def lowerBrCond (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (_opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  rlet .cir .brcond := op.getOpType rewriter.ctx.raw | return rewriter
  let props : CirBrCondProperties := op.getProperties rewriter.ctx.raw (OpCode.cir .brcond)
  let operands := op.getOperands rewriter.ctx.raw
  if hcount : 0 < operands.size then
    have hcond : (operands[0]'(by grind)).InBounds rewriter.ctx.raw := by grind
    let ip := InsertPoint.before op
    let ⟨rewriter, cond, hPreserves, hValue⟩ ← castToStd rewriter (operands[0]'(by grind)) ip
    let cfProps : CondBrProperties :=
      { branch_weights := { elementType := { bitwidth := 32 }, values := #[] }
        operandSegmentSizes := props.operandSegmentSizes }
    rlet! (rewriter, _) ← rewriter.createOp (.cf .cond_br) #[]
      (#[cond] ++ operands.extract 1 operands.size) (op.getSuccessors rewriter.ctx.raw) #[]
      cfProps (some ip)
    return ← rewriter.tryEraseOp op
  else return rewriter

/-- `cir.unreachable` → `llvm.unreachable`. -/
def lowerUnreachable (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (_opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  if op.getOpType rewriter.ctx.raw ≠ .cir .unreachable then return rewriter
  rlet! (rewriter, _) ← rewriter.createOp (.llvm .unreachable) #[] #[] #[] #[] ()
    (some (InsertPoint.before op))
  return ← rewriter.tryEraseOp op

/-! ## Block arguments -/

/--
  Convert the arguments of a block with predecessors: cast the forwarded operands of every
  predecessor branch, then retype the arguments and cast them back at the block start.
  This mirrors `convertBlock` in the RISC-V branch selection. Entry blocks have no
  predecessors and are left to `coerce-cir-function-boundaries`.
-/
def convertCirBlock (ctx : WfIRContext OpCode) (block : BlockPtr)
    (hblock : block.InBounds ctx.raw) : Except String (ContextExtension ctx) := do
  let mut extension := ContextExtension.refl ctx
  if !block.hasPredecessor ctx.raw then return extension
  let arguments := block.argumentPtrs ctx.raw hblock
  if !arguments.any (fun v => (cirTypeToStd (v.val.getType ctx.raw)).isSome) then
    return extension
  -- Snapshot the certified use chain before rewriting any predecessor.
  let mut predOps : Array {op : OperationPtr // op.InBounds ctx.raw} := #[]
  let mut current : {use : Option BlockOperandPtr // use.maybe BlockOperandPtr.InBounds ctx.raw} :=
    ⟨block.getFirstUse ctx.raw, by grind⟩
  while h : current.val.isSome do
    let blockop := current.val.get h
    have huse : blockop.InBounds ctx.raw := by grind
    current := ⟨blockop.getNextUse ctx.raw, by grind⟩
    let owner := blockop.getOwner ctx.raw
    have howner : owner.InBounds ctx.raw := by grind
    if !predOps.any (fun op => op.val == owner) then
      predOps := predOps.push ⟨owner, howner⟩
  let predecessorOperands := predOps.map fun pred => (pred, pred.val.operandPtrs ctx.raw pred.property)
  for (pred, operands) in predecessorOperands do
    for operand in operands do
      have hoperand := extension.operand_inBounds operand.property
      let opVal : ValuePtr := operand.val.getValue extension.ctx.raw hoperand
      have hvalue : opVal.InBounds extension.ctx.raw := by grind
      match cirTypeToStd (opVal.getType extension.ctx.raw) with
      | some newType =>
        have hpred := extension.operation_inBounds pred.property
        rlet some (next, cast) := extension.createOp
          (OpCode.builtin .unrealized_conversion_cast) #[newType] #[opVal] #[] #[] ()
          (some (InsertPoint.before pred.val))
          | throw "cir-to-std: cannot cast an operand forwarded to a block"
        have hcast := ContextExtension.createOp_result_inBounds
          (extension := extension) (result := next) (op := cast) (types := #[newType])
          (index := 0) (by assumption) (by simp)
        extension := next.replaceOperand operand.val (cast.getResult 0) (by grind) hcast
      | none => pure ()
  for argument in arguments do
    have harg := extension.value_inBounds argument.property
    let origType := argument.val.getType extension.ctx.raw
    let some newType := cirTypeToStd origType | continue
    extension := extension.setType argument.val newType harg
    have hblockNow : block.InBounds extension.ctx.raw := by
      have h := extension.preserves (.block block) (by simpa using hblock)
      simpa using h
    let ip := InsertPoint.atStart block extension.ctx.raw (by grind)
    rlet some (next, cast) := extension.createOp (OpCode.builtin .unrealized_conversion_cast)
      #[origType] #[] #[] #[] () (some ip)
      | throw "cir-to-std: cannot cast a block argument back to its type"
    have hargNow := next.value_inBounds argument.property
    rlet some replaced := next.replaceValue argument.val (cast.getResult 0) hargNow (by grind)
      | throw "CIR block argument cast must define a distinct value"
    extension := replaced
    extension := extension.pushOperand cast argument.val (by grind) (by grind)
  return extension

/-! ## Pass implementation -/

def CirToStdPass.impl (strict : Bool) (ctx : WfIRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx.raw) : ExceptT String IO {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := do
  let lowering := RewritePattern.GreedyRewritePattern #[
    lowerConst, lowerAdd, lowerSub, lowerMul, lowerDiv, lowerRem,
    lowerAnd, lowerOr, lowerXor, lowerShift, lowerNot, lowerMinus,
    lowerMin, lowerMax, lowerCmp, lowerSelect, lowerCast,
    lowerBr, lowerBrCond, lowerUnreachable
  ]
  let some lowered := RewritePattern.applyInContext lowering ctx op
    | throw "cir-to-std: internal rewriter failure"
  -- The lowered branches still forward `cir` values: retype the blocks they target.
  let mut converted := ContextExtension.refl lowered.val
  for block in lowered.val.raw.blockPtrs do
    have hblock : block.val.InBounds converted.ctx.raw := by
      have h := converted.preserves (.block block.val) (by simpa using block.property)
      simpa using h
    let next ← match convertCirBlock converted.ctx block.val hblock with
      | .ok result => pure result
      | .error message => throw message
    converted := converted.trans next
  -- In strict mode, nothing but the function shell may remain.
  if strict then
    for o in converted.ctx.raw.operationPtrs do
      if let .cir cirOp := o.val.getOpType converted.ctx.raw o.property then
        if cirOp ≠ .func && cirOp ≠ .return then
          throw s!"cir-to-std: operation '{String.fromUTF8! (IsOpCode.name cirOp)}' was not lowered"
  return ⟨converted.ctx, by
    have h := converted.preserves (.operation op) (by simpa using lowered.property)
    simpa using h⟩

public def CirToStdPass : Pass OpCode :=
  { name := "cir-to-std"
    description := "Lower the cir dialect's integer core to the arith, cf and llvm dialects."
    options := .ofList [
      ("strict", { description := "Fail if a cir operation other than cir.func/cir.return remains.",
                   defaultValue := true })]
    run := fun options => CirToStdPass.impl ((options.get? "strict").getD true) }

end Veir
