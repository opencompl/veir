module

public import Veir.Pass
import Veir.Passes.DCE.dce
public import Veir.Rewriter.ContextExtension

namespace Veir

/-! ## Coercing function boundaries

  Rewrite each `func.func`/`llvm.func`/`cir.func`'s arguments and return values to a coerced
  type, inserting`unrealized_conversion_cast`s to bridge to/from the original types.

  The coercion applied is selected by a `BoundaryCoercion` flag:
  - `.riscvReg`: i1-, i8-, i16-, i32-, i64-, and pointer-typed boundaries become `!riscv.reg`.
    `call-lowering-riscv64` applies this only to LLVM functions as its first step.
  - `.modArithToInt legalizeWidth`: `!mod_arith.int<q : iN>`-typed boundaries become `i(legalizeWidth N)`
  - `.cirToStd`: `!cir.int<s|u, N>`- and `!cir.bool`-typed boundaries become `iN` and `i1`
-/

/-- Selects which boundary coercion the shared implementation applies. -/
public inductive BoundaryCoercion where
  | riscvReg
  | modArithToInt (legalizeWidth : Nat → Nat)
  | cirToStd

/-- The type a boundary value of type `t` is coerced to, or `none` to leave it alone. -/
public def BoundaryCoercion.target : BoundaryCoercion → TypeAttr → Option TypeAttr
  | .riscvReg, t =>
    match t.val with
    | .integerType x =>
      if x.bitwidth ∈ [1, 8, 16, 32, 64] then some (RegisterType.mk : TypeAttr) else none
    | .llvmPointerType _ => some (RegisterType.mk : TypeAttr)
    | _ => none
  | .modArithToInt legalizeWidth, t =>
    match t.val with
    | .modArithType mt => some (IntegerType.signless (legalizeWidth mt.bitwidth) : TypeAttr)
    | _ => none
  | .cirToStd, t =>
    match t.val with
    | .cirIntType it => some (IntegerType.signless it.width : TypeAttr)
    | .cirBoolType _ => some (IntegerType.signless 1 : TypeAttr)
    | _ => none

/-- The return-terminator opcode paired with a function op (`func.return` for
    `func.func`, `llvm.return` for `llvm.func`, `cir.return` for `cir.func`). -/
def returnOpCodeFor : OpCode → OpCode
  | .llvm .func => .llvm .return
  | .cir .func => .cir .return
  | _ => .func .return

/-- Snapshot return terminators in their original region/block/list order. -/
private def collectReturns (ctx : WfIRContext OpCode) (op : OperationPtr) (code : OpCode)
    (hop : op.InBounds ctx.raw) :
    Array {ret : OperationPtr // ret.InBounds ctx.raw} := Id.run do
  let mut returns := #[]
  for region in (op.getRegions ctx.raw).attach do
    have hregion : region.val.InBounds ctx.raw := by
      grind [OperationPtr.getRegions.mem_iff_exists_index]
    let mut block? : {ptr : Option BlockPtr // ptr.maybe BlockPtr.InBounds ctx.raw} :=
      ⟨region.val.getFirstBlock ctx.raw, by grind⟩
    while h : block?.val.isSome do
      let block := block?.val.get h
      have hblock : block.InBounds ctx.raw := by grind
      let mut inner? : {ptr : Option OperationPtr // ptr.maybe OperationPtr.InBounds ctx.raw} :=
        ⟨block.getFirstOp ctx.raw, by grind⟩
      while h : inner?.val.isSome do
        let inner := inner?.val.get h
        have hinner : inner.InBounds ctx.raw := by grind
        if inner.getOpType ctx.raw == code then
          returns := returns.push ⟨inner, hinner⟩
        inner? := ⟨inner.getNextOp ctx.raw, by grind⟩
      block? := ⟨block.getNextBlock ctx.raw, by grind⟩
  return returns

/-- Force all original metadata snapshots before any boundary is mutated. -/
@[noinline]
private def boundarySnapshot (ctx : WfIRContext OpCode) (op : OperationPtr)
    (funcOp : FunctionOp ctx.raw op) (entry : BlockPtr)
    (hop : op.InBounds ctx.raw) (hentry : entry.InBounds ctx.raw) :
    Array {value : ValuePtr // value.InBounds ctx.raw} ×
      Array ({ret : OperationPtr // ret.InBounds ctx.raw} ×
        Array {operand : OpOperandPtr // operand.InBounds ctx.raw}) × Array Attribute :=
  (entry.argumentPtrs ctx.raw hentry,
    (collectReturns ctx op (returnOpCodeFor (op.getOpType ctx.raw)) hop).map
      (fun ret => (ret, ret.val.operandPtrs ctx.raw ret.property)),
    funcOp.getResultTypes)

/-- Coerce one function, retaining erased certificates for every input pointer. -/
def coerceFunction (coercion : BoundaryCoercion) (ctx : WfIRContext OpCode)
    (op : OperationPtr) (hop : op.InBounds ctx.raw) : ExceptT String IO (ContextExtension ctx) := do
  let mut extension := ContextExtension.refl ctx
  let some funcOp := FunctionOp.of? op ctx.raw | return extension
  rlet some entry := funcOp.getEntryBlock? | return extension
  have hentry : entry.InBounds ctx.raw := by grind
  let (arguments, returnOps, resultTypes) := boundarySnapshot ctx op funcOp entry hop hentry
  let mut outputs := resultTypes
  let mut inputs : Array Attribute := #[]
  for argument in arguments do
    have harg := extension.value_inBounds argument.property
    let origType := argument.val.getType extension.ctx.raw
    match coercion.target origType with
    | some newType =>
      extension := extension.setType argument.val newType harg
      have hentryNow : entry.InBounds extension.ctx.raw := by
        have h := extension.preserves (.block entry) (by simpa using hentry)
        simpa using h
      let ip := InsertPoint.atStart entry extension.ctx.raw (by grind)
      rlet some (next, cast) := extension.createOp
        (OpCode.builtin .unrealized_conversion_cast) #[origType] #[] #[] #[] () (some ip)
        | throw "cannot create a cast for a function argument"
      rlet some replaced := next.replaceValue argument.val (cast.getResult 0)
        (next.value_inBounds argument.property) (by grind)
        | throw "function argument cast must define a distinct value"
      extension := replaced
      extension := extension.pushOperand cast argument.val (by grind) (by grind)
      inputs := inputs.push newType.val
    | none => inputs := inputs.push origType.val
  for (ret, operands) in returnOps do
    for operand in operands do
      have hoperand := extension.operand_inBounds operand.property
      have hret := extension.operation_inBounds ret.property
      let value := operand.val.getValue extension.ctx.raw
      have hvalue : value.InBounds extension.ctx.raw := by grind
      match coercion.target (value.getType extension.ctx.raw) with
      | some newType =>
        rlet some (next, cast) := extension.createOp
          (OpCode.builtin .unrealized_conversion_cast) #[newType] #[value] #[] #[] ()
          (some (InsertPoint.before ret.val))
          | throw "cannot create a cast for a return operand"
        have hcast := ContextExtension.createOp_result_inBounds
          (extension := extension) (result := next) (op := cast) (types := #[newType])
          (index := 0) (by assumption) (by simp)
        extension := next.replaceOperand operand.val (cast.getResult 0) (by grind) hcast
        outputs := outputs.set! operand.val.index newType.val
      | none => pure ()
  let some funcOp := FunctionOp.of? op extension.ctx.raw | return extension
  let hopNow := extension.operation_inBounds hop
  return ⟨FunctionOp.setFunctionType extension.ctx funcOp inputs outputs hopNow, by
    intro ptr hptr
    exact (FunctionOp.setFunctionType_inBounds_iff _ _ _ _ _ ptr).mpr (extension.preserves ptr hptr)⟩

/-- Coerce the boundaries of functions selected by `shouldCoerce`. -/
public def coerceFunctionBoundaries (coercion : BoundaryCoercion) (ctx : WfIRContext OpCode)
    (shouldCoerce : (raw : IRContext OpCode) → (op : OperationPtr) → op.InBounds raw → Bool :=
      fun _ _ _ => true) :
    ExceptT String IO (ContextExtension ctx) := do
  let mut extension := ContextExtension.refl ctx
  let funcOps := ctx.raw.operationPtrs.filter fun o =>
    o.val.isFunctionLike ctx.raw && shouldCoerce ctx.raw o.val o.property
  for op in funcOps do
    let next ← coerceFunction coercion extension.ctx op.val (extension.operation_inBounds op.property)
    extension := extension.trans next
  return extension


def CoerceFunctionBoundariesPass.impl (coercion : BoundaryCoercion) (ctx : WfIRContext OpCode)
    (op : OperationPtr) (hop : op.InBounds ctx.raw) : ExceptT String IO {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := do
  let extension ← coerceFunctionBoundaries coercion ctx
  match RewritePattern.applyInContext (RewritePattern.GreedyRewritePattern #[eliminateDeadOp])
      extension.ctx op (hroot := extension.operation_inBounds hop) with
  | none => throw "Error while applying DCE after function boundary coercion"
  | some ctx => pure ctx

public def CoerceModArithFunctionBoundariesPass : Pass OpCode :=
  { name := "coerce-mod-arith-function-boundaries"
    description := "Coerce `!mod_arith.int` function boundaries to their storage integer type."
    options := .ofList [
      ("pow2-width", { description := "Widen the storage integer type to a power-of-two bitwidth." })]
    run := fun options =>
      CoerceFunctionBoundariesPass.impl
        (.modArithToInt
          (if (options.get? "pow2-width").getD false then Nat.nextPowerOfTwo else id)) }

public def CoerceCirFunctionBoundariesPass : Pass OpCode :=
  { name := "coerce-cir-function-boundaries"
    description := "Coerce `!cir.int` and `!cir.bool` function boundaries to the builtin integer of the same width."
    run := fun _ => CoerceFunctionBoundariesPass.impl .cirToStd }
