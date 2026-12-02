module

public import Veir.Pass
import Veir.Passes.RegisterAllocation.Helper
import Veir.Rewriter.WfRewriter
import Veir.Rewriter.ContextExtension
import Veir.PatternRewriter.Basic

namespace Veir

/-!

This pass precolours function arguments and return values according to the RISC-V calling convention.
It inserts move instructions to isolate them from the rest of the block, so that the later allocation
pass can assign registers to the other values independently.

The function signature and entry-block arguments are updated to use precoloured types, as required
by the `FunctionOpInterface` verifier.

Example:
```
func.func @example(%a: !riscv.reg) -> !riscv.reg {
^entry(%a: !riscv.reg):
  %s = riscv.add %a, %a
  riscv_cf.return %s
}

=>

func.func @example(%a: !riscv.reg<x10>) -> !riscv.reg {
^entry(%a: !riscv.reg<x10>):
  %c = riscv.mv %a : !riscv.reg
  %s = riscv.add %c, %c
  %r = riscv.mv %s : !riscv.reg<x10>
  riscv_cf.return %r
}
```
-/

/--
The allocation state of a value at the function boundary, relative to its pinned register.

Arguments and results are precoloured differently. An argument arrives in its pinned register, so
it cannot be preallocated to any other register. A result can be preallocated to another register and
copied into its pinned return value.
-/
inductive AllocationState where
  /-- Not allocated yet. -/
  | unallocated
  /-- Already in its target register. -/
  | inTarget
  /-- Preallocated to another register. -/
  | preallocated (r : RegisterType)

/--
Return the allocation state of `v` against its pinned register `reg`. `v` must be an integer
register value. `what` refers to the position of `v` (an argument or a result).
-/
private def allocationState (ctx : WfIRContext OpCode) (v : ValuePtr) (reg : RegisterType)
    (what : String) (hv : v.InBounds ctx.raw := by grind) : Except String AllocationState := do
  let .registerType r := (v.getType ctx.raw hv).val
    | throw s!"precolouring expects {what} to have an integer register type"
  if r.cls != .int then
    throw s!"precolouring expects {what} to have an integer register type, got {r}"
  if r == reg then return .inTarget
  match r.index with
  | none => return .unallocated
  | some _ => return .preallocated r

/--
Pin each argument `i` of the function `func` to its register `a<i>` (`argRegister i`).

The calling convention is part of the signature, so the assignment is updated there first and
then passed down to the entry block's arguments. Each used argument is copied by a `mv` at the
start of the entry block into a fresh unassigned value, which takes over all of its uses.
-/
def precolourArguments (ctx : WfIRContext OpCode) (func : OperationPtr)
    (hfunc : func.InBounds ctx.raw) : Except String (ContextExtension ctx) := do
  let some funcOp := FunctionOp.of? func ctx.raw | return ContextExtension.refl ctx
  rlet some entry := funcOp.getEntryBlock? | return ContextExtension.refl ctx
  have hentry : entry.InBounds ctx.raw := by grind
  let limits ← checkCallingConvention funcOp
  have hmax := limits.down.arguments
  let n := funcOp.getNumArguments
  rlet true := decide (entry.getNumArguments ctx.raw = n)
    | throw "precolouring: entry argument arity mismatch"
  let inputs := (Array.range n).attach.map fun i =>
    Attribute.registerType (argRegister i.val (by
      have hi := Array.mem_range.mp i.property
      omega))
  let outputs := funcOp.getResultTypes
  let arguments := (entry.argumentPtrs ctx.raw hentry).zipIdx.reverse
  let mut extension : ContextExtension ctx :=
    ⟨FunctionOp.setFunctionType ctx funcOp inputs outputs hfunc, by
      intro ptr hp
      exact (FunctionOp.setFunctionType_inBounds_iff _ _ _ _ _ ptr).mpr hp⟩
  for ⟨(argument, i), hmem⟩ in arguments.attach do
    have hi : i < maxRegisterArguments := by
      have hindex := Array.snd_lt_of_mem_zipIdx (Array.mem_reverse.mp hmem)
      grind
    extension := extension.setType argument.val (argRegister i hi) (extension.value_inBounds argument.property)
    if (argument.val.getFirstUse extension.ctx.raw).isNone then continue
    have hentryNow := extension.block_inBounds hentry
    rlet some (next, copy) := extension.createOp (OpCode.riscv .mv) #[RegisterType.mk] #[] #[] #[] ()
        (some (InsertPoint.atStart entry extension.ctx.raw hentryNow))
      | throw s!"precolouring could not copy argument {i}"
    rlet some replaced := next.replaceValue argument.val (copy.getResult 0)
      (next.value_inBounds argument.property) (by grind)
      | throw "precolouring: argument copy must define a distinct value"
    extension := replaced
    extension := extension.pushOperand copy argument.val (by grind) (by grind)
  return extension

/--
Copy each result returned by the `riscv_cf.return` `ret` into its return value:
- A return value is the operand of `riscv_cf.return`, and must be in `a<i>` (`retRegister i`).
- A result is the value the function computes. It may have a preallocated physical register,
  and is copied into its return value.

The copies run sequentially, so a copy must not overwrite a result that a later copy still
reads:
- An unassigned result is safe: the physical renaming pass (later) excludes `a0`/`a1`.
- A preallocated result can be overwritten. With at most two results, the only case is
  when result 0 is not preallocated to `a0` but result 1 preallocated to `a0`,
  e.g. `return %b, %a` with `%a` in `a0` and `%b` in `a1`. This parallel copy is rejected by
  `checkPrecolourable`.
-/
def precolourReturn (ctx : WfIRContext OpCode) (ret : OperationPtr)
    (hret : ret.InBounds ctx.raw)
    (hcount : ret.getNumOperands ctx.raw hret ≤ maxRegisterResults := by grind) :
    Except String (ContextExtension ctx) := do
  let mut extension := ContextExtension.refl ctx
  for ⟨operand, hmem⟩ in (ret.operandPtrs ctx.raw hret).attach do
    have hindex := (ret.operandPtrs_member ctx.raw hret hmem).2
    have hoperand := extension.operand_inBounds operand.property
    have hretNow := extension.operation_inBounds hret
    let value := operand.val.getValue extension.ctx.raw
    have hvalue : value.InBounds extension.ctx.raw := by grind
    let i := operand.val.index
    let reg := retRegister i (by omega)
    rlet some (next, copy) := extension.createOp (OpCode.riscv .mv) #[reg] #[value] #[] #[] ()
        (some (.before ret))
      | throw s!"precolouring could not copy result {i} into its return value"
    extension := next.replaceOperand operand.val (copy.getResult 0)
      (next.operand_inBounds operand.property) (by grind)
  return extension

/--
Check in `ctx` that precolouring can express the function `func`. A pattern fails without a message,
so the pass runs this on every function before the patterns.
-/
def checkPrecolourable (ctx : WfIRContext OpCode) (func : OperationPtr)
    (hfunc : func.InBounds ctx.raw := by grind) : Except String Unit := do
  let some funcOp := FunctionOp.of? func ctx.raw | return
  rlet some entry := funcOp.getEntryBlock? | return
  have hentry : entry.InBounds ctx.raw :=
    funcOp.getEntryBlock?_inBounds (by grind) hfunc (by assumption)
  let limits ← checkCallingConvention funcOp
  have hmax := limits.down.arguments
  rlet true := decide (entry.getNumArguments ctx.raw hentry = funcOp.getNumArguments)
    | throw "precolouring: entry argument arity mismatch"
  for ⟨(arg, i), hmem⟩ in (entry.argumentPtrs ctx.raw hentry).zipIdx.attach do
    have hi : i < maxRegisterArguments := by
      have hindex := Array.snd_lt_of_mem_zipIdx hmem
      grind
    let reg := argRegister i hi
    if let .preallocated r ← allocationState ctx arg.val reg s!"argument {i}" arg.property then
      throw s!"illegal register allocation of function arguments: argument {i} cannot be passed \
        in {r}, the calling convention passes it in {reg}"
  have hregions : 0 < func.getNumRegions ctx.raw hfunc :=
    funcOp.getEntryBlock?_numRegions hfunc (by grind) (by assumption)
  let region := funcOp.getFunctionBody hfunc hregions
  have hregion : region.InBounds ctx.raw := by grind
  let mut blocks : {next : Option BlockPtr // next.maybe BlockPtr.InBounds ctx.raw} :=
    ⟨region.getFirstBlock ctx.raw hregion, by grind⟩
  while hblocks : blocks.val.isSome do
    let block := blocks.val.get hblocks
    have hblock : block.InBounds ctx.raw := by grind
    blocks := ⟨block.getNextBlock ctx.raw hblock, by grind⟩
    rlet some ret := block.getLastOp ctx.raw hblock | continue
    have hret : ret.InBounds ctx.raw := by grind
    if ret.getOpType ctx.raw hret != .riscv_cf .return then continue
    let operands := ret.getOperands ctx.raw hret
    rlet true := decide (operands.size ≤ maxRegisterResults)
      | throw "precolouring: too many return operands"
    have hmaxResults : operands.size ≤ maxRegisterResults := by grind
    for h : i in [0:operands.size] do
      let value := operands[i]
      have hv : value.InBounds ctx.raw :=
        OperationPtr.getOperands_inBounds (by grind) hret (Array.getElem_mem h.2.1)
      have hi : i < maxRegisterResults := by have hlt : i < operands.size := h.2.1; omega
      if let .preallocated r ← allocationState ctx value (retRegister i hi) s!"result {i}" hv then
        -- Only result 1 can be in a0 here (result 0 in a0 is `inTarget`). It is overwritten by the
        -- copy of result 0 into a0, unless result 0 also is in a0, e.g. (return %a, %a).
        if r == retRegister 0 && operands[0]? != some value then
          throw s!"illegal register allocation of function results: result {i} cannot be returned \
            from {r}, the copy of result 0 into it overwrites it"

/-! ## Rewrite patterns
-/

/-- `precolourArguments` as a rewrite pattern on function ops with a body. -/
def precolourArgumentsPattern : RewritePattern OpCode := fun rewriter op hop => do
  let some funcOp := FunctionOp.of? op rewriter.ctx.raw | return rewriter
  let some _ := funcOp.getEntryBlock? | return rewriter
  let limits ← (checkCallingConvention funcOp).toOption
  have hmax := limits.down.arguments
  if funcOp.getArgumentTypes.zipIdx.attach.all (fun ⟨(t, i), hmem⟩ =>
      t == .registerType (argRegister i (by
        have hindex := Array.snd_lt_of_mem_zipIdx hmem
        grind))) then
    return rewriter
  let extension ← (precolourArguments rewriter.ctx op hop).toOption
  return { rewriter with
    ctx := extension.ctx
    hasDoneAction := true
    worklistIn := by intro o ho; exact extension.operation_inBounds (rewriter.worklistIn o ho)
    anchorIn := by intro o ho; exact extension.operation_inBounds (rewriter.anchorIn o ho) }

/-- `precolourReturn` as a rewrite pattern on `riscv_cf.return`. -/
def precolourReturnPattern : RewritePattern OpCode := fun rewriter op hop => do
  if op.getOpType rewriter.ctx.raw != .riscv_cf .return then return rewriter
  let operands := op.getOperands rewriter.ctx.raw
  rlet true := decide (operands.size ≤ maxRegisterResults) | return rewriter
  have hmax : operands.size ≤ maxRegisterResults := by grind
  if operands.attach.zipIdx.attach.all (fun ⟨(v, i), hmem⟩ =>
      (v.val.getType rewriter.ctx.raw (OperationPtr.getOperands_inBounds (by grind) hop v.property)).val ==
        .registerType (retRegister i (by
          have hindex := Array.snd_lt_of_mem_zipIdx hmem
          simp only [Array.size_attach] at hindex
          omega))) then
    return rewriter
  let extension ← (precolourReturn rewriter.ctx op hop).toOption
  return { rewriter with
    ctx := extension.ctx
    hasDoneAction := true
    worklistIn := by intro o ho; exact extension.operation_inBounds (rewriter.worklistIn o ho)
    anchorIn := by intro o ho; exact extension.operation_inBounds (rewriter.anchorIn o ho) }

def RegisterPrecolouringPass.impl (ctx : WfIRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx.raw) : ExceptT String IO {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := do
  let functions := collectNestedFunctions ctx op hop
  for ⟨func, hmem⟩ in functions.val.attach do
    checkPrecolourable ctx func (functions.property func hmem)
  let pattern := RewritePattern.GreedyRewritePattern #[precolourArgumentsPattern, precolourReturnPattern]
  match pattern.applyInContext ctx op with
  | none => throw "Error while applying register-precolouring-riscv64"
  | some ctx => pure ctx

public def RegisterPrecolouringPass : Pass OpCode :=
  { name := "register-precolouring-riscv64"
    description := "Pin RV64 function arguments to a0-a7 and return values to a0-a1 through move copies, before register allocation."
    run := fun _ => RegisterPrecolouringPass.impl }

end Veir
