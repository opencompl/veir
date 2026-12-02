module

public import Veir.Pass
public import Veir.Rewriter.OperationScope

namespace Veir

/-!
  # Translating LLVM branches to gMIR

  The branch step of the `llvm-to-gmir` pass replaces every `llvm.br` by a
  `gmir.g_br` and every `llvm.cond_br` by a `gmir.g_brcond`, with the same
  operands and successors, as LLVM's `IRTranslator::translateBr`. It is written
  with folds over lists, so that it can be reasoned about.

  A `g_brcond` takes its first successor when its condition is not zero, an
  `llvm.cond_br` when its `i1` condition is one, so they agree on an `i1`.
-/

/-- `op` is one of the two LLVM branches that the step replaces. -/
public abbrev OperationPtr.IsLLVMBranch (op : OperationPtr) (ctx : IRContext OpCode)
    (hop : op.InBounds ctx := by grind) : Prop :=
  op.getOpType ctx hop = .llvm .br ∨ op.getOpType ctx hop = .llvm .cond_br

/--
  The gMIR branch that replaces the LLVM branch `op`, created in front of it, with
  the operands and successors of `op`.
-/
public def createGMIRBranch {initial : WfIRContext OpCode}
    (scope : OperationScope initial) (op : OperationPtr) (hop : op.InBounds scope.ctx.raw)
    (hbranch : op.IsLLVMBranch scope.ctx.raw hop := by grind) :
    Option (OperationScope initial × OperationPtr) :=
  let operands := op.getOperands scope.ctx.raw
  let successors := op.getSuccessors scope.ctx.raw
  have hoper : ∀ value ∈ operands, value.InBounds scope.ctx.raw := by grind
  have hsucc : ∀ block ∈ successors, block.InBounds scope.ctx.raw := by
    intro block hmem
    exact OperationPtr.getSuccessors_inBounds (by grind) hop hmem
  if hbr : op.getOpType scope.ctx.raw = .llvm .br then
    scope.createOp (.gmir .g_br) #[] operands successors #[] () (some (.before op))
  else
    let props : LLVMCondBrProperties := op.getProperties scope.ctx.raw (OpCode.llvm .cond_br)
    scope.createOp (.gmir .g_brcond) #[] operands successors #[]
      (GMIRBrCondProperties.mk props.operandSegmentSizes) (some (.before op))

/-- Replace `op` by a gMIR branch if it is an LLVM branch, and leave any other operation alone. -/
public def convertLLVMBranch {initial : WfIRContext OpCode}
    (scope : OperationScope initial) (op : OperationPtr) (hop : op.InBounds scope.ctx.raw) :
    Except String (OperationScope initial) := do
  rlet true := decide (op.IsLLVMBranch scope.ctx.raw hop) | return scope
  if hshape : op.getNumResults scope.ctx.raw = 0 ∧ op.getNumRegions scope.ctx.raw = 0 then
    match hcreated : createGMIRBranch scope op hop with
    | none => throw "llvm-to-gmir: cannot create a gMIR branch"
    | some (next, _) =>
      have hmono : ∀ ptr : GenericPtr, ptr.InBounds scope.ctx.raw → ptr.InBounds next.ctx.raw := by
        unfold createGMIRBranch at hcreated
        dsimp only at hcreated
        split at hcreated <;> grind
      have hop' : op.InBounds next.ctx.raw := by
        have h := hmono (.operation op) (by simpa using hop)
        simpa using h
      have hcounts : op.getNumResults next.ctx.raw = 0 ∧ op.getNumRegions next.ctx.raw = 0 := by
        unfold createGMIRBranch at hcreated
        dsimp only at hcreated
        split at hcreated <;> grind
      return next.eraseOp op (fun _ => hcounts.2)
        (by grind [OperationPtr.hasUses_eq_false_iff_hasUses_getResult_eq_false]) hop'
  else throw "llvm-to-gmir: a branch has results or regions"

/--
  Replace every LLVM branch of the module by a gMIR branch. The operations to
  visit are fixed up front, so the branches the step creates are not visited.
-/
public def convertLLVMBranches (ctx : WfIRContext OpCode) (root : OperationPtr)
    (hroot : root.InBounds ctx.raw) :
    Except String {ctx' : WfIRContext OpCode // root.InBounds ctx'.raw} := do
  let (scope, _) ← OperationScope.traverse ctx () fun scope op _ hop _ => do
    let next ← convertLLVMBranch scope op hop
    return (next, ())
  scope.finish root hroot

end Veir
