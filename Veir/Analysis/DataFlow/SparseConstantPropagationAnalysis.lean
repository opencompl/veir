module

public import Veir.Analysis.DataFlow.Domains.ConstantDomain
public import Veir.Analysis.DataFlow.SparseForwardDataFlowAnalysis
import Veir.Analysis.DataFlow.Printer
import Veir.Interfaces.FoldInterfaces
public import Veir.Interfaces.FoldInterfaces

public section

namespace Veir

namespace SparseConstantPropagation

def kind : AnalysisKind :=
  .sparseConstantPropagation

/--
Sparse constant propagation transfer function.
- operations with regions conservatively force results to `⊤`,
- any operand at `⊥` leave results as `⊥` and delay propagation,
- otherwise we try to fold and return the result (if there isn't 
  a result from the fold, return `⊤`)
-/
def transfer
    (op : OperationPtr)
    (operandLatticeElements : Array AbstractConstant)
    (irCtx : WfIRContext OpCode) (hop : op.InBounds irCtx.raw := by grind) : Array AbstractConstant :=
  let numResults := op.getNumResults irCtx.raw hop
  let opType := op.getOpType irCtx.raw hop

  -- Don't try to simulate the results of an operation with regions as we
  -- can't guarantee that folding will be out-of-place. We don't allow
  -- in-place folds as the desire here is for simulated execution, and not
  -- general folding.
  if op.getNumRegions irCtx.raw hop ≠ 0 then
    Array.replicate numResults ⊤

  -- Wait until every operand lattice has been initialized before trying to
  -- infer a result.
  else if operandLatticeElements.any (· = ⊥) then
    Array.replicate numResults ⊥
  
  -- Grab constant out of constant like operation
  else if opType.isConstantLike then
    (op.getResults irCtx.raw hop).attach.map fun result =>
      (result.val.constantValue irCtx.raw
        (OperationPtr.getResults_mem_inBounds hop result.val result.property)).map
        (AbstractConstant.constant ·) |>.getD ⊤

  -- Attempt folding the lattice elements of the operands
  else
    let constantOperands := operandLatticeElements.map fun
      | .constant value => some value
      | _ => none
    match opType.foldsTo (op.getProperties irCtx.raw opType hop)
        (op.getResultTypes irCtx.raw hop) constantOperands with
    | some results =>
      results.map fun result =>
        AbstractConstant.ofFoldDecision result operandLatticeElements
    | none =>
        Array.replicate numResults ⊤

end SparseConstantPropagation

private def printer : DataFlowPrinter :=
  .sparse "constant" .sparseConstant

def SparseConstantPropagationAnalysis : DataFlowAnalysis :=
  { SparseForwardDataFlowAnalysis.new
      .sparseConstant
      SparseConstantPropagation.kind
      (fun op operands ctx hop => SparseConstantPropagation.transfer op operands ctx hop) with
    printer? := some printer }

end Veir
