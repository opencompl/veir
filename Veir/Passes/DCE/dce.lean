module

public import Veir.Pass
public import Veir.PatternRewriter.Basic

namespace Veir

/-! We implement a dead code elimination pass. -/

public def eliminateDeadOp (rewriter: PatternRewriter OpCode) (op: OperationPtr)
    (_opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  if op.isTriviallyDead rewriter.ctx.raw then
    return ← rewriter.tryEraseOp op
  else
    return rewriter

def DCEPass.impl (ctx : WfIRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx.raw) : ExceptT String IO {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := do
  let pattern := RewritePattern.GreedyRewritePattern #[eliminateDeadOp]
  match RewritePattern.applyInContext pattern ctx op with
  | none => throw "Error while applying DCE"
  | some ctx => pure ctx

public def DCEPass : Pass OpCode :=
  { name := "dce"
    description := "Eliminate trivially dead operations: no regions, no used results, no memory writes, and not a block terminator."
    run := fun _ => DCEPass.impl }
