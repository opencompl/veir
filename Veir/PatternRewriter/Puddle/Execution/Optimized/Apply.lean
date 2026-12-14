module

public import Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Basic

/-! Direct application of the selected rewrite.
Only its result count has to survive from the original operation. -/
namespace Veir.Puddle.Scoped.Optimized.Apply
open Many

public abbrev Plan := Many.Index

public def compile (ps : List PatternDef) : Plan :=
  Many.compileMany ps {strategy := .explicit}

-- Preserve the greedy driver's flag even on the default value of a partial IR operation.
@[inline] def commit (before : Nat) (hit : Hit) (rw : PatternRewriter OpCode) (o : OperationPtr) :
    Option (PatternRewriter OpCode) := do
  let next ← hit.exec.apply before hit.env rw o
  return if next.hasDoneAction then next else {next with hasDoneAction := rw.hasDoneAction}

public def Plan.run (t : Plan) : RewritePattern OpCode := fun rw o _ =>
  match Many.Index.select t rw.ctx.raw o with
  | none => some rw
  | some hit => commit (o.getNumResults! rw.ctx.raw) hit rw o

@[noinline] public def Plan.applyInContext (t : Plan) (ctx : WfIRContext OpCode)
    (op : OperationPtr) : Option (WfIRContext OpCode) :=
  RewritePattern.applyInContext (Plan.run t) ctx op 10

theorem commit_eq (hit : Hit) (rw : PatternRewriter OpCode) (o : OperationPtr)
    (h : o.InBounds rw.ctx.raw) :
    commit (o.getNumResults! rw.ctx.raw) hit rw o =
    (do
      let next ← RewritePattern.fromLocalRewrite (fun ctx _ => finish ctx (some hit))
        { rw with hasDoneAction := false } o h
      return if next.hasDoneAction then next else { next with hasDoneAction := rw.hasDoneAction }) := by
  unfold commit
  congr 1
  rw [hit.exec.correct]
  exact hit.exec.applyHit_eq hit.env {rw with hasDoneAction := false} o h
    (fun ctx _ => finish ctx (some hit)) rfl

theorem run_same (t : Plan) : Plan.run t = Many.Index.run t := by
  funext rw o h
  simp only [Plan.run, Many.Index.run]
  cases Many.Index.select t rw.ctx.raw o
  · rfl
  · exact commit_eq _ rw o h

public theorem interpret_eq (ps : List PatternDef) :
    (compile ps).interpret = ordered (ps.map PatternDef.lower) :=
  Many.interpret_eq ps {strategy := .explicit}

public theorem run_eq (ps : List PatternDef) :
    Plan.run (compile ps) = RewritePattern.GreedyRewritePattern
      #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))] := by
  rw [run_same, compile, Many.run_eq]

public theorem apply_eq (ps : List PatternDef) (ctx : WfIRContext OpCode) (root : OperationPtr) :
    Plan.applyInContext (compile ps) ctx root =
      RewritePattern.applyInContext (RewritePattern.GreedyRewritePattern
        #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))]) ctx root 10 := by
  rw [Plan.applyInContext, run_eq]

end Veir.Puddle.Scoped.Optimized.Apply
