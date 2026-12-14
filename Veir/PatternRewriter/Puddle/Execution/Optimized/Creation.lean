module

public import Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Puddle.Execution.Rewrite
import all Veir.PatternRewriter.Puddle.Execution.Build
import all Veir.PatternRewriter.Puddle.Execution.Projections
import all Veir.IR.Basic

/-! # Multi-pattern index with precompiled creation -/

namespace Veir.Puddle.Scoped.Optimized.Creation

open Execution

/-- Share the ordinary structural matcher across the ablations. Only the
choice of creation compiler differs here. -/
private def executable (r : Recipe) (plan : Execution.Plan) (ss : List Step)
    (precompile : Bool) : Executable :=
  let steps := ss.toArray
  let count := plan.count
  let post := Projections.walk plan.table .fst r.checks
  let build := (if precompile then prepareBuild else Execution.prepareBuild) post.table r.replacement r.creation.decls
  let test := r.test
  let n := r.types.size
  let m := r.inputs.size
  ⟨r.code, post.Output, (fun ctx o data h => do
    guard (data.results.size == n && data.operands.size == m && test (h ▸ data.properties))
    let ops ← visit steps ctx (start o data count)
    post.run (ctx, ops)), build.apply⟩

/-- Reuse the single-rule emitter when it can return the final producer
directly. The general path handles zero or multiple results, among others. -/
private def fused (r : Recipe) (plan : Execution.Plan) (ss : List Step) : Many.Residual :=
  let e := executable r plan ss true
  let post := Projections.walk plan.table .fst r.checks
  let decls := r.creation.decls
  match h : Single.prepare? post.table r.replacement r.creation.decls with
  | none => .general e
  | some emit =>
    ⟨e, fun before x rw o => Single.insert emit x before rw o, by
      intro x rw o
      apply Single.insert_eq
      dsimp only [e, executable, ↓reduceIte]
      rw [prepareBuild_eq_reference]
      exact Single.prepare_eq _ _ _ h _ _,
     match hr : Single.preview? post.table decls with
     | none => none
     | some read => some ⟨read, by
        intro x p hp ctx
        dsimp only [e, executable, ↓reduceIte]
        rw [prepareBuild_eq_reference]
        refine (Single.prepare_eq _ _ _ h ctx x).trans ?_
        exact Single.preview_prepared _ _ _ hr h x p hp ctx⟩⟩

theorem fused_eq (r : Recipe) (plan : Execution.Plan) (ss : List Step) :
    (fused r plan ss).toExecutable = executable r plan ss true := by
  simp only [fused]
  split <;> rfl

private def prepare (p : PatternDef) : Many.Row :=
  let r := recipe p.rule
  let plan := r.prefix
  let ss := optimize plan.steps.toList 1
  ⟨.general (executable r plan ss true), Many.collect ss #[some ([], r.inputs.size)]⟩

public structure Plan where
  index : Many.Index

public def compile (ps : List PatternDef) : Plan :=
  ⟨Many.index {strategy := .explicit} (ps.map prepare)⟩

public def Plan.size (p : Plan) := p.index.size

public def Plan.applyInContext (p : Plan) (ctx : WfIRContext OpCode) (op : OperationPtr) :=
  p.index.applyInContext ctx op

theorem executable_eq (r : Recipe) (precompile : Bool) :
    executable r r.prefix (optimize r.prefix.steps.toList 1) precompile = r.compileWithSteps.1 := by
  unfold executable
  rw [prepareBuild_eq_reference]
  cases precompile <;> rfl
end Veir.Puddle.Scoped.Optimized.Creation
