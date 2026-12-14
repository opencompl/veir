module

import all Veir.PatternRewriter.Puddle.IR.Bytecode.Basic
import all Veir.PatternRewriter.Puddle.Execution.Build
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToFlat
import all Veir.PatternRewriter.Puddle.Execution.Projections
import all Veir.IR.Basic

namespace Veir.Puddle.Bytecode

open Scoped Execution

/-- Keep contextual checks and the creation compiler outside the hot loop.
Returning a bare function can cause Lean to eta-expand through the input. -/
structure Finish where
  run : Captures → Option (WfIRContext OpCode →
    Option (WfIRContext OpCode × Array OperationPtr × Array ValuePtr))

/-- Resolve the captures against the physical registers chosen by the block. -/
def postForPlan (precompile : Bool) (r : Recipe) (plan : Execution.Plan)
    (project : Entry → Entry) : Finish :=
  let table : Projections.Table OpCode Captures :=
    fun i => plan.origins[i]?.map fun e => (project e).project
  let post := Projections.walk table .fst r.checks
  let compile := if precompile then Optimized.Creation.prepareBuild else Execution.prepareBuild
  let build := compile post.table r.replacement r.creation.decls
  ⟨fun x => (post.run x).map fun env ctx => build.apply ctx env⟩

def postFor (precompile : Bool) (r : Recipe) (project : Entry → Entry) : Finish :=
  postForPlan precompile r r.prefix project

/-- Once checks succeed, either creation compiler implements the same action
on the corresponding assignment, even if subsequent writes fail. -/
private theorem finish_eq {σ : Type} {t : Projections.Table OpCode σ} {env : Option σ}
    {a : Option Env} (ok : Projections.Related t env a) (r : Recipe) (precompile : Bool) :
    env.map (fun x ctx => ((if precompile then Optimized.Creation.prepareBuild
      else Execution.prepareBuild) t r.replacement r.creation.decls).apply ctx x) =
      a.map (fun b ctx => (CreateProg.runDecls r.creation.decls ctx b).bind
        (Projections.replace r.replacement)) := by
  cases ok with
  | miss => rfl
  | hit x b h =>
    simp only [Option.map_some]
    congr 1
    funext ctx
    cases precompile
    · exact Execution.prepareBuild_eq h ctx r.replacement r.creation.decls
    · exact Optimized.Creation.prepareBuild_eq h ctx r.replacement r.creation.decls

theorem postFor_eq (precompile : Bool) (r : Recipe) (project : Entry → Entry)
    (ctx : Context) (ops ys : Matches) (a : Env) (h : Stable r.prefix ctx ops a)
    (he : ∀ (i : Nat) e, r.prefix.origins[i]? = some e → (project e).eval ctx ys = e.eval ctx ops) :
    (postFor precompile r project).run (ctx, ys) =
    (r.post.run (ctx, ops)).map (fun env ctx =>
      (Execution.prepareBuild r.post.table r.replacement r.creation.decls).apply ctx env) := by
  have agree : Projections.Agrees (fun i => r.prefix.origins[i]?.map fun e => (project e).project)
      (ctx, ys) a := by
    intro i
    rw [← h.now i]
    dsimp only
    cases hi : r.prefix.origins[i]? with
    | none => rfl
    | some e =>
      have eval (v : Entry) : v.project.eval (ctx, ys) = v.eval ctx ys := by cases v <;> rfl
      exact congrArg some ((eval (project e)).trans (he i e hi))
  exact (finish_eq (agree.walk .fst r.checks r.checks_ok) r precompile).trans
    (finish_eq (h.now.table.walk .fst r.checks r.checks_ok) r false).symm

theorem stable_of_visit (r : Recipe) (hg : r.graph.all structural = true)
    (ctx : Context) (o : OperationPtr) (ops : Matches)
    (accept : Execution.accepts ctx o r.code r.types.size r.inputs.size r.test = true)
    (hv : visit (optimize r.prefix.steps.toList 1).toArray ctx
      (start o (o.get! ctx) r.prefix.count) = some ops) :
    ∃ a, Stable r.prefix ctx ops a := by
  have h := root_ok ctx o r.handles r.code r.inputs r.types r.test r.prop r.root r.results
    r.arity r.graph hg
  simp only [accept, ↓reduceIte] at h
  rw [visit_optimize] at hv
  obtain ⟨ys, hw⟩ := h
  unfold Recipe.prefix at hv ⊢
  unfold Works at hw
  split at hw
  · rw [hv] at hw
    contradiction
  · obtain ⟨hit, _, stable⟩ := hw
    rw [hv] at hit
    cases hit
    exact ⟨_, stable⟩

end Veir.Puddle.Bytecode
