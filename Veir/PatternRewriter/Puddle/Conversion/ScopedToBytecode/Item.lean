module

import all Veir.PatternRewriter.Puddle.IR.Bytecode.Code
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Basic
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode.Jump
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode.Post
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Path
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode.Block
import all Veir.PatternRewriter.Puddle.Execution.Optimized.Creation
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Build
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToFlat
import all Veir.PatternRewriter.Puddle.Execution.Projections
import all Veir.IR.Basic
import all Veir.IR.OpCode

namespace Veir.Puddle.Bytecode

open Scoped Execution Many

/-- Flat programs use only the row. No additional lowering is necessary. -/
def flatItem (p : PatternDef) : Item :=
  let row := prepare p
  ⟨row, fun _ => ⟨fun ctx regs => (probe ctx regs[0]!.1 row.exec).map action, #[]⟩,
    fun ctx o => prepare_ok ctx o p, by
      intro ctx o layout regs h
      dsimp only
      rw [h.root]⟩

theorem flatItem_base (p : PatternDef) : (flatItem p).base = prepare p := rfl

@[inline] private def acceptsRoot (op : Op) (c : OpCode) (n m : Nat)
    (t : PropertyMatcher c) : Bool :=
  if h : op.opType = c then
    op.results.size == n && op.operands.size == m && t (h ▸ op.properties)
  else false

private theorem probe_eq (r : Recipe) (ctx : Context) (o : OperationPtr) :
    (probe ctx o (.general r.compile)).map action =
      if Execution.accepts ctx o r.code r.types.size r.inputs.size r.test then
        (visit (optimize r.prefix.steps.toList 1).toArray ctx
          (start o (o.get! ctx) r.prefix.count)).bind fun ops =>
          (r.post.run (ctx, ops)).map fun x ctx =>
            (Execution.prepareBuild r.post.table r.replacement r.creation.decls).apply ctx x
      else none := by
  simp only [probe, Residual.general, Executable.matchRoot, Recipe.compile, Recipe.compileWithSteps,
    compileSteps, Execution.accepts]
  by_cases h : (o.get! ctx).opType = r.code
  · simp only [h, ↓reduceDIte, guard, Option.bind_eq_bind, Option.pure_def]
    split <;> simp [failure, Option.map_bind, Function.comp_def]
    rfl
  · simp [h]

-- Pass the prepared continuation as an argument. If the compiler sees
-- only its run field, it can delay preparation until after a successful match.
@[noinline] private def mkAttempt (c : OpCode) (n m : Nat) (test : PropertyMatcher c)
    (block : Block) (post : Finish) : Attempt :=
  ⟨fun ctx regs =>
    if acceptsRoot regs[0]!.2 c n m test then
      (block.run ctx regs).bind fun ys => post.run (ctx, ys)
    else none, block.checks⟩

private def attempt (precompile fused : Bool) (r : Recipe) (plan : Execution.Plan)
    (steps : List Step) (layout : Layout) : Attempt :=
  let c := r.code
  let n := r.types.size
  let m := r.inputs.size
  let test := r.test
  let block := lowerBlock fused layout.size (cache layout m steps) plan
  let post := postForPlan precompile r plan block.project
  mkAttempt c n m test block post

private theorem attempt_eq (precompile fused : Bool) (r : Recipe)
    (hg : r.graph.all structural = true) (ctx : Context) (o : OperationPtr)
    (layout : Layout) (regs : Matches) (h : Valid ctx o layout regs) :
    (attempt precompile fused r r.prefix (optimize r.prefix.steps.toList 1) layout).run ctx regs =
      (probe ctx o (.general r.compile)).map action := by
  rw [probe_eq]
  dsimp only [attempt, mkAttempt]
  rw [h.root]
  have root : acceptsRoot (o, o.get! ctx).2 r.code r.types.size r.inputs.size r.test =
      Execution.accepts ctx o r.code r.types.size r.inputs.size r.test := by
    by_cases hc : (o.get! ctx).opType = r.code <;> simp [acceptsRoot, Execution.accepts, hc]
  rw [root]
  split
  next accept =>
    have hm : (o.get! ctx).operands.size = r.inputs.size := by
      dsimp only [Execution.accepts] at accept
      split at accept
      · simp only [Bool.and_eq_true_iff, beq_iff_eq] at accept
        exact accept.1.2
      · contradiction
    let steps := optimize r.prefix.steps.toList 1
    have run := lowerBlock_eq fused layout.size (cache layout r.inputs.size steps)
      r.prefix ctx regs h.size h.pos (cache_bound _ _ _)
    rw [h.cache_eq _ hm] at run
    have eq : steps.foldlM (Step.run ctx) #[(o, o.get! ctx)] =
        visit steps.toArray ctx (start o (o.get! ctx) r.prefix.count) := by
      rw [visit_eq, List.foldlM_toArray]
      rfl
    rw [eq] at run
    cases hv : visit steps.toArray ctx (start o (o.get! ctx) r.prefix.count) with
    | none =>
      rw [hv] at run
      rw [run]
      rfl
    | some ops =>
      rw [hv] at run
      obtain ⟨ys, hit, he⟩ := run
      obtain ⟨a, ha⟩ := stable_of_visit r hg ctx o ops accept hv
      rw [hit]
      exact postFor_eq precompile r _ ctx ops ys a ha he
  next => rfl

/-- Share the structural plan and optimized instructions with all layouts. -/
def makeItem (precompile fused : Bool) (p : PatternDef) : Item :=
  let r := recipe p.rule
  let plan := r.prefix
  let steps := optimize plan.steps.toList 1
  let base := Row.mk (.general (Optimized.Creation.executable r plan steps false))
    (collect steps #[some ([], r.inputs.size)])
  ⟨base, attempt precompile fused r plan steps, fun ctx o => prepare_ok ctx o p,
    attempt_eq precompile fused r (graph_structural p.rule)⟩

theorem makeItem_base (precompile fused : Bool) (p : PatternDef) :
    (makeItem precompile fused p).base = prepare p := rfl

end Veir.Puddle.Bytecode
