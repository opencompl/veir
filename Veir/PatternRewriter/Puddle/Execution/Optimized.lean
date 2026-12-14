module

public import Veir.PatternRewriter.Puddle.Execution.Optimized.Creation
public import Veir.PatternRewriter.Puddle.Execution.Optimized.Forward
public import Veir.PatternRewriter.Puddle.Execution.Optimized.Apply
public import Veir.PatternRewriter.Puddle.Execution.Optimized.Dispatch
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Puddle.Execution.Optimized.Creation
import all Veir.PatternRewriter.Puddle.Execution.Optimized.Dispatch
import all Veir.PatternRewriter.Puddle.Execution.Forward
import all Veir.PatternRewriter.Puddle.Execution.Optimized.Forward
import all Veir.PatternRewriter.Puddle.Execution.Optimized.Apply
import all Veir.PatternRewriter.Basic
import all Veir.IR.Basic

/-! Opt-in composition of indexed opcode dispatch, direct forwarding,
precompiled creation and direct application. Each stage and their composition
implement the same ordered semantics, including failure after matching. -/

namespace Veir.Puddle.Scoped.Optimized

public structure Plan where
  private index : Dispatch.Plan

public def compile (rules : List PatternDef) : Plan :=
  ⟨Dispatch.compileRows (rules.map (Forward.prepare (.general true)))⟩

public def Plan.size (p : Plan) := p.index.size

public def Plan.interpret (p : Plan) := p.index.interpret

public def Plan.run (p : Plan) : RewritePattern OpCode := fun rw o _ =>
  match p.index.select rw.ctx.raw o with
  | none => some rw
  | some hit => Apply.commit (o.getNumResults! rw.ctx.raw) hit rw o

@[noinline] public def Plan.applyInContext (p : Plan) (ctx : WfIRContext OpCode)
    (op : OperationPtr) (maxRounds : Nat := 10) :=
  RewritePattern.applyInContext p.run ctx op maxRounds

open Many Execution

private theorem index_run (p : Many.Index) :
    p.run = RewritePattern.GreedyRewritePattern #[RewritePattern.fromLocalRewrite p.interpret] := by
  funext rw o h
  rw [Many.single]
  simp only [Index.run, RewritePattern.fromLocalRewrite, Index.interpret]
  split
  · simp [*, finish]
  · simp [*]

namespace Creation

public def Plan.interpret (p : Plan) := p.index.interpret
public def Plan.run (p : Plan) := p.index.run

private theorem index_eq (ps : List PatternDef) :
    (compile ps).index = compileMany ps {strategy := .explicit} := by
  have h : prepare = Many.prepare := by
    funext p
    simp only [prepare, executable_eq]
    rfl
  rw [compile, h]
  rfl

public theorem interpret_eq (ps : List PatternDef) :
    (compile ps).interpret = ordered (ps.map PatternDef.lower) := by
  rw [Plan.interpret, index_eq, Many.interpret_eq]

public theorem run_eq (ps : List PatternDef) :
    (compile ps).run = RewritePattern.GreedyRewritePattern
      #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))] := by
  rw [Plan.run, index_eq, Many.run_eq]

public theorem apply_eq (ps : List PatternDef) (ctx : WfIRContext OpCode) (root : OperationPtr) :
    (compile ps).applyInContext ctx root =
      RewritePattern.applyInContext (RewritePattern.GreedyRewritePattern
        #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))]) ctx root 10 := by
  rw [Plan.applyInContext, index_eq, Many.apply_eq]

end Creation

namespace Forward

public def Plan.interpret (p : Plan) := p.index.interpret
public def Plan.run (p : Plan) := p.index.run

/-- A forwarding shortcut may change the capture type. We compare the success
flag and the interpreted result, both independent of that type. -/
private theorem prepare_eq (b : Mode) (p : PatternDef) :
    (∀ ctx o, ((prepare b p).exec.matchRoot ctx o).isSome =
      ((Execution.recipe p.rule).compile.matchRoot ctx o).isSome) ∧
    (prepare b p).exec.interpret = (Execution.recipe p.rule).compile.interpret := by
  simp only [prepare]
  split
  · exact ⟨direct_match _ _ _ _ (by assumption), direct_eq _ _ _ _ (by assumption)⟩
  · exact ⟨direct_match _ _ _ _ (by assumption), direct_eq _ _ _ _ (by assumption)⟩
  · rw [Creation.fused_eq, Creation.executable_eq]
    exact ⟨fun _ _ => rfl, rfl⟩
  · rw [Creation.executable_eq]
    exact ⟨fun _ _ => rfl, rfl⟩

private theorem sound (b : Mode) (ps : List PatternDef) (ctx : Context) (o : OperationPtr) :
    ∀ r ∈ ps.map (prepare b), Sound ctx o r := by
  intro r hr
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
  intro hit
  apply Many.prepare_ok ctx o p
  have h := (prepare_eq b p).1 ctx o
  simp only [probe, ne_eq, Option.map_eq_none_iff, ← Option.isSome_iff_ne_none] at hit ⊢
  exact h ▸ hit

private theorem search_eq (b : Mode) (ps : List PatternDef) (ctx : WfIRContext OpCode)
    (o : OperationPtr) :
    finish ctx (search ctx.raw o (ps.map (prepare b))) =
      ordered (ps.map PatternDef.lower) ctx o := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, ordered, ← Execution.interpret_pattern_eq p, ← (prepare_eq b p).2,
      search, List.findSome?_cons, Function.comp_apply]
    unfold probe Executable.interpret
    cases (prepare b p).exec.matchRoot ctx.raw o with
    | none => exact ih
    | some env =>
      simp only [Option.map_some, finish]
      cases (prepare b p).exec.rewrite ctx env <;> rfl

public theorem interpret_eq (ps : List PatternDef) :
    (compile ps).interpret = ordered (ps.map PatternDef.lower) := by
  funext ctx o
  simp only [Plan.interpret, compile, Index.interpret]
  rw [Many.index_eq _ _ _ _ (sound (.general false) ps ctx.raw o), search_eq]

public theorem run_eq (ps : List PatternDef) :
    (compile ps).run = RewritePattern.GreedyRewritePattern
      #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))] := by
  rw [Plan.run, index_run, ← interpret_eq]
  rfl

public theorem apply_eq (ps : List PatternDef) (ctx : WfIRContext OpCode) (root : OperationPtr) :
    (compile ps).applyInContext ctx root =
      RewritePattern.applyInContext (RewritePattern.GreedyRewritePattern
        #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))]) ctx root 10 := by
  rw [Plan.applyInContext, Index.applyInContext, ← run_eq]
  rfl

end Forward

namespace Dispatch

private theorem run_same (p : Plan) :
    p.run = RewritePattern.GreedyRewritePattern #[RewritePattern.fromLocalRewrite p.interpret] := by
  funext rw o h
  rw [Many.single]
  simp only [Plan.run, RewritePattern.fromLocalRewrite, Plan.interpret]
  split
  · simp [*, finish]
  · simp [*]

public theorem interpret_eq (ps : List PatternDef) :
    (compile ps).interpret = ordered (ps.map PatternDef.lower) := by
  funext ctx o
  unfold Plan.interpret compile
  rw [select_eq _ _ _ (by
    intro r hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    exact Many.prepare_ok _ _ _)]
  exact Many.search_eq ps ctx o

public theorem run_eq (ps : List PatternDef) :
    (compile ps).run = RewritePattern.GreedyRewritePattern
      #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))] := by
  rw [run_same, interpret_eq]

public theorem apply_eq (ps : List PatternDef) (ctx : WfIRContext OpCode) (root : OperationPtr) :
    (compile ps).applyInContext ctx root =
      RewritePattern.applyInContext (RewritePattern.GreedyRewritePattern
        #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))]) ctx root 10 := by
  rw [Plan.applyInContext, run_eq]

end Dispatch

public theorem interpret_eq (ps : List PatternDef) :
    (compile ps).interpret = ordered (ps.map PatternDef.lower) := by
  funext ctx o
  simp only [Plan.interpret, compile, Dispatch.Plan.interpret]
  rw [Dispatch.select_eq _ _ _ (Forward.sound (.general true) ps ctx.raw o), Forward.search_eq]

private theorem run_same (p : Plan) : p.run = p.index.run := by
  funext rw o h
  simp only [Plan.run, Dispatch.Plan.run]
  cases p.index.select rw.ctx.raw o
  · rfl
  · exact Apply.commit_eq _ rw o h

public theorem run_eq (ps : List PatternDef) :
    (compile ps).run = RewritePattern.GreedyRewritePattern
      #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))] := by
  rw [run_same, Dispatch.run_same, ← interpret_eq]
  rfl

public theorem apply_eq (ps : List PatternDef) (ctx : WfIRContext OpCode)
    (root : OperationPtr) (rounds : Nat) :
    (compile ps).applyInContext ctx root rounds =
      RewritePattern.applyInContext (RewritePattern.GreedyRewritePattern
        #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))]) ctx root rounds := by
  rw [Plan.applyInContext, run_eq]

end Veir.Puddle.Scoped.Optimized

namespace Veir.Puddle.Scoped.Many
open Optimized

/-- A merged index whose leaves can directly update the greedy worklist. -/
public structure Fused where
  index : Index

public def compileFused (ps : List PatternDef) (cfg : Config := {}) : Fused :=
  ⟨index cfg (ps.map (Forward.prepare .fused))⟩

public def Fused.run (p : Fused) : RewritePattern OpCode := Apply.Plan.run p.index

public theorem fused_interpret_eq (ps : List PatternDef) (cfg : Config) :
    (compileFused ps cfg).index.interpret = ordered (ps.map PatternDef.lower) := by
  funext ctx o
  simp only [compileFused, Index.interpret]
  rw [index_eq _ _ _ _ (Forward.sound .fused ps ctx.raw o), Forward.search_eq]

public theorem fused_eq (ps : List PatternDef) (cfg : Config) :
    (compileFused ps cfg).run = RewritePattern.GreedyRewritePattern
      #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))] := by
  rw [Fused.run, Apply.run_same, Optimized.index_run, fused_interpret_eq]

/-- A partial numbering of opcodes. The inverse only runs during preparation. -/
public structure RootSlots where
  slot : OpCode → Option Nat
  decode : Nat → OpCode
  inverse : ∀ c i, slot c = some i → decode i = c

private def tableSize (slot : OpCode → Option Nat) (keys : List OpCode) : Nat :=
  keys.foldr (fun c n => max ((slot c).getD 0 + 1) n) 0

private theorem slot_lt (slot : OpCode → Option Nat) (keys : List OpCode)
    (mem : c ∈ keys) (h : slot c = some i) : i < tableSize slot keys := by
  unfold tableSize
  induction keys with
  | nil => contradiction
  | cons k ks ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · simp only [h, Option.getD_some]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih mem) (Nat.le_max_right _ _)

/-- Store the array itself so its construction stays outside the worklist loop.
The slot function is part of the type so lookups always use the same numbering. -/
public inductive RootIndex (slots : RootSlots) where
  | dense (roots : Array (Option Decision))
  | fallback (index : Index)

/-- If a rule is outside the numbering, keep the original index for the
whole plan. A miss in a dense plan never needs a second lookup. -/
public def Fused.toDense (p : Fused) (slots : RootSlots) : RootIndex slots :=
  let keys := p.index.keys
  if keys.all (fun c => (slots.slot c).isSome) then
    .dense (Array.ofFn fun i : Fin (tableSize slots.slot keys) => p.index[slots.decode i.val]?)
  else .fallback p.index

@[inline] private def RootIndex.lookup {slots} (t : RootIndex slots) (c : OpCode) : Option Decision :=
  match t with
  | .dense roots =>
    match slots.slot c with
    | none => none
    | some i => if h : i < roots.size then roots[i] else none
  | .fallback idx => idx[c]?

private theorem lookup_eq (t : Index) (slots : RootSlots) :
    (Fused.toDense ⟨t⟩ slots).lookup = fun c => t[c]? := by
  funext c
  simp only [Fused.toDense]
  split
  next all =>
    simp only [RootIndex.lookup]
    cases h : slots.slot c with
    | none =>
      have absent : c ∉ t := fun mem => by
        have mapped := List.all_eq_true.mp all c (Std.HashMap.mem_keys.mpr mem)
        simp [h] at mapped
      exact (Std.HashMap.getElem?_eq_none absent).symm
    | some i =>
      simp only [Array.size_ofFn]
      split
      · simp only [Array.getElem_ofFn, slots.inverse c i h]
      next ge =>
        have absent : c ∉ t := fun mem =>
          ge (slot_lt slots.slot _ (Std.HashMap.mem_keys.mpr mem) h)
        exact (Std.HashMap.getElem?_eq_none absent).symm
  next => rfl

@[noinline] private def applyTree (rw : PatternRewriter OpCode) (o : OperationPtr)
    (root : Veir.Operation OpCode) (tree : Decision) : Option (PatternRewriter OpCode) :=
  match tree.evalAt rw.ctx.raw o root with
  | none => some rw
  | some hit => Apply.commit (o.getNumResults! rw.ctx.raw) hit rw o

@[inline] public def RootIndex.run {slots} (p : RootIndex slots) : RewritePattern OpCode := fun rw o _ =>
  let root := o.get! rw.ctx.raw
  match p.lookup root.opType with
  | none => some rw
  | some tree => applyTree rw o root tree

public theorem Fused.toDense_eq (p : Fused) (slots : RootSlots) :
    (p.toDense slots).run = p.run := by
  funext rw o h
  simp only [RootIndex.run, lookup_eq p.index slots, run, Apply.Plan.run, Index.select]
  cases p.index[(o.get! rw.ctx.raw).opType]? <;> rfl

end Veir.Puddle.Scoped.Many
