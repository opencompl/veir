module

public import Veir.PatternRewriter.Puddle.IR.Bytecode.Code
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Code
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Basic
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Path
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode.Jump
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode.Branch
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode.Item
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode.Groups
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.IR.Basic
import all Veir.IR.OpCode
import all Veir.PatternRewriter.Basic

namespace Veir.Puddle.Bytecode
open Scoped Execution Many

/-! Compiled multi-rule matching with explicit failure PCs. The proof of
`apply_eq` covers every stage and budget. It is about the compiler output,
so clients that edit instructions need a new justification. -/

public inductive Stage where
  /-- Flat switches and failure jumps to unmodified executables. -/
  | flat
  /-- Also share producer reads with later switches and residual probes. -/
  | registers
  /-- Specialize structural checks and projections to the live registers. -/
  | fused
  /-- Select fused blocks for overlapping buckets, explicit trees elsewhere. -/
  | hybrid
  deriving BEq, Repr

public structure Config where
  stage : Stage := .fused
  budget : Nat := 8
  minRows : Nat := 2
  extraCopies : Nat := 3
  /-- Precompile creation for register and fused blocks. -/
  precompileCreation : Bool := false

/-- A conservative heuristic for hybrid dispatch. If two candidates require
the same nonempty sequence of path facts, they can reuse all those observations.
Otherwise keep the ordinary explicit tree for this root. -/
private def overlap (rs : List Row) : Bool := Id.run do
  let mut seen : Std.HashSet Facts := {}
  for r in rs do
    if !r.facts.isEmpty then
      if seen.contains r.facts then return true
      seen := seen.insert r.facts
  return false

private def baseRows (bank : Bank n) (rs : List (Fin n)) := rs.map fun i => (bank i).base

private theorem expected_eq (bank : Bank n) (rs : List (Fin n)) (ctx : Context) (o : OperationPtr) :
    expected bank rs ctx o = (search ctx o (baseRows bank rs)).map action := by
  induction rs with
  | nil => rfl
  | cons i rs ih =>
    simp only [expected, baseRows, Item.eval, search, List.map_cons, List.findSome?_cons,
      Function.comp_apply] at ih ⊢
    cases probe ctx o (bank i).base.exec with
    | none => exact ih
    | some => rfl

private def treeCfg (cfg : Config) : Many.Config :=
  ⟨cfg.budget, cfg.minRows, .explicit, cfg.extraCopies⟩

private def bucket (cfg : Config) (bank : Bank n) (rs : List (Fin n)) (b : Builder n) :
    Destination × Builder n :=
  if cfg.stage == .hybrid && !overlap (baseRows bank rs) then
    (.tree (compileBucket (treeCfg cfg) (baseRows bank rs)), b)
  else
    let flat := cfg.stage == .flat
    let layout : Layout := if flat then #[] else #[none]
    let (pc, b) := Bytecode.build bank cfg.minRows cfg.budget (cfg.extraCopies * rs.length) [] layout rs b
    (if flat then .flat pc else .registers pc, b)

private theorem bucket_ok (cfg : Config) (bank : Bank n) (rs : List (Fin n)) (b : Builder n)
    (hb : Good bank b) :
    let out := bucket cfg bank rs b
    Extends b.mem out.2.mem ∧ Good bank out.2 ∧
    ∀ mem, Extends out.2.mem mem → ∀ cap ctx o,
      Destination.run mem cap ctx o out.1 = expected bank rs ctx o := by
  unfold bucket
  split
  · refine ⟨.refl _, hb, ?_⟩
    intro mem ext cap ctx o
    rw [expected_eq]
    apply congrArg (Option.map action)
    exact buildTree_eq ctx o (fun rows => Packed.leaf (rows.map Row.exec)) Branches.pack
      (Packed.evalAt ctx o (o.get! ctx)) (fun rows => by
        rw [Packed.evalAt]
        exact leaf_eq ctx o rows) (pack_eq ctx o)
      cfg.minRows cfg.budget (cfg.extraCopies * (baseRows bank rs).length) [] (baseRows bank rs)
      (by
        intro r hr
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
        exact (bank i).sound ctx o)
  · have ok := build_ok bank cfg.minRows cfg.budget (cfg.extraCopies * rs.length) [] (if cfg.stage == .flat then #[] else #[none]) rs b hb
    dsimp only
    by_cases e : (cfg.stage == .flat) = true
    · simp only [e, ↓reduceIte] at ok ⊢
      refine ⟨ok.ext, ok.good, ?_⟩
      intro mem ext cap ctx o
      exact ok.runs mem ext ctx o
    · simp only [ite_eq_right e] at ok ⊢
      refine ⟨ok.ext, ok.good, ?_⟩
      intro mem ext cap ctx o
      have h := ok.runs mem ext ctx o
      rw [ite_eq_right (by decide)] at h
      exact h _ (valid_start ctx o)


private def groups (bank : Bank n) (rs : List (Fin n)) : Std.HashMap OpCode (List (Fin n)) :=
  rs.foldr (fun i t =>
    let k := (bank i).base.exec.code
    t.insert k (i :: t[k]?.getD [])) {}

private theorem groups_eq (bank : Bank n) (rs : List (Fin n)) (ctx : Context) (o : OperationPtr) :
    expected bank ((groups bank rs)[(o.get! ctx).opType]?.getD []) ctx o =
      expected bank rs ctx o := by
  induction rs with
  | nil => simp [groups]
  | cons i rs ih =>
    simp only [groups, List.foldr_cons, Std.HashMap.getElem?_insert, beq_iff_eq] at ih ⊢
    by_cases e : (o.get! ctx).opType = (bank i).base.exec.code
    · simp only [← e, ↓reduceIte, Option.getD_some, expected, List.findSome?_cons] at ih ⊢
      rw [ih]
    · simp only [ite_eq_right (Ne.symm e)]
      rw [ih]
      simp [expected, Item.eval, probe, Executable.matchRoot, e]

private abbrev Roots := Std.HashMap OpCode Destination

private def emitRoots (cfg : Config) (bank : Bank n) (rows : OpCode → List (Fin n)) :
    List OpCode → Builder n → Roots × Builder n
  | [], b => ({}, b)
  | k :: keys, b =>
    let (dest,b) := bucket cfg bank (rows k) b
    let (t,b) := emitRoots cfg bank rows keys b
    (t.insert k dest, b)

private theorem emitRoots_ok (cfg : Config) (bank : Bank n) (rows : OpCode → List (Fin n))
    (keys : List OpCode) (b : Builder n) (hb : Good bank b) :
    let out := emitRoots cfg bank rows keys b
    Extends b.mem out.2.mem ∧
      ∀ k, match out.1[k]? with
      | none => k ∉ keys
      | some dest => ∀ cap ctx o, Destination.run out.2.mem cap ctx o dest = expected bank (rows k) ctx o := by
  induction keys generalizing b with
  | nil => exact ⟨.refl _, by simp [emitRoots]⟩
  | cons k keys tail =>
    have h := bucket_ok cfg bank (rows k) b hb
    simp only [emitRoots]
    generalize bucket cfg bank (rows k) b = a at h ⊢
    obtain ⟨dest,b'⟩ := a
    obtain ⟨ext,ok⟩ := tail b' h.2.1
    refine ⟨h.1.trans ext, ?_⟩
    intro s
    rw [Std.HashMap.getElem?_insert]
    by_cases e : k = s
    · subst s
      simp only [beq_self_eq_true, ↓reduceIte]
      exact h.2.2 _ ext
    · simp only [beq_iff_eq, e, ↓reduceIte]
      specialize ok s
      cases hpc : (emitRoots cfg bank rows keys b').1[s]? <;> rw [hpc] at ok
      · simp [Ne.symm e, ok]
      · exact ok

private def assemble (cfg : Config) (bank : Bank n) (rs : List (Fin n)) : Code :=
  let g := groups bank rs
  let out := emitRoots cfg bank (fun k => g[k]?.getD []) g.keys {}
  ⟨out.1, out.2.mem, min 4 cfg.budget + 1⟩

private theorem assemble_eq (cfg : Config) (bank : Bank n) (rs : List (Fin n))
    (ctx : Context) (o : OperationPtr) :
    (assemble cfg bank rs).select ctx o = expected bank rs ctx o := by
  let g := groups bank rs
  let k := (o.get! ctx).opType
  have ok := (emitRoots_ok cfg bank (fun k => g[k]?.getD []) g.keys {} (good_empty bank)).2 k
  rw [← groups_eq]
  simp only [assemble, Code.select]
  cases h : (emitRoots cfg bank (fun k => g[k]?.getD []) g.keys {}).1[k]? with
  | some dest =>
    rw [h] at ok
    exact ok _ ctx o
  | none =>
    rw [h] at ok
    have miss : g[k]? = none :=
      Std.HashMap.getElem?_eq_none fun h => ok (Std.HashMap.mem_keys.mpr h)
    rw [miss]
    rfl

private def prepareItem (cfg : Config) (p : PatternDef) : Item :=
  if cfg.stage == .flat then flatItem p
  else makeItem cfg.precompileCreation (cfg.stage != .registers) p

/-- Number each input rule once. A code address may be reused only for the
same rule, register layout and rejection continuation. -/
public def compile (rules : List PatternDef) (cfg : Config := {}) : Code :=
  let items := (rules.map (prepareItem cfg)).toArray
  assemble cfg (fun i : Fin items.size => items[i]) (List.finRange items.size)

private theorem select_eq (rules : List PatternDef) (cfg : Config) (ctx : Context)
    (o : OperationPtr) :
    (compile rules cfg).select ctx o = (search ctx o (rules.map prepare)).map action := by
  simp only [compile, assemble_eq, expected_eq]
  congr 2
  unfold baseRows
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp [prepareItem]
    split <;> rfl

/-- The first accepted matcher commits the search, even if its builder fails. -/
public theorem interpret_eq (ps : List PatternDef) (cfg : Config) :
    (compile ps cfg).interpret = ordered (ps.map PatternDef.lower) := by
  funext ctx o
  rw [Code.interpret, select_eq, ← Many.search_eq]
  cases search ctx.raw o (ps.map prepare) <;> rfl

public theorem run_eq (ps : List PatternDef) (cfg : Config) :
    (compile ps cfg).run = RewritePattern.GreedyRewritePattern
      #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))] := by
  rw [← interpret_eq ps cfg]
  funext rw o h
  rw [Many.single]
  simp only [Code.run, RewritePattern.fromLocalRewrite, Code.interpret]
  split <;> simp [*]

/-- The equality includes the entire worklist and all greedy rounds. -/
public theorem apply_eq (ps : List PatternDef) (cfg : Config) (ctx : WfIRContext OpCode)
    (root : OperationPtr) (rounds : Nat) :
    (compile ps cfg).applyInContext ctx root rounds =
      RewritePattern.applyInContext (RewritePattern.GreedyRewritePattern
        #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))]) ctx root rounds := by
  rw [Code.applyInContext, run_eq]

end Veir.Puddle.Bytecode
