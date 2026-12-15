module

public import Veir.PatternRewriter.Puddle.ScopedExecution
import all Veir.PatternRewriter.Puddle.ScopedExecution
import all Veir.IR.Basic
import all Veir.PatternRewriter.Basic
import all Veir.IR.OpCode

/-! # Compiling ordered sets of scoped Puddle patterns

A matrix row contains a residual executable and necessary facts inferred from
its structural bytecode. Only the facts may be reordered. Property predicates,
inspections, creation and replacement stay in the original executable.

Use `compileMany ps cfg` for a certified plan. The intermediate rows and
branches are deliberately inspectable and editable. After editing facts by
hand the original equivalence theorem no longer applies. Transforming the
scoped patterns first and recompiling gives an instance of `run_eq` for free.
-/

namespace Veir.Puddle.Scoped.Program.Many

open Execution

public section

/-- An edge specifies both the operand to follow and the required result number.
Paths are stored in reverse order, with the outermost edge at the end. -/
abbrev Path := List (Nat × Nat)

structure Shape where
  code : OpCode
  results : Nat
  inputs : Nat
  deriving DecidableEq, Hashable, Repr

abbrev Facts := List (Path × Shape)

structure Row where
  exec : Executable
  facts : Facts

end

private def read (ctx : Context) (root : Veir.Operation OpCode) :
    Path → Option (Veir.Operation OpCode)
  | [] => some root
  | (i, k) :: tail => do
    let parent ← read ctx root tail
    let operand ← parent.operands[i]?
    let .opResult r := operand.value | none
    guard (r.index == k)
    return r.op.get! ctx

private def shape (op : Veir.Operation OpCode) : Shape :=
  ⟨op.opType, op.results.size, op.operands.size⟩

/-- Track only slots whose path and arity are known. A non-fused load or
an unsupported source simply contributes no discriminator. -/
private abbrev Slots := Array (Option (Path × Nat))

private def extend (slots : Slots) (src : Source) (k : Nat) : Option Path := do
  let .operand j i := src | none
  let some (p, m) ← slots[j]? | none
  guard (i < m)
  return (i, k) :: p

private def collect : List Step → Slots → Facts
  | [], _ => []
  | .follow src k c n m _ :: ss, slots =>
    match extend slots src k with
    | some p => (p, ⟨c, n, m⟩) :: collect ss (slots.push (some (p, m)))
    | none => collect ss (slots.push none)
  | .load .. :: ss, slots => collect ss (slots.push none)
  | _ :: ss, slots => collect ss slots

private def Tracks (ctx : Context) (root : Veir.Operation OpCode)
    (slots : Slots) (ops : Matches) :=
  slots.size = ops.size ∧ ∀ (j : Nat) p m, slots[j]? = some (some (p, m)) →
    ∃ v : OperationPtr × Veir.Operation OpCode, ops[j]? = some v ∧ read ctx root p = some v.2 ∧ v.2.operands.size = m

private theorem Tracks.push {ctx root slots ops} (h : Tracks ctx root slots ops)
    (v : OperationPtr × Veir.Operation OpCode) (s : Option (Path × Nat))
    (hs : ∀ p m, s = some (p, m) → read ctx root p = some v.2 ∧ v.2.operands.size = m) :
    Tracks ctx root (slots.push s) (ops.push v) := by
  refine ⟨by simp [h.1], ?_⟩
  intro j p m hj
  by_cases e : j = slots.size
  · exact ⟨v, by simp [e, h.1], hs p m (by simpa [e] using hj)⟩
  · simp only [Array.getElem?_push, ← h.1, e, ↓reduceIte] at hj ⊢
    exact h.2 j p m hj

private theorem Tracks.follow {ctx root slots ops} (h : Tracks ctx root slots ops)
    (src : Source) (r : OpResultPtr) (e : src.read ops = .opResult r)
    (p : Path) (hp : extend slots src r.index = some p) :
    read ctx root p = some (r.op.get! ctx) := by
  cases src with
  | result => simp [extend] at hp
  | operand j i =>
    simp only [extend, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨_ | ⟨q,m⟩, hj, hp⟩ := hp
    · contradiction
    have him : i < m := by
      by_cases lt : i < m
      · exact lt
      · simp [guard, lt, failure] at hp
    simp [guard, him] at hp
    subst p
    obtain ⟨v, hv, he, hm⟩ := h.2 j q m hj
    obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp hv
    have hi : i < ops[j].2.operands.size := by simpa only [hm] using him
    simp only [Source.read, getElem!_pos ops j hj, getElem!_pos ops[j].2.operands i hi] at e
    simp [read, he, Array.getElem?_eq_getElem hi, e, guard]

private theorem capture_ok {ctx ops o c n m test ys}
    (h : capture ctx ops o c n m test = some ys) :
    ys = ops.push (o, o.get! ctx) ∧ shape (o.get! ctx) = ⟨c, n, m⟩ := by
  simp only [capture] at h
  split at h <;> simp [shape] at * <;> grind

private def Holds (ctx : Context) (root : Veir.Operation OpCode) (fs : Facts) :=
  ∀ p s, (p,s) ∈ fs → (read ctx root p).map shape = some s

private theorem collect_ok {ctx root} (ss : List Step) {slots ops ys}
    (h : Tracks ctx root slots ops) (ok : ss.foldlM (Step.run ctx) ops = some ys) :
    Holds ctx root (collect ss slots) := by
  induction ss generalizing slots ops with
  | nil => simp [collect, Holds]
  | cons s ss ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨next, hs, ht⟩ := ok
    cases s with
    | load src c n m test =>
      simp only [Step.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨o, _, ho⟩ := hs
      rw [(capture_ok ho).1] at ht
      exact ih (h.push _ none (by simp)) ht
    | follow src k c n m test =>
      simp only [Step.run] at hs
      cases e : src.read ops with
      | blockArgument => simp [e] at hs
      | opResult r =>
        have hidx : r.index = k := by
          by_cases eq : r.index = k
          · exact eq
          · simp [e, guard, eq, failure] at hs
        subst k
        simp [e, guard] at hs
        obtain ⟨rfl, he⟩ := capture_ok hs
        simp only [collect]
        split
        next p hp =>
          have hr := h.follow src r e p hp
          have hm : (r.op.get! ctx).operands.size = m := congrArg Shape.inputs he
          have rest := ih (h.push _ (some (p, m)) (by simp [hr, hm])) ht
          intro q t hq
          rcases List.mem_cons.mp hq with eq | mem
          · cases eq
            simp [hr, he]
          · exact rest q t mem
        next => exact ih (h.push _ none (by simp)) ht
    | reject => simp [Step.run] at hs
    | _ =>
      simp only [Step.run] at hs
      split at hs
      · cases hs
        exact ih h ht
      · contradiction

/-- Collect facts before erasing the structural instructions into a matcher. -/
public def prepare (p : PatternDef) : Row :=
  let r := recipe p.rule
  let (exec, steps) := r.compileWithSteps
  ⟨exec, collect steps #[some ([], r.inputs.size)]⟩

private structure Hit where
  exec : Executable
  env : exec.Captured

@[inline] private def probe (ctx : Context) (o : OperationPtr) (e : Executable) : Option Hit :=
  (e.matchRoot ctx o).map fun x => ⟨e, x⟩

private def Sound (ctx : Context) (o : OperationPtr) (r : Row) :=
  probe ctx o r.exec ≠ none → Holds ctx (o.get! ctx) r.facts

private theorem prepare_ok (ctx : Context) (o : OperationPtr) (p : PatternDef) :
    Sound ctx o (prepare p) := by
  unfold prepare
  generalize recipe p.rule = r
  simp only [Sound, probe, Executable.matchRoot, Recipe.compileWithSteps]
  by_cases hc : (o.get! ctx).opType = r.code <;> simp only [hc, ↓reduceDIte]
  · intro ok
    by_cases pass : ((o.get! ctx).results.size == r.types.size &&
        (o.get! ctx).operands.size == r.inputs.size &&
        r.test (hc ▸ (o.get! ctx).properties)) = true
    · simp only [guard, pass, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        visit_eq, List.foldlM_toArray] at ok
      generalize he : List.foldlM (Step.run ctx) (start o (o.get! ctx) r.prefix.count)
        (optimize r.prefix.steps.toList 1) = res at ok
      cases res with
      | none => simp at ok
      | some ys =>
        apply collect_ok _ _ he
        have hm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).2
        simp only [beq_iff_eq] at hm
        refine ⟨by simp [start], ?_⟩
        intro j q m h
        cases j <;> simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨(o, o.get! ctx), by simp [start], rfl, hm⟩
    · simp [guard, pass, failure] at ok
  · simp

/-- Stable buckets. Build from the end so early alternatives remain first. -/
private def buckets {α : Type} [BEq α] [Hashable α] (key : Row → α) (rs : List Row) :
    Std.HashMap α (List Row) :=
  rs.foldr (fun r t =>
    let k := key r
    t.insert k (r :: t[k]?.getD [])) {}

private theorem buckets_eq {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (key : Row → α) (rows : List Row) (k : α) :
    (buckets key rows)[k]?.getD [] = rows.filter (fun r => key r == k) := by
  induction rows with
  | nil => simp [buckets]
  | cons r rs ih =>
    unfold buckets at *
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert, List.filter_cons]
    by_cases e : key r = k <;> simp [e, ih]

/-- The fallback is shared by all arms, including a hit on the structural
key followed by a failed residual guard. No wildcard row is duplicated. -/
public inductive Decision where
  | leaf (rules : List Executable)
  | choice (first fallback : Decision)
  | switch (path : Path) (keys : List (Option Shape)) (branch : Option Shape → Decision)

/-- Share the record fetched for root dispatch across all remaining probes.
The equality check is still needed because a Decision can be edited by a client. -/
@[inline] private def probeAt (ctx : Context) (o : OperationPtr) (root : Veir.Operation OpCode)
    (e : Executable) : Option Hit :=
  if h : root.opType = e.code then
    (e.visit ctx o root h).map fun x => ⟨e, x⟩
  else none

private def Decision.evalAt (ctx : Context) (o : OperationPtr) (root : Veir.Operation OpCode) :
    Decision → Option Hit
  | .leaf rs => rs.findSome? (probeAt ctx o root)
  | .choice a b => a.evalAt ctx o root <|> b.evalAt ctx o root
  | .switch path _ branch => (branch ((read ctx root path).map shape)).evalAt ctx o root

private def Decision.eval (ctx : Context) (o : OperationPtr) (d : Decision) : Option Hit :=
  d.evalAt ctx o (o.get! ctx)

private theorem eval_leaf (ctx : Context) (o : OperationPtr) (rs : List Executable) :
    (Decision.leaf rs).eval ctx o = rs.findSome? (probe ctx o) := by
  simp only [Decision.eval, Decision.evalAt]
  have h : probeAt ctx o (o.get! ctx) = probe ctx o := by
    funext e
    simp only [probeAt, probe, Executable.matchRoot]
    split <;> rfl
  rw [h]

private theorem eval_switch (ctx : Context) (o : OperationPtr) (p : Path) keys branch :
    (Decision.switch p keys branch).eval ctx o =
    (branch ((read ctx (o.get! ctx) p).map shape)).eval ctx o := rfl

private def leaf (rs : List Row) := Decision.leaf (rs.map Row.exec)

private def column (p : Path) (r : Row) := r.facts.lookup p

private def pivot (row : Row) (used : List Path) : Option Path :=
  row.facts.findSome? fun (p,_) => if used.contains p then none else some p

/-- Compile a run of rows requiring the same observation, then continue at
the first wildcard. Budget exhaustion always falls back to the residuals. -/
private def build (minRows : Nat) : Nat → List Path → List Row → Decision
  | 0, _, rs => leaf rs
  | _+1, _, [] => leaf []
  | fuel+1, used, r :: rs =>
    if (r :: rs).length < minRows then leaf (r :: rs) else
    match pivot r used with
    | none => .choice (leaf [r]) (build minRows fuel used rs)
    | some p =>
      let uses := fun row => (column p row).isSome
      let block := (r :: rs).takeWhile uses
      let rest := (r :: rs).dropWhile uses
      let t := (buckets (column p) block).map fun _ group => build minRows fuel (p :: used) group
      let test := Decision.switch p t.keys fun k => t[k]?.getD (leaf [])
      .choice test (build minRows fuel used rest)

public structure Config where
  /-- Maximum recursive splits on a path, including skips past a wildcard.
  Zero gives just root dispatch. One permits a single producer switch. -/
  budget : Nat := 8
  /-- Stop splitting when fewer rows remain in this subproblem. -/
  minRows : Nat := 2

public abbrev Index := Std.HashMap OpCode Decision

public def index (cfg : Config) (rows : List Row) : Index :=
  (buckets (fun r => r.exec.code) rows).map fun _ group => build cfg.minRows cfg.budget [] group

@[inline] private def Index.select (t : Index) (ctx : Context) (o : OperationPtr) : Option Hit :=
  let root := o.get! ctx
  match t[root.opType]? with
  | none => none
  | some tree => tree.evalAt ctx o root

@[inline] private def finish (ctx : WfIRContext OpCode) (selected : Option Hit) :
    Option (WfIRContext OpCode × Option (Array OperationPtr × Array ValuePtr)) := do
  let some hit := selected | return (ctx, none)
  let (ctx, ops, vs) ← hit.exec.rewrite ctx hit.env
  return (ctx, some (ops, vs))

public def Index.interpret (t : Index) : LocalRewritePattern OpCode := fun ctx o =>
  finish ctx (t.select ctx.raw o)

/-- A miss leaves the worklist and previous action flag untouched. On a hit
consume the captures directly. Keeping a closure over them in a greedy array
would retain the original IR context across creation. -/
public def Index.run (t : Index) : RewritePattern OpCode := fun rw o h =>
  match t.select rw.ctx.raw o with
  | none => some rw
  | some hit => do
    let next ← RewritePattern.fromLocalRewrite (fun ctx _ => finish ctx (some hit))
      { rw with hasDoneAction := false } o h
    return if next.hasDoneAction then next else { next with hasDoneAction := rw.hasDoneAction }

/-- Compile the specialization of the worklist driver here once, independently
of the number of clients and the inlining policy for their builders. -/
@[noinline] public def Index.applyInContext (t : Index) (ctx : WfIRContext OpCode)
    (root : OperationPtr) (maxRounds : Nat := 10) : Option (WfIRContext OpCode) :=
  RewritePattern.applyInContext t.run ctx root maxRounds

/-- Prepare one reusable index. The input list defines priority. -/
public def compileMany (ps : List PatternDef) (cfg : Config := {}) : Index :=
  index cfg (ps.map prepare)

private def search (ctx : Context) (o : OperationPtr) (rs : List Row) :=
  rs.findSome? (probe ctx o ∘ Row.exec)

private theorem leaf_eq (ctx : Context) (o : OperationPtr) (rs : List Row) :
    (leaf rs).eval ctx o = search ctx o rs := by
  simp [leaf, eval_leaf, search, List.findSome?_map]

private theorem choose_eq (ctx : Context) (o : OperationPtr) (a b : Decision) :
    (Decision.choice a b).eval ctx o = (a.eval ctx o).or (b.eval ctx o) := by
  unfold Decision.eval
  simp only [Decision.evalAt]
  cases a.evalAt ctx o (o.get! ctx) <;> rfl

private theorem filter_eq {α : Type} [BEq α] [LawfulBEq α]
    (ctx : Context) (o : OperationPtr) (rs : List Row) (key : Row → α) (k : α)
    (ok : ∀ r ∈ rs, probe ctx o r.exec ≠ none → key r = k) :
    search ctx o (rs.filter (fun r => key r == k)) = search ctx o rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun x hx => ok x (by simp [hx]))
    unfold search at *
    by_cases hk : key r = k
    · simp [hk, List.findSome?_cons, tail]
    · have miss : probe ctx o r.exec = none := by
        apply Classical.byContradiction
        intro ne
        exact hk (ok r (by simp) ne)
      simp [hk, miss, tail]

private theorem dispatch_eq {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (ctx : Context) (o : OperationPtr) (rs : List Row) (key : Row → α) (k : α)
    (f : List Row → Decision)
    (ih : ∀ group, (∀ x ∈ group, x ∈ rs) → (f group).eval ctx o = search ctx o group)
    (ok : ∀ r ∈ rs, probe ctx o r.exec ≠ none → key r = k) :
    (((buckets key rs).map (fun _ group => f group))[k]?.getD (leaf [])).eval ctx o =
      search ctx o rs := by
  rw [Std.HashMap.getElem?_map, ← filter_eq ctx o rs key k ok, ← buckets_eq]
  have sub : ∀ x ∈ (buckets key rs)[k]?.getD [], x ∈ rs := by
    rw [buckets_eq]
    exact fun _ h => (List.mem_filter.mp h).1
  cases e : (buckets key rs)[k]? with
  | none => exact leaf_eq _ _ _
  | some group =>
    rw [e] at sub
    exact ih group sub

private theorem build_eq (ctx : Context) (o : OperationPtr) (n fuel : Nat) (used : List Path)
    (rs : List Row) (ok : ∀ r ∈ rs, Sound ctx o r) :
    (build n fuel used rs).eval ctx o = search ctx o rs := by
  induction fuel generalizing used rs with
  | zero => exact leaf_eq _ _ _
  | succ fuel ih =>
    cases rs with
    | nil => exact leaf_eq _ _ _
    | cons r rs =>
      rw [build]
      split
      · exact leaf_eq _ _ _
      split
      · rw [choose_eq, leaf_eq, ih _ _ (fun x hx => ok x (by simp [hx]))]
        exact (List.findSome?_append (xs := [r]) (ys := rs)).symm
      next p _ =>
        let uses := fun row => (column p row).isSome
        let block := (r :: rs).takeWhile uses
        let rest := (r :: rs).dropWhile uses
        have app : block ++ rest = r :: rs := List.takeWhile_append_dropWhile
        have sound : ∀ x ∈ block ++ rest, Sound ctx o x := app.symm ▸ ok
        simp only [List.mem_append, or_imp, forall_and] at sound
        rw [choose_eq, ih used rest sound.2]
        conv => rhs; rw [← app, search, List.findSome?_append]
        congr 1
        rw [eval_switch]
        apply dispatch_eq ctx o block (column p) _ (build n fuel (p :: used))
        · exact fun group sub => ih _ group (fun x hx => sound.1 x (sub x hx))
        intro x hx hit
        have has : (column p x).isSome := List.all_eq_true.mp List.all_takeWhile x hx
        obtain ⟨s, e⟩ := Option.isSome_iff_exists.mp has
        rw [e]
        apply Eq.symm
        apply sound.1 x hx hit
        obtain ⟨a,b,h,_⟩ := List.lookup_eq_some_iff.mp e
        simp [h]

private theorem index_eq (cfg : Config) (ctx : Context) (o : OperationPtr) (rs : List Row)
    (ok : ∀ r ∈ rs, Sound ctx o r) :
    (index cfg rs).select ctx o = search ctx o rs := by
  have h := dispatch_eq ctx o rs (fun r => r.exec.code) (o.get! ctx).opType
    (build cfg.minRows cfg.budget [])
    (fun group sub => build_eq _ _ _ _ _ _ (fun x hx => ok x (sub x hx))) (by
      intro r _ hit
      by_cases e : (o.get! ctx).opType = r.exec.code
      · exact e.symm
      · simp [probe, Executable.matchRoot, e] at hit)
  simp only [Index.select, index]
  rw [← h]
  split <;> rename_i e <;> rw [e] <;> rfl

/-- Reference semantics. A rejected rule falls through. Once the matcher
succeeds, even a failed creation ends the search. -/
public def ordered : List (Pattern OpCode) → LocalRewritePattern OpCode
  | [] => fun ctx _ => some (ctx, none)
  | p :: ps => fun ctx o =>
    match p.interpret ctx o with
    | some (_, none) => ordered ps ctx o
    | result => result

private theorem search_eq (ps : List PatternDef) (ctx : WfIRContext OpCode) (o : OperationPtr) :
    finish ctx (search ctx.raw o (ps.map prepare)) = ordered (ps.map PatternDef.lower) ctx o := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, ordered, ← p.interpretDirect_eq, search, List.findSome?_cons,
      Function.comp_apply, show (prepare p).exec = p.compileDirect from rfl]
    unfold probe Executable.interpret
    cases h : p.compileDirect.matchRoot ctx.raw o with
    | none => exact ih
    | some env =>
      simp only [Option.map_some, finish]
      cases p.compileDirect.rewrite ctx env <;> rfl

/-- For every configuration, the indexed and sequential Puddle interpreters
return exactly the same context, created operations and replacements. -/
public theorem interpret_eq (ps : List PatternDef) (cfg : Config) :
    (compileMany ps cfg).interpret = ordered (ps.map PatternDef.lower) := by
  funext ctx o
  unfold Index.interpret compileMany
  rw [index_eq cfg ctx.raw o _ (by
    intro r hr
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
    exact prepare_ok _ _ _)]
  exact search_eq ps ctx o

private theorem single (p : RewritePattern OpCode) (rw : PatternRewriter OpCode)
    (o : OperationPtr) (h : o.InBounds rw.ctx.raw) :
    RewritePattern.GreedyRewritePattern #[p] rw o h = (do
      let next ← p {rw with hasDoneAction := false} o h
      return if next.hasDoneAction then next else {next with hasDoneAction := rw.hasDoneAction}) := by
  simp [RewritePattern.GreedyRewritePattern, h]
  cases p {rw with hasDoneAction := false} o h with
  | none => rfl
  | some next => cases he : next.hasDoneAction <;> simp [he]

public theorem run_eq (ps : List PatternDef) (cfg : Config) :
    (compileMany ps cfg).run = RewritePattern.GreedyRewritePattern
      #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))] := by
  rw [← interpret_eq ps cfg]
  funext rw o h
  rw [single]
  simp only [Index.run, RewritePattern.fromLocalRewrite, Index.interpret]
  split
  · simp [*, finish]
  · simp [*]

/-- Transfer the equality through the worklist and all greedy rounds. -/
public theorem apply_eq (ps : List PatternDef) (cfg : Config) (ctx : WfIRContext OpCode)
    (root : OperationPtr) (rounds : Nat) :
    (compileMany ps cfg).applyInContext ctx root rounds =
      RewritePattern.applyInContext (RewritePattern.GreedyRewritePattern
        #[RewritePattern.fromLocalRewrite (ordered (ps.map PatternDef.lower))]) ctx root rounds := by
  rw [Index.applyInContext, run_eq]

end Veir.Puddle.Scoped.Program.Many
