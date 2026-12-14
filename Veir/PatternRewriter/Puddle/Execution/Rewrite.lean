module

public import Veir.PatternRewriter.Puddle.Execution.Retag
public import Veir.PatternRewriter.Puddle.Execution.DirectProof
import all Veir.PatternRewriter.Puddle.Execution.DirectProof
import all Veir.PatternRewriter.Puddle.Execution.Direct
import all Veir.PatternRewriter.Puddle.Execution.Retag
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToFlat
import all Veir.PatternRewriter.Puddle.Execution.Forward
import all Veir.PatternRewriter.Puddle.Execution.Emit
import all Veir.PatternRewriter.Puddle.Execution.Build
import all Veir.PatternRewriter.Puddle.Execution.Projections
import all Veir.PatternRewriter.Puddle.Definitions
import all Veir.PatternRewriter.Puddle.Execution
import all Veir.PatternRewriter.Basic
import all Veir.IR.Basic
import all Veir.IR.OpCode
import Veir.Rewriter.WfRewriter.GetSet

/-! # Single-pattern compilation to a full rewrite

Use `p.compile.run` for the greedy driver. Compilation chooses a scalar
forward, a sequence returning the last created operation's sole result, or
the general executor. The choice is made once for each pattern.

The general executor compiles checks and creation directly from scoped
syntax. Raw Puddle patterns use the declaration compiler instead.

`p.compile.runInPlace` also reuses a compatible root for single-operation
replacements. Both entry points use the same matcher. `PatternDef.compile_eq`
gives exact equality for `run`, and `PatternDef.inPlace_correct` specifies
the reference allocation and the resulting IR for `runInPlace`.
-/

namespace Veir.Puddle.Scoped
namespace Single
open Execution Optimized.Forward Optimized.Creation

private abbrev RW := PatternRewriter OpCode
private abbrev Ctx := WfIRContext OpCode

-- Earlier operations stay in insertion order. Keep the final producer
-- separate, so one creation needs neither a result array nor a list cell.
private abbrev Emitted := Ctx × List OperationPtr × OperationPtr
private abbrev Emit (σ : Type) := Ctx → σ → Option Emitted

-- Share the same operand, type and property projections between ordinary
-- emission and the in-place executor.
private def reader? (t : Projections.Table OpCode σ) (c : OpCode)
    (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (ph : Handle OpCode (.prop c)) : Option (σ → Producer) := do
  let vs ← values t xs
  let [ty] := ts.toList | none
  let some (.type read) := t ty.id | none
  let some (.property d props) := t ph.id | none
  if h : d = c then
    return fun x => ⟨⟨c, h ▸ props.eval x⟩, read.eval x, vs x⟩
  else none

private def op? (t : Projections.Table OpCode σ) (c : OpCode)
    (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (ph : Handle OpCode (.prop c)) : Option (Ctx → σ → Option (Ctx × OperationPtr)) :=
  (reader? t c xs ts ph).map fun read ctx x => (read x).write ctx

/-- Resolve readers and fresh outputs at compile time. A failed compilation
selects the general executor. A failed native call at run time remains fatal. -/
private def emit? {σ : Type} (t : Projections.Table OpCode σ) (r : Replacement OpCode) :
    List (CreateDecl OpCode) → Option (Emit σ)
  | [] => none
  | d :: ds => do
    match d with
    | .type v h =>
      guard (t h.id).isNone
      emit? (fun i => if i == h.id then some (.type (.base fun _ => v)) else t i) r ds
    | .property c v h =>
      guard (t h.id).isNone
      emit? (fun i => if i == h.id then some (.property c (.base fun _ => v)) else t i) r ds
    | .operation c xs ts ph oh rs =>
      guard (freshOutputs t oh rs && rs.size == 1)
      let write ← op? t c xs ts ph
      if ds.isEmpty then
        guard (rs == r.values)
        return fun ctx x => do
          let (ctx, op) ← write ctx x
          return (ctx, [], op)
      else
        let next ← emit? (resultPlan t oh rs).table r ds
        return fun ctx x => do
          let (ctx, op) ← write ctx x
          let (ctx, ops, last) ← next ctx (op, x)
          return (ctx, op :: ops, last)
    | @CreateDecl.applyNative _ _ _ _ s u ins f outs =>
      let inputs := Projections.resolve t s.shape ins
      let plan := (Projections.start (Projections.liftTable t)).putMeta u.shape outs Prod.fst
      let next ← emit? plan.table r ds
      let check := plan.check
      return fun ctx x => do
        let y ← f (← inputs.run x)
        guard (check.run (y, x))
        next ctx (y, x)

-- A continuation after the first write may need the captures again. In
-- that case, project them up front to release the old IR before mutation.
private def needsSnapshot : List (CreateDecl OpCode) → Bool
  | [] => false
  | .operation .. :: ds => !ds.isEmpty
  | _ :: ds => needsSnapshot ds

private def prepare? (t : Projections.Table OpCode σ) (r : Replacement OpCode)
    (ds : List (CreateDecl OpCode)) : Option (Emit σ) := do
  if needsSnapshot ds then
    let p := pack t r ds
    let take := p.take
    let emit ← emit? p.table r ds
    return fun ctx x => emit ctx (take x)
  else emit? t r ds

@[noinline] private def insert (emit : Emit σ) (x : σ) (before : Nat) (rw : RW)
    (o : OperationPtr) : Option RW := do
  let (ctx, ops, op) ← emit rw.ctx x
  guard (1 = o.getNumResults! ctx.raw)
  let v := (op.getResult 0 : ValuePtr)
  guard (!aliases o before v)
  let mut next : RW := {rw with ctx, hasDoneAction := true}
  for p in ops do
    next := next.insertOp! p (.before o)
  next := next.insertOp! op (.before o)
  return (next.replaceValue! (o.getResult 0) v).eraseOp! o

@[inline] private def replace (before : Nat) (v : ValuePtr) (rw : RW) (o : OperationPtr) :
    Option RW := do
  guard (1 = before)
  guard (!aliases o before v)
  return (({rw with hasDoneAction := true} : RW).replaceValue! (o.getResult 0) v).eraseOp! o

-- Ignore the output freshness checks here. A preview is attached only to
-- an emitter which already passed those checks. Stop at the first write.
private def preview? {σ : Type} (t : Projections.Table OpCode σ) :
    List (CreateDecl OpCode) → Option (σ → Option Producer)
  | [] => none
  | .type v h :: ds =>
    preview? (fun i => if i == h.id then some (.type (.base fun _ => v)) else t i) ds
  | .property c v h :: ds =>
    preview? (fun i => if i == h.id then some (.property c (.base fun _ => v)) else t i) ds
  | .operation c xs ts ph _ _ :: ds =>
    if ds.isEmpty then (reader? t c xs ts ph).map fun read x => some (read x)
    else none
  | @CreateDecl.applyNative _ _ _ _ s u ins f outs :: ds => do
    let inputs := Projections.resolve t s.shape ins
    let plan := (Projections.start (Projections.liftTable t)).putMeta u.shape outs Prod.fst
    let next ← preview? plan.table ds
    let check := plan.check
    return fun x => do
      let y ← f (← inputs.run x)
      guard (check.run (y, x))
      next (y, x)

-- Keep the same match and captures for both paths. An ineligible proposal
-- commits the original emitter without matching a second time.
@[noinline] private def commit (emit : Emit σ) (preview : Option (σ → Option Producer))
    (x : σ) (before : Nat) (rw : RW) (o : OperationPtr) (h : o.InBounds rw.ctx.raw) :
    Option RW :=
  match preview.bind (· x) with
  | some p =>
    if InPlace.Fits p rw.ctx.raw o then some (InPlace.updateRoot rw o h p)
    else insert emit x before rw o
  | none => insert emit x before rw o

private inductive Action where
  | reuse (src : Source) (follow : Option Follow) (tests : Array Step)
  | create {σ : Type} (count : Nat) (steps : List Step)
      (post : Captures → Option σ) (emit : Emit σ) (preview : Option (σ → Option Producer))

-- Capture one plan in the entry point. Capturing each field separately
-- adds reference-count traffic even on an unrelated opcode.
private structure Plan where
  code : OpCode
  results : Nat
  inputs : Nat
  test : PropertyMatcher code
  action : Action

@[noinline] private def Plan.run (p : @& Plan) : RewritePattern OpCode := fun rw o hop => do
  let root := o.get! rw.ctx.raw
  if h : root.opType = p.code then
    if root.results.size == p.results && root.operands.size == p.inputs &&
        p.test (h ▸ root.properties) then
      match p.action with
      | .reuse src follow tests =>
        if let some v := Optimized.Forward.forward rw.ctx.raw o root src follow tests then
          return ← replace root.results.size v rw o
      | .create count steps post emit preview =>
        if let some ops := runSteps steps rw.ctx.raw (start o root count) then
          if let some env := post (rw.ctx.raw, ops) then
            return ← commit emit preview env root.results.size rw o hop
  return {rw with hasDoneAction := false}

private def planFor (r : Recipe) (action : Action) : CompiledPattern OpCode :=
  {run := Plan.run ⟨r.code, r.types.size, r.inputs.size, r.test, action⟩}

/-- Prepare the general executor only if neither specialization applies.
Return an executable so Lean cannot delay preparation until each candidate. -/
abbrev General (r : Recipe) :=
  { prepare : Unit → Executable // (prepare ()).run = r.compile.run }

def fromRecipe (r : Recipe) : General r := ⟨fun _ => r.compile, rfl⟩

def fromRule (r : Pattern Γ Δ) : General (recipe r) :=
  ⟨fun _ => Direct.compile r, by
    rw [Executable.run_eq, Direct.interpret_eq, Executable.run_eq, interpret_eq_lower]⟩

@[noinline] def compile (r : Recipe) (general : General r) : CompiledPattern OpCode :=
  let prefixPlan := r.prefix
  let steps := optimize prefixPlan.steps.toList 1
  match directData? r prefixPlan steps with
  | some (src, f, ts) => planFor r (.reuse src f ts)
  | none =>
    let post := r.post
    match prepare? post.table r.replacement r.creation.decls with
    | some emit =>
      -- Project .run after building the plan. Returning a function here lets Lean
      -- delay plan construction until each candidate operation.
      let plan := fun read => planFor r (.create prefixPlan.count steps post.run emit read)
      let run := (plan none).run
      {run, runInPlace := match preview? post.table r.creation.decls with
        | none => run
        | some read => (plan (some read)).run}
    | none => {run := (general.val ()).run}

private def expand (z : Emitted) : Projections.ReplacementResult OpCode :=
  (z.1, z.2.1.toArray.push z.2.2, #[z.2.2.getResult 0])

private theorem op_eq {t : Projections.Table OpCode σ} {c : OpCode}
    {xs : Array (Handle OpCode .value)} {ts : Array (Handle OpCode .type)}
    {ph : Handle OpCode (.prop c)} (oh : Handle OpCode .op)
    {rs : Array (Handle OpCode .value)} (sz : rs.size = 1)
    (ok : op? t c xs ts ph = some write) (ctx : Ctx) (x : σ) :
    (Projections.emitOp t c xs ts ph oh rs).load ctx x =
      (write ctx x).map (fun z => (z.1, #[z.2], z.2)) := by
  simp only [Projections.emitOp, ← values_eq, ← types_eq, Projections.prop, sz]
  unfold op? reader? at ok
  cases h : values t xs <;> simp [h] at ok ⊢
  rename_i vs
  obtain ⟨ty, rfl⟩ : ∃ ty, ts = #[ty] := by
    cases ts with
    | mk l =>
      match l with
      | [] | _ :: _ :: _ => simp at ok
      | [ty] => exact ⟨ty, rfl⟩
  cases ht : t ty.id <;> simp [ht] at ok
  rename_i entry
  cases entry <;> simp [ht, types, vector] at ok ⊢
  rename_i read
  cases h : t ph.id with
  | none => simp [h] at ok
  | some e =>
    cases e <;> simp [h] at ok ⊢
    rename_i d props
    by_cases e : d = c
    · subst d
      simp at ok
      subst write
      simp [Producer.write, Projections.Read.run, guard, Option.map_eq_bind, createOne_eq]
      split <;> try rfl
      rename_i hv
      cases he : WfRewriter.createOp ctx c #[read.eval x] (vs x) #[] #[] (props.eval x) none hv with
      | none => rfl
      | some z =>
        have hn := OperationPtr.getNumResults!_WfRewriter_createOp (operation := z.2) he
        simp [hn]
    · obtain ⟨_, ⟨he, _⟩, _⟩ := ok
      contradiction

private theorem emit_eq {σ : Type} (t : Projections.Table OpCode σ) (r : Replacement OpCode)
    (ds : List (CreateDecl OpCode)) {emit : Emit σ} (ok : emit? t r ds = some emit)
    (ctx : Ctx) (x : σ) :
    (Projections.build t r ds).run ctx x = (emit ctx x).map expand := by
  induction ds generalizing σ ctx with
  | nil => contradiction
  | cons d ds ih =>
    cases d
    case type v h =>
      simp [emit?, guard, failure] at ok
      split at ok
      next he =>
        rw [← build_eq, build]
        simp only [he, Option.isNone_none, ↓reduceIte, build_eq, beq_iff_eq]
        exact ih _ ok ctx x
      contradiction
    case property c v h =>
      simp [emit?, guard, failure] at ok
      split at ok
      next he =>
        rw [← build_eq, build]
        simp only [he, Option.isNone_none, ↓reduceIte, build_eq, beq_iff_eq]
        exact ih _ ok ctx x
      contradiction
    case operation c xs ts ph oh rs =>
      simp only [emit?, guard, Bool.and_eq_true_iff, beq_iff_eq, List.isEmpty_iff] at ok
      split at ok
      next h =>
        obtain ⟨hf, sz⟩ := h
        simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at ok
        obtain ⟨write, hw, ok⟩ := ok
        have hc := (results_eq oh rs hf default x).1
        have hp : (Projections.emitOp t c xs ts ph oh rs).plan = resultPlan t oh rs := rfl
        simp only [Projections.build, Projections.write, Projections.Build.cons, op_eq oh sz hw, hp, hc,
          Projections.Check.run, guard, ↓reduceIte]
        simp only [Projections.emitOp]
        split at ok
        next he =>
          subst ds
          simp [failure] at ok
          split at ok
          next he =>
            simp only [Option.bind_some, Option.some.injEq] at ok
            subst emit
            simp only [Projections.build, ← he]
            cases ha : write ctx x with
            | none => rfl
            | some z =>
              have hr := (results_eq oh rs hf z.2 x).2
              rw [sz] at hr
              simp [hr, expand]
              exact ⟨0, by apply Array.toList_inj.mp; simp [List.range_succ], rfl⟩
          contradiction
        next =>
          simp only [Option.bind_eq_some_iff, Option.some.injEq] at ok
          obtain ⟨next, hn, rfl⟩ := ok
          dsimp only
          cases write ctx x with
          | none => rfl
          | some z =>
            simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ih _ hn]
            cases next z.1 (z.2, x) <;> simp [expand]
      contradiction
    case applyNative =>
      simp only [emit?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨next, hn, rfl⟩ := ok
      simp only [Projections.build, Projections.write, Projections.Build.cons, Option.bind_eq_bind, Option.bind_assoc,
        Option.pure_def, Option.bind_some, ih _ hn, Option.map_eq_bind]
      simp [guard, Function.comp_def, expand]
      rfl

private theorem prepare_eq (t : Projections.Table OpCode σ) (r : Replacement OpCode)
    (ds : List (CreateDecl OpCode)) {emit : Emit σ} (ok : prepare? t r ds = some emit)
    (ctx : Ctx) (x : σ) :
    (Execution.prepareBuild t r ds).run ctx x = (emit ctx x).map expand := by
  have ref : (Execution.prepareBuild t r ds).run ctx x = (Projections.build t r ds).run ctx x := by
    cases ds with
    | nil => rfl
    | cons d ds =>
      exact Agree.build (snapshot_eq (needed r (d :: ds)) t x) ctx r (d :: ds) (fun _ h => h)
  rw [ref]
  unfold prepare? at ok
  split at ok
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨emit, he, rfl⟩ := ok
    dsimp only
    rw [← emit_eq _ _ _ he]
    symm
    refine Agree.build (ks := needed r ds) ?_ ctx r ds (fun _ h => h)
    intro i hi
    exact (pack_aux t (needed r ds).eraseDups i x empty (fun _ => rfl)).trans
      (ite_eq_left (by simp [hi]))
  · exact emit_eq t r ds ok ctx x

private theorem noSnapshot {σ : Type} (t : Projections.Table OpCode σ)
    (ds : List (CreateDecl OpCode)) {read : σ → Option Producer} (ok : preview? t ds = some read) :
    needsSnapshot ds = false := by
  induction ds generalizing σ with
  | nil => rfl
  | cons d ds ih =>
    cases d <;> simp only [preview?, needsSnapshot] at ok ⊢
    · exact ih _ ok
    · exact ih _ ok
    · split at ok <;> simp_all
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨_, h, _⟩ := ok
      exact ih _ h

private theorem preview_eq {σ : Type} (t : Projections.Table OpCode σ)
    (r : Replacement OpCode) (ds : List (CreateDecl OpCode)) {read : σ → Option Producer}
    {emit : Emit σ} (hr : preview? t ds = some read) (he : emit? t r ds = some emit)
    (x : σ) (p : Producer) (hp : read x = some p) (ctx : WfIRContext OpCode) :
    (emit ctx x).map expand = p.materialize ctx := by
  induction ds generalizing σ with
  | nil => contradiction
  | cons d ds ih =>
    cases d
    case type =>
      simp only [preview?, beq_iff_eq] at hr
      simp [emit?, guard, failure] at he
      split at he <;> first | exact ih _ hr he x hp | contradiction
    case property =>
      simp only [preview?, beq_iff_eq] at hr
      simp [emit?, guard, failure] at he
      split at he <;> first | exact ih _ hr he x hp | contradiction
    case operation =>
      cases ds with
      | cons => simp [preview?] at hr
      | nil =>
        simp [preview?] at hr
        obtain ⟨f, hf, rfl⟩ := hr
        simp [emit?, op?, hf, guard, failure] at he
        split at he <;> try contradiction
        split at he <;> try contradiction
        cases he
        cases hp
        simp only [Producer.materialize, Option.bind_eq_bind]
        cases (f x).write ctx <;> rfl
    case applyNative =>
      simp only [preview?, emit?, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hr he
      obtain ⟨next, hn, rfl⟩ := hr
      obtain ⟨next', hn', rfl⟩ := he
      simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨a, ha, b, hb, u, hu, hp⟩ := hp
      simp only [ha, Option.bind_some, hb, hu]
      exact ih _ hn hn' _ hp

private theorem preview_prepared {σ : Type} (t : Projections.Table OpCode σ)
    (r : Replacement OpCode) (ds : List (CreateDecl OpCode)) {read : σ → Option Producer}
    {emit : Emit σ} (hr : preview? t ds = some read) (he : prepare? t r ds = some emit)
    (x : σ) (p : Producer) (hp : read x = some p) (ctx : WfIRContext OpCode) :
    (emit ctx x).map expand = p.materialize ctx := by
  unfold prepare? at he
  simp only [show needsSnapshot ds = false from noSnapshot _ _ hr,
    Bool.false_eq_true, ↓reduceIte] at he
  exact preview_eq _ _ _ hr he x p hp ctx

private theorem reuse_eq (r : Recipe) (src : Source) (f : Option Follow) (ts : Array Step) :
    (planFor r (.reuse src f ts)).run =
      RewritePattern.fromLocalRewrite (direct r src f ts).interpret := by
  rw [← Executable.run_eq]
  funext rw o h
  simp only [planFor, Plan.run, Executable.run, Executable.matchRoot, direct]
  split
  next hc =>
    split
    next ht =>
      simp only [hc, ↓reduceDIte, guard, ht, ↓reduceIte, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some]
      cases Optimized.Forward.forward rw.ctx.raw o (o.get! rw.ctx.raw) src f ts with
      | none => rfl
      | some v => simp [replace, Executable.applyHit, guard, OperationPtr.getNumResults!]
    next ht => simp only [hc, ↓reduceDIte, guard, ht]; rfl
  next hc => simp only [hc, ↓reduceDIte]; rfl

private theorem insert_eq (e : Executable) (emit : Emit e.Captured)
    (x : e.Captured) (rw : RW) (o : OperationPtr)
    (he : e.rewrite rw.ctx x = (emit rw.ctx x).map expand) :
    insert emit x (o.getNumResults! rw.ctx.raw) rw o =
      e.applyHit (o.getNumResults! rw.ctx.raw) x rw o := by
  simp only [insert, Executable.applyHit, he]
  cases emit rw.ctx x with
  | none => rfl
  | some z =>
    obtain ⟨ctx, ops, last⟩ := z
    simp [expand, ← Array.forIn_toList, -Option.pure_def]

private theorem create_run (r : Recipe) (emit : Emit r.post.Output) (preview)
    (rw : RW) (o : OperationPtr) (h : o.InBounds rw.ctx.raw) :
    (planFor r (.create r.prefix.count (optimize r.prefix.steps.toList 1) r.post.run emit preview)).run rw o h =
      match r.compile.matchRoot rw.ctx.raw o with
      | none => some {rw with hasDoneAction := false}
      | some x => commit emit preview x (o.getNumResults! rw.ctx.raw) rw o h := by
  simp only [planFor, Plan.run, Executable.matchRoot, Recipe.compile,
    Recipe.compileWithSteps, compileSteps_eq]
  split
  next hc =>
    split
    next ht =>
      simp only [guard, ht, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some]
      cases runSteps (optimize r.prefix.steps.toList 1) rw.ctx.raw
        (start o (o.get! rw.ctx.raw) r.prefix.count) with
      | none => rfl
      | some ops =>
        simp only [Option.bind_some]
        cases r.post.run (rw.ctx.raw, ops) with
        | none => rfl
        | some x => rfl
    next ht => simp only [guard, ht]; rfl
  next => rfl

private theorem create_eq (r : Recipe) {emit : Emit r.post.Output}
    (ok : prepare? r.post.table r.replacement r.creation.decls = some emit) :
    (planFor r (.create r.prefix.count (optimize r.prefix.steps.toList 1) r.post.run emit none)).run =
      r.compile.run := by
  funext rw o h
  rw [create_run]
  unfold Executable.run
  cases r.compile.matchRoot rw.ctx.raw o with
  | none => rfl
  | some x => exact insert_eq r.compile emit x rw o (prepare_eq _ _ _ ok rw.ctx x)

theorem compile_eq (r : Recipe) (general : General r) :
    (compile r general).run = RewritePattern.fromLocalRewrite r.compile.interpret := by
  dsimp only [compile]
  split
  next src f ts h => rw [reuse_eq, direct_eq r src f ts h]; rfl
  next =>
    rw [← Executable.run_eq]
    split
    next emit h => exact create_eq r h
    exact general.property

/-- A single pattern clears the action flag on a miss. -/
public abbrev Step := InPlace.Step false

theorem inPlace_correct (r : Recipe) (general : General r) (rw : RW)
    (o : OperationPtr) (h : o.InBounds rw.ctx.raw) :
    Single.Step r.compile.interpret rw o h ((compile r general).runInPlace rw o h) := by
  have fallback : Single.Step r.compile.interpret rw o h ((compile r general).run rw o h) := by
    rw [compile_eq]
    exact .ordinary
  simp only [compile] at fallback ⊢
  split
  next _ _ _ hd => simp only [hd] at fallback; exact fallback
  next hd =>
    simp only [hd] at fallback
    split
    next emit he =>
      simp only [he] at fallback
      split
      · exact fallback
      next read hr =>
        simp only [create_run] at fallback ⊢
        cases hm : r.compile.matchRoot rw.ctx.raw o with
        | none => rw [hm] at fallback; exact fallback
        | some x =>
          rw [hm] at fallback
          simp only [commit, Option.bind_some]
          cases hp : read x with
          | none => exact fallback
          | some p =>
            simp only
            split
            next fits =>
              apply InPlace.update_correct rw o h p fits
              have eq : r.compile.rewrite rw.ctx x = p.materialize rw.ctx :=
                (prepare_eq _ _ _ he rw.ctx x).trans (preview_prepared _ _ _ hr he x p hp rw.ctx)
              simp only [Executable.interpret, hm, eq]
            exact fallback
    next he => simp only [he] at fallback; exact fallback

end Single

/-- Compile a reusable full rewrite, specializing common single-result rules. -/
public def Pattern.compile (r : Pattern Γ Δ) : CompiledPattern OpCode :=
  Single.compile (Execution.recipe r) (Single.fromRule r)

/-- Keep the compiled value outside the loop over candidate operations. -/
public def PatternDef.compile (p : PatternDef) : CompiledPattern OpCode :=
  p.rule.compile

public theorem Pattern.compile_eq (r : Pattern Γ Δ) :
    r.compile.run = RewritePattern.fromLocalRewrite r.lower.interpret := by
  rw [Pattern.compile, Single.compile_eq, Execution.interpret_eq_lower]

public theorem PatternDef.compile_eq (p : PatternDef) :
    p.compile.run = RewritePattern.fromLocalRewrite p.lower.interpret :=
  p.rule.compile_eq

public theorem Pattern.inPlace_correct (r : Pattern Γ Δ) (rw : PatternRewriter OpCode)
    (o : OperationPtr) (h : o.InBounds rw.ctx.raw) :
    Single.Step r.lower.interpret rw o h (r.compile.runInPlace rw o h) := by
  rw [← Execution.interpret_eq_lower]
  exact Single.inPlace_correct _ (Single.fromRule r) rw o h

public theorem PatternDef.inPlace_correct (p : PatternDef) (rw : PatternRewriter OpCode)
    (o : OperationPtr) (h : o.InBounds rw.ctx.raw) :
    Single.Step p.lower.interpret rw o h (p.compile.runInPlace rw o h) :=
  p.rule.inPlace_correct rw o h

end Veir.Puddle.Scoped

namespace Veir.Puddle.Pattern
open Scoped Scoped.Execution

/-- The original builder emits the root and graph followed by all checks.
Raw declaration lists can interleave the two phases. Preserve their order
by falling back to the interpreter in that case. -/
private def recipe? (p : Puddle.Pattern OpCode) :
    Option {r : Recipe // r.graph.all structural = true ∧ r.pattern.interpret = p.interpret} :=
  match hd : p.matcher.decls with
  | .operation c xs ts test ph oh rs len :: rest =>
    let checks := rest.dropWhile structural
    if h : oh = p.matcher.rootHandle ∧ checks.all deferred = true then
      some ⟨⟨c, xs, ts, test, ph, oh, rs, len, rest.takeWhile structural, checks, h.2,
        p.matcher.numHandles, ⟨p.creation.decls, p.creation.numHandles, ()⟩, p.replacement⟩,
        List.all_takeWhile, by
          have he := h.1
          subst oh
          funext ctx op
          simp only [Recipe.pattern, Puddle.Pattern.interpret, MatchProg.run, CreateProg.run,
            checks, List.takeWhile_append_dropWhile, hd]⟩
    else none
  | _ => none

/-- Compile root-first patterns with deferred checks and interpret other raw lists. -/
public def compile (p : Puddle.Pattern OpCode) : CompiledPattern OpCode :=
  match recipe? p with
  | some r => Single.compile r.val (Single.fromRecipe r.val)
  | none => {run := RewritePattern.fromLocalRewrite p.interpret}

public theorem compile_eq (p : Puddle.Pattern OpCode) :
    p.compile.run = RewritePattern.fromLocalRewrite p.interpret := by
  unfold compile
  split
  next r _ => rw [Single.compile_eq, Recipe.interpret_eq _ r.property.1, r.property.2]
  rfl

public theorem inPlace_correct (p : Puddle.Pattern OpCode) (rw : PatternRewriter OpCode)
    (o : OperationPtr) (h : o.InBounds rw.ctx.raw) :
    Single.Step p.interpret rw o h (p.compile.runInPlace rw o h) := by
  unfold compile
  split
  next r _ =>
    have eq := Single.inPlace_correct r.val (Single.fromRecipe r.val) rw o h
    rw [Recipe.interpret_eq _ r.property.1, r.property.2] at eq
    exact eq
  exact .ordinary

end Veir.Puddle.Pattern
