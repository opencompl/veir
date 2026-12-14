module

import all Veir.PatternRewriter.Puddle.Execution.Build
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Puddle.Execution.Projections
import all Veir.PatternRewriter.Puddle.Definitions
import all Veir.IR.Basic
import all Veir.IR.OpCode

namespace Veir.Puddle.Scoped.Optimized.Forward

/-! Scalar matching for small forwarding patterns. The direct matcher
stores its two slots in local variables. `direct_match` preserves root
selection and `direct_eq` preserves the complete local rewrite. -/

open Execution

private abbrev Op := Veir.Operation OpCode

@[inline] private def readSource (o : OperationPtr) (root : Op) (p : OperationPtr) (prod : Op) :
    Source → ValuePtr
  | .operand j i => (if j == 0 then root else prod).operands[i]!.value
  | .result j i => (if j == 0 then o else p).getResult i

@[inline] private def readType (ctx : Context) (o : OperationPtr) (root : Op)
    (p : OperationPtr) (prod : Op) : TypeSource → TypeAttr
  | .result j i => (if j == 0 then root else prod).results[i]!.type
  | .ofValue v => (readSource o root p prod v).getType! ctx

@[inline] private def accepts (ctx : Context) (o : OperationPtr) (root : Op)
    (p : OperationPtr) (prod : Op) : Step → Bool
  | .typeTest src f => f (readType ctx o root p prod src)
  | .sameType a b => decide (readType ctx o root p prod a = readType ctx o root p prod b)
  | .sameValue a b => decide (readSource o root p prod a = readSource o root p prod b)
  | _ => false

private structure Follow where
  operand : Nat
  index : Nat
  code : OpCode
  results : Nat
  inputs : Nat
  test : PropertyMatcher code

private def typeSlot : TypeSource → Nat
  | .result j _ => j
  | .ofValue s => s.slot

/-- Shape checks are static. In particular, predicates moved after the
producer lookup must depend only on the root. -/
private def allowed (n : Nat) : Step → Bool
  | .typeTest src _ => typeSlot src < n
  | .sameType a b => typeSlot a < n && typeSlot b < n
  | .sameValue a b => a.slot < n && b.slot < n
  | _ => false

private def follow? : Step → Option Follow
  | .follow (.operand 0 i) k c n m test => some ⟨i,k,c,n,m,test⟩
  | _ => none

private def collect : List Step → Option (Option Follow × List Step)
  | [] => some (none, [])
  | s :: ss => do
    if allowed 1 s then
      let (f, ts) ← collect ss
      return (f, s :: ts)
    else
      let f ← follow? s
      guard (ss.all (allowed 2))
      return (some f, ss)

private def bound (f : Option Follow) := if f.isSome then 2 else 1

/-- A forwarding-only match closes over no check outputs, creates nothing
and returns exactly one existing SSA value. -/
private def directData? (r : Recipe) (plan : Execution.Plan) (steps : List Step) :
    Option (Source × Option Follow × Array Step) := do
  guard (r.checks.isEmpty && r.creation.decls.isEmpty && r.replacement.values.size == 1)
  let some (.value result) := plan.origins[r.replacement.values[0]!.id]? | none
  let (f, ts) ← collect steps
  guard (result.slot < bound f)
  return (result, f, ts.toArray)

@[inline] private def choose (ctx : Context) (o : OperationPtr) (root : Op)
    (follow : Option Follow) : Option (OperationPtr × Op) := do
  match follow with
  | none => return (o, root)
  | some f =>
    let .opResult res := root.operands[f.operand]!.value | none
    guard (res.index == f.index)
    let prod := res.op.get! ctx
    if hc : prod.opType = f.code then
      guard (prod.results.size == f.results && prod.operands.size == f.inputs &&
        f.test (hc ▸ prod.properties))
      return (res.op, prod)
    else none

@[inline] private def forward (ctx : Context) (o : OperationPtr) (root : Op)
    (result : Source) (f : Option Follow) (tests : Array Step) : Option ValuePtr := do
  let (p, prod) ← choose ctx o root f
  guard (tests.all (accepts ctx o root p prod))
  return readSource o root p prod result

private def direct (r : Recipe) (result : Source) (follow : Option Follow) (tests : Array Step) :
    Executable :=
  let n := r.types.size
  let m := r.inputs.size
  let test := r.test
  ⟨r.code, ValuePtr, (fun ctx o root h => do
    guard (root.results.size == n && root.operands.size == m && test (h ▸ root.properties))
    forward ctx o root result follow tests), fun ctx v => some (ctx, #[], #[v])⟩

private def Tracks (ops : Matches) (o : OperationPtr) (root : Op) (p : OperationPtr)
    (prod : Op) (n : Nat) :=
  ∀ j, j < n → ops[j]! = if j = 0 then (o, root) else (p, prod)

private theorem trackRoot (o p : OperationPtr) (root prod : Op) :
    Tracks #[(o, root)] o root p prod 1 := by
  intro j hj
  obtain rfl : j = 0 := by omega
  rfl

private theorem trackBoth (o p : OperationPtr) (root prod : Op) :
    Tracks #[(o, root), (p, prod)] o root p prod 2 := by
  intro j hj
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> rfl

private theorem Tracks.src (h : Tracks ops o root p prod n)
    (s : Source) (lt : s.slot < n) : s.read ops = readSource o root p prod s := by
  cases s <;> simp only [Source.slot] at lt <;>
    simp only [Source.read, readSource, h _ lt, beq_iff_eq] <;> split <;> rfl

private theorem Tracks.ty (h : Tracks ops o root p prod n)
    (t : TypeSource) (lt : typeSlot t < n) :
    t.read ctx ops = readType ctx o root p prod t := by
  cases t with
  | ofValue s => simp only [TypeSource.read, readType, h.src s lt]
  | result j i =>
    simp only [typeSlot] at lt
    simp only [TypeSource.read, readType, h _ lt, beq_iff_eq]
    split <;> rfl

private theorem Tracks.step (h : Tracks ops o root p prod n)
    (s : Step) (ok : allowed n s = true) :
    s.run ctx ops = if accepts ctx o root p prod s then some ops else none := by
  cases s <;> simp [allowed] at ok
  case sameType a b =>
    simp [Step.run, accepts, h.ty a ok.1, h.ty b ok.2]
  case sameValue a b =>
    simp [Step.run, accepts, h.src a ok.1, h.src b ok.2]
  case typeTest a t =>
    simp [Step.run, accepts, h.ty a ok]
    rfl

private theorem Tracks.tests (h : Tracks ops o root p prod n)
    (ss : List Step) (ok : ss.all (allowed n) = true) :
    ss.foldlM (Step.run ctx) ops =
      if ss.all (accepts ctx o root p prod) then some ops else none := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.all_cons, Bool.and_eq_true_iff] at ok
    rw [List.foldlM_cons, h.step s ok.1, List.all_cons]
    cases accepts ctx o root p prod s <;> simp [ih ok.2]

private theorem choose_eq (ctx : Context) (o : OperationPtr) (root : Op)
    (s : Step) (f : Follow) (h : follow? s = some f) :
    s.run ctx #[(o, root)] =
      (choose ctx o root (some f)).map (fun v => #[(o, root), v]) := by
  unfold follow? at h
  split at h
  · cases h
    rename_i i k c n m test
    simp only [choose, Step.run, Source.read]
    change (match root.operands[i]!.value with
      | .opResult r => do
        guard (r.index == k)
        capture ctx #[(o, root)] r.op c n m test
      | _ => none) = _
    cases root.operands[i]!.value with
    | blockArgument => rfl
    | opResult r =>
      by_cases eq : r.index = k
      · simp only [eq, beq_self_eq_true, guard, ↓reduceIte, pure, Option.bind_eq_bind,
          Option.bind_some, capture]
        split <;> simp [failure] <;> split <;> simp
      · simp [eq, guard, failure]
  · contradiction

private theorem collect_eq (ctx : Context) (o : OperationPtr) (root : Op)
    (ss : List Step) (result : Source) (f : Option Follow) (tests : List Step)
    (ok : collect ss = some (f, tests)) (lt : result.slot < bound f) :
    forward ctx o root result f tests.toArray =
      (ss.foldlM (Step.run ctx) #[(o, root)]).map result.read := by
  induction ss generalizing f tests with
  | nil =>
    simp only [collect, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [forward, choose, guard, (trackRoot o o root root).src result lt]
  | cons s ss ih =>
    rw [collect] at ok
    split at ok
    next ha =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨⟨f', ts⟩, hts, he⟩ := ok
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      have tail := ih f' ts hts lt
      rw [List.foldlM_cons]
      unfold forward at tail ⊢
      cases hc : choose ctx o root f' with
      | none =>
        rw [hc] at tail
        rw [(trackRoot o o root root).step (ctx := ctx) s ha]
        split
        · exact tail
        · rfl
      | some w =>
        obtain ⟨p, prod⟩ := w
        rw [hc] at tail
        rw [(trackRoot o p root prod).step (ctx := ctx) s ha]
        simp only [List.all_toArray, List.all_cons, Option.bind_eq_bind, Option.bind_some] at tail ⊢
        cases accepts ctx o root p prod s with
        | false => simp [guard, failure]
        | true => simpa using tail
    next =>
      cases e : follow? s with
      | none => simp [e] at ok
      | some v =>
        by_cases good : ss.all (allowed 2) = true
        · simp only [e, good, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
            Option.bind_some, Option.some.injEq, Prod.mk.injEq] at ok
          obtain ⟨rfl, rfl⟩ := ok
          rw [List.foldlM_cons, choose_eq _ _ _ _ v e]
          unfold forward
          cases choose ctx o root (some v) with
          | none => rfl
          | some w =>
            obtain ⟨p, prod⟩ := w
            have h := trackBoth o p root prod
            simp only [List.all_toArray, Option.bind_eq_bind, Option.bind_some, Option.map_some,
              h.tests ss good]
            cases ss.all (accepts ctx o root p prod) <;> simp [guard, failure, h.src result lt]
        · simp [e, good, guard, failure] at ok

private abbrev Steps (r : Recipe) := optimize r.prefix.steps.toList 1

private structure Ready (r : Recipe) (result : Source) (f : Option Follow)
    (tests : Array Step) : Prop where
  checks : r.checks = []
  decls : r.creation.decls = []
  value : ∃ v, r.replacement.values = #[v] ∧ r.prefix.origins[v.id]? = some (.value result)
  run : ∀ ctx o root, forward ctx o root result f tests =
    (visit (Steps r).toArray ctx (start o root r.prefix.count)).map result.read

private theorem ready (r : Recipe) (result : Source) (f : Option Follow) (tests : Array Step)
    (h : directData? r r.prefix (Steps r) = some (result, f, tests)) :
    Ready r result f tests := by
  unfold directData? at h
  by_cases ok : r.checks.isEmpty && r.creation.decls.isEmpty && r.replacement.values.size == 1
  · simp only [ok, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
    simp only [Bool.and_eq_true_iff, List.isEmpty_iff, beq_iff_eq] at ok
    obtain ⟨⟨hc,hd⟩,hv⟩ := ok
    obtain ⟨v,hv⟩ := Array.size_eq_one_iff.mp hv
    simp only [hv] at h
    split at h
    next src hs =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨f', ts⟩, hts, hh⟩ := h
      by_cases lt : src.slot < bound f'
      · simp only [lt, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hh
        obtain ⟨_, _, rfl, rfl, rfl⟩ := hh
        refine ⟨hc, hd, ⟨v, hv, hs⟩, ?_⟩
        intro ctx o root
        rw [visit_eq, List.foldlM_toArray]
        simpa [start] using collect_eq ctx o root (Steps r) src f' ts hts lt
      · simp [lt, failure] at hh
    · contradiction
  · simp [ok, guard, failure] at h

theorem direct_match (r : Recipe) (result : Source) (follow : Option Follow)
    (tests : Array Step) (h : directData? r r.prefix (Steps r) = some (result, follow, tests))
    (ctx : Context) (o : OperationPtr) :
    ((direct r result follow tests).matchRoot ctx o).isSome =
      (r.compileWithSteps.1.matchRoot ctx o).isSome := by
  have ok := ready _ _ _ _ h
  have hc := ok.checks
  rcases r with ⟨c, xs, ts, test, ph, oh, rs, arity, graph, checks, _, handles, creation, replacement⟩
  dsimp only at hc
  subst_vars
  simp only [direct, Executable.matchRoot, Recipe.compileWithSteps, compileSteps,
    Recipe.post, Projections.walk, ok.run, Steps]
  by_cases he : (o.get! ctx).opType = c <;> simp [he, Option.isSome_bind]

theorem direct_eq (r : Recipe) (result : Source) (follow : Option Follow)
    (tests : Array Step) (h : directData? r r.prefix (Steps r) = some (result, follow, tests)) :
    (direct r result follow tests).interpret = r.compileWithSteps.1.interpret := by
  have ok := ready _ _ _ _ h
  have hc := ok.checks
  rcases r with ⟨c, xs, ts, test, ph, oh, rs, arity, graph, checks, _, handles, creation, replacement⟩
  dsimp only at hc
  subst_vars
  funext ctx o
  obtain ⟨v, values, origin⟩ := ok.value
  have dc : creation.decls = [] := ok.decls
  change replacement.values = #[v] at values
  simp only [direct, Executable.interpret, Executable.matchRoot, Recipe.compileWithSteps, compileSteps,
    Recipe.post, Projections.walk, dc, prepareBuild, Projections.build, Projections.Build.apply,
    Projections.readArray, Projections.Read.run, values, ok.run, Steps]
  by_cases he : (o.get! ctx.raw).opType = c <;> simp [he]
  simp [Projections.value, Execution.Plan.table, origin, Entry.project, Projections.Access.eval]
  generalize visit _ ctx.raw _ = visited
  unfold guard
  by_cases good : ((o.get! ctx.raw).results.size = ts.size ∧ (o.get! ctx.raw).operands.size = xs.size) ∧
      test (he ▸ (o.get! ctx.raw).properties) = true <;>
    simp only [good, ↓reduceIte] <;> cases visited <;> rfl

end Veir.Puddle.Scoped.Optimized.Forward
