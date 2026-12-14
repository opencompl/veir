module

public import Veir.PatternRewriter.Puddle.ScopedMatcherValidity
public meta import Lean

/-! # Prepare a proof after building a rule

Reduce construction once before entering the matcher quantifiers. Recurse only
through graph data, leaving predicates, interpreters and verification proofs
alone. Lean checks definitional equality with the original rule. -/
namespace Veir.Puddle.Scoped.Program

open Lean Elab Tactic
open _root_.Lean.Meta

private meta partial def normalize (e : Lean.Expr) : MetaM Lean.Expr :=
  let rec visit (e : Lean.Expr) : MonadCacheT Lean.Expr Lean.Expr MetaM Lean.Expr :=
    checkCache e fun _ => withIncRecDepth do
      let e := e.headBeta
      let ty ← inferType e
      if ty.isAppOf ``OpCode || ty.isAppOf ``PropertyMatcher || ty.isAppOf ``TypeMatcher then
        return ← whnf e
      unless [``Slot, ``Ref, ``Match, ``Graph, ``Checks, ``Operation, ``Build, ``List,
          ``Rule, ``PatternDef].any ty.isAppOf do return e
      -- Lookup needs the concrete layout even for an irreducible helper.
      -- Keep its named scope in the final AST so dependent simp rules match.
      let v ← if e.isAppOf ``Matcher.locals || e.isAppOf ``Match.attr then pure e
        else if [``Rule, ``Ref, ``Build, ``Operation, ``List].any ty.isAppOf then
          withTransparency .all (whnf e)
        else whnf e
      unless v.isApp do return v
      return mkAppN v.getAppFn (← v.getAppArgs.mapM visit)
  visit e |>.run

public section

-- Reduce the concrete result indices produced by readResults.
dsimproc_decl reduceResultIndex ((_ + 1 : Nat)) := Nat.reduceAdd
attribute [puddle_match] reduceResultIndex

-- Select concrete branches of native computations, leaving symbolic tests intact.
attribute [puddle_match] Bool.false_eq_true Bool.true_eq_false ite_true ite_false

-- Normalize tuples at the matcher boundary, without unfolding the interpreter.
attribute [puddle_match] Meta.values Meta.unpack MetadataTuple.Shape.Values MetadataTuple.Atom.Value
  IsMetadataTuple.shape_type IsMetadataTuple.shape_property IsMetadataTuple.shape_unit
  IsMetadataTuple.shape_type_cons IsMetadataTuple.shape_property_cons Bool.and_eq_true beq_iff_eq

@[puddle_match] theorem forall_inspection_unit (k : Unit → Prop) : (∀ u, k u) ↔ k () :=
  ⟨fun h => h (), fun h u => by cases u; exact h⟩

-- The normalized program already has explicit references. Project straight
-- out of concrete environment pairs without rewriting every intermediate
-- prefix with a separate Ref.eval equation.
private meta partial def projectRef (env r : Lean.Expr) : OptionT MetaM Lean.Expr := do
  let proj (x : Lean.Expr) (fst : Bool) : MetaM Lean.Expr := do
    if x.isAppOf ``Prod.mk then return if fst then x.appFn!.appArg! else x.appArg!
    mkAppM (if fst then ``Prod.fst else ``Prod.snd) #[x]
  if r.isAppOf ``Ref.input then return env
  if r.isAppOf ``Ref.here then return ← proj env true
  if r.isAppOf ``Ref.weaken then return ← projectRef (← proj env false) r.appArg!
  if r.isAppOf ``Ref.unit then return mkConst ``Unit.unit
  if r.isAppOf ``Ref.pair then
    return ← mkAppM ``Prod.mk #[← projectRef env r.appFn!.appArg!, ← projectRef env r.appArg!]
  if r.isAppOf ``Ref.fst || r.isAppOf ``Ref.snd then
    return ← proj (← projectRef env r.appArg!) (r.isAppOf ``Ref.fst)
  failure

dsimproc_decl evalReference (Ref.eval _ _) := fun e => do
  unless e.isAppOfArity ``Ref.eval 5 && e.appArg!.isApp do return .continue
  let some v ← (projectRef e.appFn!.appArg! e.appArg!).run | return .continue
  return .done v

attribute [puddle_match ↓] evalReference

-- Reorder proof binders only. The execution order stays graph, root, checks.
-- Each matcher contributes one pair of arguments to each permutation.
private meta def regroup (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) :=
  forallTelescope e fun xs body => do
    let mut checks : FVarIdMap Nat := {}
    let mut order : List Nat := []
    let mut target := body
    let mut i := xs.size
    while i > 0 do
      i := i - 1
      let d ← inferType xs[i]!
      if i > 0 && d.isAppOf ``Matcher.Checked then
        -- A finish action always consumes the private projection of its start.
        let w := d.appFn!.appArg!
        unless w.isAppOf ``Prod.snd && w.appArg!.isFVar do
          throwError "expected a private matcher output, found {w}"
        checks := checks.insert w.appArg!.fvarId! i
        i := i - 1
      else if i > 0 && d.isAppOf ``Matcher.Started then
        let m := d.appFn!.appArg!
        let x := d.appArg!
        let some j := checks.get? x.fvarId! | throwError "missing deferred check for {m}"
        let y := xs[j-1]!
        let k ← withLocalDeclD `a (← inferType (← mkAppM ``Prod.fst #[x])) fun a => do
          let dummy ← mkAppM ``Matcher.placeholder #[← mkAppM ``Matcher.locals #[m]]
          let pair ← mkAppM ``Prod.mk #[a, dummy]
          mkLambdaFVars #[a, y] (target.replaceFVar x pair)
        target ← mkAppM ``Matcher.Together #[m, k]
        order := (i-1) :: i :: (j-1) :: j :: order
        i := i - 1
      else if i > 0 && d.isAppOf ``Matcher.Holds then
        let k ← mkLambdaFVars #[xs[i-1]!] target
        target ← mkAppM ``Matcher.Structural #[d.appFn!.appFn!.appArg!, d.appFn!.appArg!, k]
        order := (i-1) :: i :: order
        i := i - 1
      else
        target ← mkForallFVars #[xs[i]!] target
        order := i :: order
    unless order.length == xs.size do throwError "unpaired deferred matcher"
    let ys := order.toArray.map (xs[·]!)
    let forward ← withLocalDeclD `h e fun h =>
      mkLambdaFVars (#[h] ++ ys) (mkAppN h xs)
    let backward ← withLocalDeclD `h target fun h =>
      mkLambdaFVars (#[h] ++ xs) (mkAppN h ys)
    -- The kernel checks that filling the hidden component with a
    -- placeholder is definitionally invisible to this continuation.
    let iff := mkApp4 (mkConst ``Iff.intro) e target forward backward
    return (target, ← mkAppM ``propext #[iff])

elab "regroup_matchers" : conv => do
  let (target, proof) ← regroup (← Conv.getLhs)
  Conv.updateLhs target proof

private meta def prepareGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let target := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let iff := target.isAppOf ``Iff
  let lhs := if iff then target.appFn!.appArg! else target
  let lhs' ← if lhs.isAppOf ``Rule.Preserves then do
    mkAppM ``Rule.Preserves #[← normalize lhs.appArg!]
  else do
    unless [``Match.Models, ``Matcher.Models, ``Matcher.ModelsWith].any lhs.isAppOf do
      throwError "expected Rule.Preserves or a matcher lemma, got {target}"
    let q := lhs.appFn!.appArg!
    let graph ← if lhs.isAppOf ``Match.Models then
      normalize (← withTransparency .all (whnf q))
    else do
      let m ← withTransparency .all (whnf q)
      mkAppN m.getAppFn <$> m.getAppArgs.mapM normalize
    pure (mkApp2 lhs.appFn!.appFn! graph lhs.appArg!)
  let target' := if iff then mkApp2 (mkConst ``Iff) lhs' target.appArg! else lhs'
  withTransparency .all (g.change target')

private meta structure Relation where
  args : Array Lean.Expr
  outputs : Array Lean.Expr
  models : Name
  characterize : Name

private meta def relation? (e : Lean.Expr) : Option Relation :=
  if e.isAppOf ``Matcher.Accepted then
    some ⟨#[e.appFn!.appArg!], #[e.appArg!], ``Matcher.models_iff, ``Matcher.accepted_iff_of_models⟩
  else if e.isAppOf ``Matcher.AcceptedWith then
    some ⟨#[e.appFn!.appFn!.appArg!], #[e.appFn!.appArg!, e.appArg!],
      ``Matcher.modelsWith_iff, ``Matcher.acceptedWith_iff_of_models⟩
  else if e.isAppOf ``Match.Accepted then
    some ⟨#[e.appFn!.appFn!.appArg!, e.appFn!.appArg!], #[e.appArg!],
      ``Match.models_iff, ``Match.accepted_iff_of_models⟩
  else none

-- Prove a consequence by abstracting the outputs, keeping all unrelated
-- hypotheses in the context. Reject an ill-shaped use before changing goals.
private meta def openAccepted (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let some rel := relation? (← h.getType)
    | throwError "expected an Accepted or AcceptedWith hypothesis"
  let outputs := rel.outputs
  unless outputs.all (·.isFVar) do throwError "expected matcher results to be local variables"
  let ids := (outputs.map (·.fvarId!)).push h
  let (reverted, g) ← g.revert ids (preserveOrder := true)
  unless reverted.take ids.size == ids do
    throwError "expected independent public result variables"
  g.withContext do
    let target ← g.getType
    let k ← forallBoundedTelescope target (some (outputs.size + 1)) fun xs body => do
      if xs.size != ids.size || body.containsFVar xs.back!.fvarId! then
        throwError "expected a consequence independent of the acceptance proof"
      mkLambdaFVars (xs.take outputs.size) body
    let iff ← mkAppM rel.models (rel.args.push k)
    let type ← inferType iff
    unless ← isDefEq type.appArg! target do
      throwError "expected the matcher's public results followed by the acceptance hypothesis"
    g.replaceTargetEq type.appFn!.appArg! (← mkAppM ``propext #[← mkAppM ``Iff.symm #[iff]])

-- An explicit characterization of all outputs can likewise be checked
-- against an arbitrary continuation, then used as an ordinary rewrite lemma.
private meta def openCharacterization (g : MVarId) : MetaM MVarId := g.withContext do
  let target ← g.getType
  unless target.isAppOf ``Iff do return g
  let some rel := relation? target.appFn!.appArg! | return g
  let outputs := rel.outputs
  unless outputs.all (·.isFVar) do throwError "expected matcher results to be local variables"
  let p ← mkLambdaFVars outputs target.appArg!
  let [g] ← g.apply (← mkAppM rel.characterize (rel.args.push p ++ outputs))
    | throwError "expected a matcher characterization"
  return (← g.intro1P).2

/-- Prepare a rule proof or a matcher lemma. In a lemma about a public
result, `prepare_scoped at h` opens the matcher described by `h`, leaving
any nested helpers available to the caller through their relations. -/
elab "prepare_scoped" : tactic => do
  liftMetaTactic1 fun g => return some (← prepareGoal (← openCharacterization g))
  let target ← getMainTarget
  let lemma := target.isAppOf ``Iff
  let lhs := if lemma then target.appFn!.appArg! else target
  if (lhs.find? (·.isAppOf ``Matcher.start)).isSome then
    -- Resolve operands before commuting checks. Comparing two continuations
    -- over different private environments can otherwise force the kernel to
    -- unfold every downstream match and the interpreters repeatedly.
    let steps ← `(conv| simp only [Rule.Preserves, Matcher.Models, Matcher.ModelsWith,
      ↓ Matcher.start_models, ↓ Matcher.finish_models, ↓ Match.Models, ↓ Match.attr_models, ↓ allResults,
      Matcher.holds_models, ↓ Operation.Models, ↓ Operation.tree, ↓ Build.run, ↓ evalReference, ↓ List.map])
    let join ← `(conv| regroup_matchers)
    if lemma then
      evalTactic (← `(tactic| conv => lhs; $steps:conv; $join:conv))
    else
      evalTactic (← `(tactic| conv => $steps:conv; $join:conv))
  else if lhs.isAppOf ``Matcher.Models || lhs.isAppOf ``Matcher.ModelsWith then
    let steps ← `(conv| simp only [Matcher.Models, Matcher.ModelsWith])
    if lemma then
      evalTactic (← `(tactic| conv => lhs; $steps:conv))
    else
      evalTactic (← `(tactic| conv => $steps:conv))

elab "prepare_scoped" " at " h:ident : tactic => withMainContext do
  let id ← getFVarId h
  liftMetaTactic1 fun g => return some (← openAccepted g id)
  evalTactic (← `(tactic| prepare_scoped))

end
end Veir.Puddle.Scoped.Program
