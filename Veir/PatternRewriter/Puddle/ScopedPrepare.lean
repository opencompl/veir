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

-- Normalize tuples at the matcher boundary, without unfolding the interpreter.
attribute [puddle_match] Meta.values Meta.unpack MetadataTuple.Shape.Values MetadataTuple.Atom.Value
  IsMetadataTuple.shape_type IsMetadataTuple.shape_property IsMetadataTuple.shape_unit
  IsMetadataTuple.shape_type_cons IsMetadataTuple.shape_property_cons Bool.and_eq_true beq_iff_eq

@[puddle_match] theorem forall_inspection_unit (k : Unit → Prop) : (∀ u, k u) ↔ k () :=
  ⟨fun h => h (), fun h u => by cases u; exact h⟩

-- Walk just the continuation spine, transporting a deferred check back to
-- its graph. Each step has to produce an equivalence accepted by the kernel.
private meta partial def pullCheck (m w e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) :=
  withIncRecDepth do
    let e := e.headBeta
    if e.isAppOf ``Matcher.Later then
      unless ← isDefEq e.appFn!.appArg! w do
        throwError "mismatched private inputs in deferred matcher"
      return (e.appArg!, ← mkAppM ``Iff.refl #[e])
    let rule ← if e.isAppOf ``Match.Models then pure ``Matcher.pullMatch
      else if e.isAppOf ``Operation.Models then pure ``Matcher.pullRoot
      else throwError "expected a deferred matcher, found {e}"
    let k := e.appArg!
    let domain := (← whnf (← inferType k)).bindingDomain!
    withLocalDeclD `x domain fun x => do
      let (f, h) ← pullCheck m w (mkApp k x)
      let f ← mkLambdaFVars #[x] f
      let h ← mkLambdaFVars #[x] h
      let a := e.appFn!.appFn!.appArg!
      let b := e.appFn!.appArg!
      let (q, env) := if rule == ``Matcher.pullMatch then (b, a) else (a, b)
      let proof ← mkAppM rule #[m, w, q, env, k, f, h]
      return ((← inferType proof).appArg!.appArg!, proof)

/-- Only the public result may be used by the surrounding continuation.
Replacing the private input with a placeholder is checked by `regroup`. -/
simproc_decl regroupMatcher (Match.Models _ (Matcher.graph _) _) := fun e => do
  let start := e.appFn!.appArg!
  let m := start.appArg!
  let k := e.appArg!
  let domain := (← whnf (← inferType k)).bindingDomain!
  let proof ← withTransparency .default <| withLocalDeclD `x domain fun x => do
    let w ← mkAppM ``Prod.snd #[x]
    let (f, h) ← pullCheck m w (mkApp k x)
    let f ← withLocalDeclD `a (← inferType (← mkAppM ``Prod.fst #[x])) fun a => do
      let dummy ← mkAppM ``Matcher.placeholder #[← mkAppM ``Matcher.locals #[m]]
      let pair ← mkAppM ``Prod.mk #[a, dummy]
      mkLambdaFVars #[a] (f.replaceFVar x pair)
    -- A later, closed Graph helper may take the entire surrounding scope.
    -- The kernel checks that its denotation ignores the private argument,
    -- even if its definition is irreducible for ordinary simplification.
    let args := #[m, k, f, ← mkLambdaFVars #[x] h]
    mkAppM ``Matcher.regroup args <|> withTransparency .all (mkAppM ``Matcher.regroup args)
  return .visit { expr := (← inferType proof).appArg!, proof? := some (← mkAppM ``propext #[proof]) }

private meta def prepareGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let target ← g.getType
  if target.isAppOf ``Rule.Preserves then
    let r ← normalize target.appArg!
    let p ← mkAppM ``Rule.Preserves #[r]
    withTransparency .all (g.change p)
  else if target.isAppOf ``Iff then
    let lhs := target.appFn!.appArg!
    unless [``Match.Models, ``Matcher.Models, ``Matcher.ModelsWith].any lhs.isAppOf do
      throwError "expected a matcher lemma"
    let q := lhs.appFn!.appArg!
    let graph ← if lhs.isAppOf ``Match.Models then normalize q else do
      let m ← withTransparency .all (whnf q)
      mkAppN m.getAppFn <$> m.getAppArgs.mapM normalize
    let lhs' := mkApp2 lhs.appFn!.appFn! graph lhs.appArg!
    withTransparency .all <| g.change (mkApp2 (mkConst ``Iff) lhs' target.appArg!)
  else
    throwError "expected Rule.Preserves or a matcher lemma"

/-- Expose the scoped AST. Reunite mixed helpers before user simp lemmas run. -/
elab "prepare_scoped" : tactic => do
  liftMetaTactic1 fun g => return some (← prepareGoal g)
  let target ← getMainTarget
  let lemma := target.isAppOf ``Iff
  let lhs := if lemma then target.appFn!.appArg! else target
  if (lhs.find? (·.isAppOf ``Matcher.start)).isSome then
    -- Resolve the creation and root operands once here. Otherwise the kernel
    -- must compare the two interpreters when checking private-scope erasure.
    let steps ← `(conv| simp only [Rule.Preserves, Matcher.Models, Matcher.ModelsWith,
      Matcher.start, Matcher.bind_models, Matcher.ret_models, Matcher.finish_models,
      Matcher.scope_models, Operation.tree, Build.run, Ref.eval, List.map])
    let join ← `(conv| simp only [↓ regroupMatcher])
    if lemma then
      evalTactic (← `(tactic| conv => lhs; $steps:conv; $join:conv))
    else
      evalTactic (← `(tactic| conv => $steps:conv; $join:conv))
  else if lhs.isAppOf ``Matcher.Models || lhs.isAppOf ``Matcher.ModelsWith then
    evalTactic (← `(tactic| conv => lhs; simp only [Matcher.Models, Matcher.ModelsWith]))

end
end Veir.Puddle.Scoped.Program
