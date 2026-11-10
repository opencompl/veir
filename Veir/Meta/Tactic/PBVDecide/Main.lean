module

public meta import Lean
public meta import Std
public import Veir.Data.PBV
public meta import Veir.Meta.Tactic.PBVDecide.Config
public meta import Veir.Meta.Tactic.PBVDecide.Reify
public meta import Veir.Meta.Tactic.PBVDecide.Elim
public meta import Veir.Meta.Tactic.PBVDecide.CounterExample
public meta import Veir.Meta.Tactic.PBVDecide.Push
public import Veir.Meta.Tactic.PBVDecide.PBVPushSimp

open Lean Elab Tactic Meta Std

namespace Veir.Meta.Tactic.PBVDecide

open Veir.Data.PBV

/--
Clear `FVar`s relating masks to the original `Nat` widths.
-/
meta def dropNatReferences (g : MVarId) : TranslateM MVarId := g.withContext do
  (← get).widthInfos.foldM (init := g) fun g _ info => do
    let g ← if let some hyp := info.hypWidthLeBoundNote then g.clear hyp else pure g
    let g ← g.clear info.widthMaskHypFvar
    return g

/--
Translate the parametric `BitVec` goal into a concrete width goal, using the
reified widths, `BitVec`s and preconditions. The side goals generated along the
way are collected in the `TranslateState`.
-/
meta def pbvTranslate (g : MVarId) : TranslateM MVarId := g.withContext do
  let g ← withTraceNode `pbv_decide
      (fun _ => return m!"introducing the masks at the blast width {(← read).blastWidth}") do
    -- Intro the masked `BitVec`s, creating and bounding the masks of their widths
    let g ← introMaskedBitvectors g
    trace[pbv_decide.goal] m!"after introducing the masked `BitVec`s:{indentD g}"
    -- Translate props on the width vars into props on the masks
    let g ← translatePropsToMask g
    trace[pbv_decide.goal] m!"after translating the preconditions to masks:{indentD g}"
    -- Introduce the width masks, bounded by the blast width
    let g ← introMaskWidths g
    trace[pbv_decide.goal] m!"after introducing the width masks:{indentD g}"
    return g
  withTraceNode `pbv_decide (fun _ => return "lifting to the blast width and pushing the `setWidth`s") do
    -- Lift the goal to the blast width and push the `setWidth`s in
    let g ← liftToBlastWidth g
    trace[pbv_decide.goal] m!"translated goal:{indentD g}"
    -- Drop references to `Nat` width variables
    let g ← dropNatReferences g
    trace[pbv_decide.goal] m!"after removing the references to the `Nat` widths:{indentD g}"
    return g

/-- `Nat.mod_le` (`x % y ≤ x`), instantiated on every `x % y` in the goal. -/
meta def modLeTheorem : MetaM Grind.EMatchTheorem := do
  let type ← inferType (mkConst ``Nat.mod_le)
  forallTelescope type fun xs _ => do
    let pat ← mkAppM ``HMod.hMod #[xs[0]!, xs[1]!]
    Grind.mkEMatchTheorem ``Nat.mod_le xs.size [pat.abstract xs] .user (minIndexable := false) []

/--
Helper to run grind on a given `MVarId` with the given `params`. If `grind` could not
prove the goal the original goal state is restored and returned.
-/
meta def runGrind (g : MVarId) (params : Grind.Params) : MetaM (Option MVarId) := g.withContext do
  let s ← saveState
  try
    let result ← Grind.main g params
    if result.hasFailed then
      s.restore
      return some g
    else
      return none
  catch _ =>
    s.restore
    return some g

/--
Run `grind` on a list of `MVarId`s, warning if any were not discharged.
-/
meta def runGrindOnSubgoals (subgoals : List MVarId) (warn : Bool := false) : MetaM (List MVarId) := do
  -- `Nat.mod_le` is needed for the side goals bounding widths that contain `%`
  let grindParams ← Grind.mkDefaultParams {}
  let grindParams := { grindParams with extra := grindParams.extra.push (← modLeTheorem) }
  let result := subgoals.map (fun mvar => mvar.withContext do
    let ty ← mvar.getType
    let proved ← withTraceNode `pbv_decide (fun _ => return m!"`grind` on the side goal {ty}") do
      return (← runGrind mvar grindParams).isNone
    if !proved && warn then
      logWarning m!"`grind` could not prove the following : {ty}"
    return if proved then none else some mvar)

  return List.reduceOption <| ← result.mapM (·)

/--
Whether the non-width `Nat` term `natTm` can be expressed as a mask: it must not depend on a
`BitVec` variable to be reverted, and the atoms it needs bounded must be bounded, either already
(as widths, or by the preconditions) or provably by `bound`.
-/
meta def natTmIsMaskable (g : MVarId) (reifiedState : ReifyState) (boundAtoms : HashSet Nat)
    (bound : Nat) (natTm : WidthTm) : MetaM Bool := do
  -- A literal is already a constant, and as a mask it would raise the blast width to its
  -- value, so a literal above the bound is not expressed as a mask.
  if let .lit val := natTm then
    if val > bound then
      trace[pbv_decide] m!"it is a literal larger than the bound {bound}"
      return false
  let atoms := natTm.atoms
  let hasRevertedFvar ← atoms.foldM (fun acc id => do
      let some expr := reifiedState.env[id]? | return acc
      let hasFvar := expr.hasAnyFVar (fun f => reifiedState.bvs.contains f)
      return acc || hasFvar
    ) false
  if hasRevertedFvar then
    trace[pbv_decide] m!"it depends on a `BitVec` variable to be reverted"
    return false
  let toBoundAtoms := natTm.boundAtoms true
  if boundAtoms.union toBoundAtoms == boundAtoms then
    trace[pbv_decide] m!"the atoms it needs bounded are widths, or bounded by the preconditions"
    return true
  -- Some non-width nat variables might be bounded in the context, so check:
  -- create the bounds for the extra atoms
  let extra := toBoundAtoms.diff boundAtoms
  trace[pbv_decide] m!"it needs the atoms \
    {← extra.toList.mapM fun id => (WidthTm.atom id).toExpr reifiedState.env} bounded by {bound}"
  let (_, tstate) ← TranslateM.run { reifiedState with blastWidth := bound} do
    for id in extra do
      let _ ← getOrCreateFreshMVar g (.rel (.atom id) .le (.lit bound))
  -- try to prove them: if they are all proven, the term can be expressed as a mask
  let unproven ← runGrindOnSubgoals tstate.subgoals
  return unproven.isEmpty

/-- Add the non-width `Nat` terms that can be expressed as masks to `WidthTms`. -/
meta def filterNatTms (g : MVarId) (reifiedState : ReifyState) (bound : Nat) : MetaM ReifyState := do
  -- Find the atoms which will be bound
  let boundAtoms : HashSet Nat :=
    reifiedState.widthTms.fold (fun acc wTm =>
      HashSet.union acc $ wTm.boundAtoms true)
    <| reifiedState.props.fold (fun acc wprop _ =>
      acc.union wprop.boundAtoms) {}
  -- Add `WidthTm` terms which don't correspond to widths but can be expressed as masks
  -- without introducing any extra bounds on `Nat` variables
  let widthTms' ← reifiedState.natTms.foldM
    (init := reifiedState.widthTms)
    fun tms natTm => do
      let expr ← natTm.toExpr reifiedState.env
      let maskable ← withTraceNode `pbv_decide (fun _ => return m!"the `Nat` term {expr}") do
        natTmIsMaskable g reifiedState boundAtoms bound natTm
      return if maskable then tms.insert natTm else tms
  return { reifiedState with widthTms := widthTms'}

/--
Compute the blast width, or get it from the configuration.
-/
meta def computeBlastWidth (ctx : PbvDecideContext) (s : ReifyState) : MetaM Nat := do
  let blastWidth := ctx.config.blastWidth.getD <| Nat.max
          (s.props.getUpperBound ctx.bmcBound)
          <| s.widthTms.getUpperBound ctx.bmcBound
  if ctx.config.blastWidth.isSome then
    trace[pbv_decide] m!"blast width {blastWidth}, set in the configuration"
  else
    trace[pbv_decide] m!"blast width {blastWidth}"
  return blastWidth

/--
Translate the goal from a parametric multi-width goal into a concrete width goal
which can be decided using `bv_decide`. Discharge any generated goals based on
the provided context.
-/
public meta def runPbvDecide (g : MVarId) (ctx : PbvDecideContext) : TacticM Unit := do
  -- Move all implications into the context
  let (_, g) ← g.introNP (getIntrosSize (← instantiateMVars (← g.getType)))
  -- Split conjunctions
  let g ← g.casesAnd
  -- Unfold the operations defined in terms of others
  let some g ← unfoldDerivedOps g
    | replaceMainGoal []
      return
  trace[pbv_decide.goal] m!"the goal seen by the reification:{indentD g}"
  -- Keep the untranslated goal, to check counterexamples against it
  let origGoal := g
  let (ldeclsToRevert, reifiedState) ←
    withTraceNode `pbv_decide (fun _ => return "reifying the widths") do
      ReifyM.run <| reifyWidths g
  -- Add the `natTms` that can be expressed as masks to the `widthTms`
  let reifiedState ←
    withTraceNode `pbv_decide (fun _ => return "expressing the `Nat` terms as masks") do
      filterNatTms g reifiedState ctx.bmcBound
  -- Revert all ldecls
  let (_, g) ← g.revert ldeclsToRevert.keys.toArray
  trace[pbv_decide.goal] m!"after reverting the hypotheses:{indentD g}"
  -- Compute blastwidth or get it from input
  let blastWidth ← origGoal.withContext <| computeBlastWidth ctx reifiedState
  let (g, translated) ← TranslateM.run { reifiedState with blastWidth } <| pbvTranslate g

  let subgoals ← if ctx.config.grind
                then withTraceNode `pbv_decide (fun _ => return "discharging the side goals") do
                  runGrindOnSubgoals translated.subgoals true
                else pure translated.subgoals

  if ctx.config.bv_decide then
    withTraceNode `pbv_decide (fun _ => return "deciding the translated goal with `bv_decide`") do
      closeWithBvDecide g translated origGoal
    replaceMainGoal subgoals
  else
    replaceMainGoal <| g :: subgoals
    return

end Veir.Meta.Tactic.PBVDecide
