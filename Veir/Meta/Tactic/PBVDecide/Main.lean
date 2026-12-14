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
    let g ← g.clear info.hypWidthLeBoundNote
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
    -- Introduce the width masks, bounded by the blast width
    let g ← introMaskWidths g
    trace[pbv_decide.goal] m!"after introducing the width masks:{indentD g}"
    -- Translate props on the width vars into props on the masks
    let g ← translatePropsToMask g
    trace[pbv_decide.goal] m!"after translating the preconditions to masks:{indentD g}"
    -- Intro the `BitVec`s
    let g ← introMaskedBitvectors g
    trace[pbv_decide.goal] m!"after introducing the masked `BitVec`s:{indentD g}"
    return g
  withTraceNode `pbv_decide (fun _ => return "lifting to the blast width and pushing the `setWidth`s") do
    -- Lift the goal to the blast width and push the `setWidth`s in
    let g ← liftToBlastWidth g
    trace[pbv_decide.goal] m!"translated goal:{indentD g}"
    -- Drop references to `Nat` width variables
    let g ← dropNatReferences g
    trace[pbv_decide.goal] m!"after removing the references to the `Nat` widths:{indentD g}"
    return g

/--
Helper to run grind on a given `MVarId`. If `grind` could not prove the goal
the original goal state is restored and returned.
-/
meta def runGrind (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let s ← saveState
  try
    let result ← Grind.main g <| ← Grind.mkDefaultParams {}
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
meta def runGrindOnSubgoals (subgoals : List MVarId) : MetaM (List MVarId) := do
  let result := subgoals.map (fun mvar => mvar.withContext do
    let ty ← mvar.getType
    let proved ← withTraceNode `pbv_decide (fun _ => return m!"`grind` on the side goal {ty}") do
      return (← runGrind mvar).isNone
    if !proved then
      logWarning m!"`grind` could not prove the following : {ty}"
    return if proved then none else some mvar)

  return List.reduceOption <| ← result.mapM (·)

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
  -- Keep the untranslated goal, to check counterexamples against it
  let origGoal := g
  -- Unfold derived operations, exposing their widths and values to the reification
  let some g ← unfoldDerivedOps g
    | trace[pbv_decide] "goal closed by unfolding the derived operations"
      replaceMainGoal []
      return
  trace[pbv_decide.goal] m!"the goal seen by the reification:{indentD g}"
  let (ldeclsToRevert, reifiedState) ←
    withTraceNode `pbv_decide (fun _ => return "reifying the widths") do
      ReifyM.run <| reifyWidths g
  -- Revert all ldecls
  let (_, g) ← g.revert ldeclsToRevert.keys.toArray
  trace[pbv_decide.goal] m!"after reverting the hypotheses:{indentD g}"
  -- Compute blastwidth or get it from input
  let blastWidth ← origGoal.withContext <| computeBlastWidth ctx reifiedState
  let (g, translated) ← TranslateM.run { reifiedState with blastWidth } <| pbvTranslate g

  let subgoals ← if ctx.config.grind
                then withTraceNode `pbv_decide (fun _ => return "discharging the side goals") do
                  runGrindOnSubgoals translated.subgoals
                else pure translated.subgoals

  if ctx.config.bv_decide then
    withTraceNode `pbv_decide (fun _ => return "deciding the translated goal with `bv_decide`") do
      closeWithBvDecide g translated origGoal
    replaceMainGoal subgoals
  else
    replaceMainGoal <| g :: subgoals
    return

end Veir.Meta.Tactic.PBVDecide
