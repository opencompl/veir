module

public meta import Lean
public meta import Std
public import Lean.Meta.Tactic.BVDecide.Main
public meta import Veir.Meta.Tactic.PBVDecide.Basic
public meta import Veir.Meta.Tactic.PBVDecide.Reify

open Lean Elab Tactic Meta Std Tactic.BVDecide

namespace Veir.Meta.Tactic.PBVDecide

meta structure WidthMaskCex where
  /-- Original counterexample. -/
  counterExample : Expr × BVExpr.PackedBitVec
  /-- Width expression the mask encodes. -/
  widthNatExpr : Expr
  /-- User facing name of the mask. -/
  name : Name

/-- Value of the width, derived from the bitvector. -/
meta def WidthMaskCex.val (self : WidthMaskCex) : Nat :=
  BitVec.cpop self.counterExample.snd.bv |> BitVec.toNat

abbrev WidthMaskCexs := HashMap WidthTm WidthMaskCex

meta instance : ToMessageData WidthMaskCex where
  toMessageData f := m!"{f.widthNatExpr} = {f.val}  \t({f.name} = {f.counterExample.snd.bv})"

meta structure BitVecCex where
  /-- Original counterexample. -/
  counterExample : Expr × BVExpr.PackedBitVec
  /-- Corresponding concrete width. -/
  width : WidthMaskCex
  /-- User facing variable name. -/
  name : Name

/-- Concrete value in terms of the concrete width. -/
meta def BitVecCex.assignedVal (self : BitVecCex) : BitVec self.width.val :=
  self.counterExample.snd.bv.setWidth self.width.val

abbrev BitVecCexs := Array BitVecCex

meta instance : ToMessageData BitVecCex where
  toMessageData f := m!"{f.name} = {f.assignedVal}"

meta def findFVarIdInCounterExample? (cex : CounterExample) (id : FVarId) : Option (Expr × BVExpr.PackedBitVec) :=
  cex.equations.find? (fun (e, _) => Id.run do
    let some fvar := Expr.fvarId? e | return false
    return fvar == id
  )

/--
Find masks in the counterexamples and convert them into `Nat` widths to display
in the error message. Warn if any masks were not assigned a value.
-/
meta def getWidthCounterExamples (translated : Translated) (counterExample : CounterExample) : MetaM WidthMaskCexs := do
  let mut widthMaskCexs : WidthMaskCexs := {}

  for (widthTm, winfo) in translated.widthInfos do
    let name ← widthTm.toName translated.toReifyState.fvarMap
    let originalNatWidth ← widthTm.toExpr translated.env
    match findFVarIdInCounterExample? counterExample winfo.widthMaskFVar with
    | some (eq, bv) => do
      -- Check that the mask is a mask.
      let isMask := bv.bv &&& (bv.bv + 1)
      if isMask != 0#bv.w then
        throwError m!"Generated counterexample for mask {name} ({originalNatWidth}) is not a mask. \
                        {bv.bv}, {name} &&& {name} + 1 = {isMask} != 0."

      let username ← counterExample.goal.withContext do eq.fvarId!.getUserName
      widthMaskCexs := widthMaskCexs.insert widthTm {
          counterExample := (eq, bv),
          widthNatExpr := originalNatWidth,
          name := username,
      }
    | none =>
      logWarning m!"No assignment found in the counterexample for mask {name} of width {originalNatWidth}."

  return widthMaskCexs

/--
Find bitvecs in the counterexamples and convert them to their corresponding width.
-/
meta def getBitVecCounterExamples (bvInfos : BitVecInfos) (widthCexs: WidthMaskCexs)
    (counterExample : CounterExample) (fvarMap : FvarMap) : MetaM BitVecCexs := do
  bvInfos.mapM (fun bvinfo => counterExample.goal.withContext do
    let name ← bvinfo.bvVar.getUserName
    match findFVarIdInCounterExample? counterExample bvinfo.bvVar with
    | some (eq, bv) => do
      let some widthCex := widthCexs[bvinfo.bvWidthTm]?
        | throwError m!"Width ({← bvinfo.bvWidthTm.toName fvarMap}) of BitVec {name} is missing from the generated counterexamples."
      return {counterExample := (eq, bv), width := widthCex, name}
    | none =>
      throwError m!"No counterexample generated for BitVec {name}"
  )

/--
If `e` is a leaf `t.setWidth o` of a `BitVec` of a translated width, the leaf `t`
together with the value of the atom truncated to the width of `t`.
-/
meta def leafCounterExample? (translated : Translated) (widthCexs : WidthMaskCexs)
    (e : Expr) (bv : BVExpr.PackedBitVec) : MetaM (Option MessageData) := do
  let_expr BitVec.setWidth w _ t := e | return none
  let (widthTm, _) ← ReifyM.run (WidthTm.reify w) { env := translated.env }
  let some widthCex := widthCexs[widthTm]? | return none
  return some m!"{t} = {bv.bv.setWidth widthCex.val}"

/--
Convert a `bv_decide` counterexample into a message, mapping concrete mask `BitVec`
values to concrete width `Nat` values, and keeping track if any counterexamples
belong to expressions which have been abstracted as opaque variables, or if any
widths were abstracted as atoms independent of the other widths.
-/
meta def prettyPrintCounterExample (counterExample : CounterExample) (translated : Translated) : MetaM MessageData := do
  let widthCexs ← getWidthCounterExamples translated counterExample
  let bitvecCexs ← getBitVecCounterExamples translated.bitvecInfos widthCexs counterExample translated.fvarMap

  let visitedExamples : HashSet Expr := widthCexs.fold (fun acc _ cex => acc.insert cex.counterExample.fst)
                                     <| bitvecCexs.foldl (fun acc cex => acc.insert cex.counterExample.fst) {}

  let opaqueVariables : Array MessageData ← counterExample.equations.filterMapM
    (fun (eq, bv) => counterExample.goal.withContext do
      if visitedExamples.contains eq then
        return none
      -- Leaves are shown as values of their own width
      if let some leaf ← leafCounterExample? translated widthCexs eq bv then
        return m!"{leaf} ({eq} = {bv.bv})"
      return m!"{eq} = {bv.bv}"
    )

  -- Widths that are neither variables, literals nor sums are atoms whose masks
  -- are unrelated to the masks of the other widths.
  let opaqueWidths : Array Expr :=
    translated.widthInfos.keys.filterMap (fun | .atom id => if translated.fvarMap.contains id then none else some id | _ => none)
      |>.toArray.qsort (· < ·) |>.map (translated.env[·]!)

  let mut err := m!""
  if opaqueVariables.isEmpty && opaqueWidths.isEmpty then
    err := err ++ "`pbv_decide` found a counterexample, consider the following assignment:\n"
  else
    err := err ++ "`pbv_decide` found a potentially spurious counterexample.\n"
    unless opaqueWidths.isEmpty do
      err := err ++ "  The following widths were abstracted as independent variables:\n"
      err := opaqueWidths.foldl (init := err) (fun acc e => acc ++ m!"    - {e}\n")
    unless opaqueVariables.isEmpty do
      err := err ++ "  The following expressions were abstracted as opaque variables:\n"
      err := opaqueVariables.foldl (init := err) (fun acc e => acc ++ m!"    - " ++ e ++ "\n")
    err := err ++ "Consider the following assignment:\n"

  -- Sort the counterexamples by name
  let widthCexsA := (widthCexs.filter fun tm _ => !(tm matches .lit _)).valuesArray |>
                      Array.qsort (lt := (fun a b => Name.lt a.name b.name))
  let bitvecCexs := bitvecCexs.qsort (fun a b => Name.lt a.name b.name)

  err := widthCexsA.foldl (init := err) (fun acc cex => acc ++ m!"  {cex}\n")
  err := bitvecCexs.foldl (init := err) (fun acc cex => acc ++ m!"  {cex}\n")

  return err

/--
Run `bv_decide` on a goal, throws with a pretty printed message if a
counterexample was found.
-/
public meta def closeWithBvDecide (goal : MVarId) (translated : Translated) : TacticM Unit :=
  IO.FS.withTempFile fun _ lratFile => do
    let ctx ← TacticContext.new lratFile {}
    let params ← Grind.mkDefaultParams {}

    match ← Grind.GrindM.run (params := params)
            <| bvDecide' (.mvarIdTarget goal) ctx with
    | .ok _ => return
    | .error counterExample => counterExample.goal.withContext do
        let error ← prettyPrintCounterExample counterExample translated
        throwError (← addMessageContextFull error)

end Veir.Meta.Tactic.PBVDecide
