module

public meta import Lean
public import Veir.Data.PBV
public meta import Veir.Meta.Tactic.PBVDecide.Basic

open Lean Meta Std

open Veir.Data.PBV

namespace Veir.Meta.Tactic.PBVDecide

/--
Get the side goal for `prop`, creating a fresh mvar for it if there is none yet.
-/
public meta def getOrCreateFreshMVar (g : MVarId)
  (prop : WidthProp) : TranslateM Expr := do
  if let some mvar := (← get).freshMVars.get? prop then
    return .mvar mvar
  else
    let freshMVar ← g.withContext do mkFreshExprMVar (← prop.toExprM)
    modifyGet fun s =>
      (freshMVar, { s with freshMVars := s.freshMVars.insert prop freshMVar.mvarId! })

/-- Create a proof obligation that the `WidthTm` is bounded by the blastWidth. -/
meta def WidthInfo.getOrMakeBound (self : WidthInfo) (tm : WidthTm) (g : MVarId) : TranslateM (MVarId × FVarId) := do
  if let some fvarId := self.hypWidthLeBoundNote then
    return (g, fvarId)
  let maskName := Name.mkSimple s!"m_{← tm.toNameM}"
  let hypWidthLeBound ← getOrCreateFreshMVar g (.rel tm .le (.lit (← read).blastWidth))
  let (hypWidthLeBoundFvar, g) ← g.withContext do g.note (Name.mkSimple s!"h_{maskName}_le_blast") hypWidthLeBound
  trace[pbv_decide] m!"bounding the mask {maskName}, with the side goal \
    {← tm.toExprM} ≤ {(← read).blastWidth}"
  modify fun s => { s with widthInfos := s.widthInfos.insert tm { self with hypWidthLeBoundNote := hypWidthLeBoundFvar } }
  return (g, hypWidthLeBoundFvar)

/--
Given a width term (`widthTm`), introduce a `BitVec` variable corresponding
to the mask of that width, and enforce it as a mask with
`and_add_one_eq_zero_of_maskOfWidth`. The hypothesis bounding the width by the blast
width is not introduced here, but on demand by `WidthInfo.getOrMakeBound`.
-/
meta def introMaskWidth (g : MVarId) (widthTm : WidthTm)
  : TranslateM (MVarId × WidthInfo) := g.withContext do
    -- Apply width_elim
    let expr ← widthTm.toExprM
    let [g] ← g.apply <| ← mkAppM ``width_elim
        #[mkNatLit (← read).blastWidth, expr, ← g.getType]
      | throwError m!"{``width_elim} should generate a goal"
    -- Intros
    let name ← widthTm.toNameM
    let maskName := Name.mkSimple s!"m_{name}"
    let (#[mask, maskHyp], g) ← g.introN 2 [maskName, Name.mkSimple s!"h_{maskName}"]
      | throwError m!"Failed to intro {``width_elim}"
    -- The bound on the width is introduced when needed, by `WidthInfo.getOrMakeBound`.
    trace[pbv_decide] m!"mask {maskName} for {expr}"
    -- Assert the BitVec mask constraint.
    let hypExpr ← g.withContext do mkAppM ``and_add_one_eq_zero_of_maskOfWidth #[mkFVar maskHyp]
    let (_, g) ← g.note (Name.mkSimple s!"h_{maskName}_bv_mask") hypExpr

    let info : WidthInfo := {
      widthMaskFVar := mask,
      widthMaskHypFvar := maskHyp
    }
    modifyGet fun s =>
      ((g, info), { s with widthInfos := s.widthInfos.insert widthTm info })

/--
Introduce the mask of a width literal. Its value is known, so the mask is
defined directly, and the proofs that it is a mask and is within the blast width
are computed.
-/
meta def introMaskLit (g : MVarId) (widthLit : WidthTm) : TranslateM (MVarId × WidthInfo) := g.withContext do
  let .lit val := widthLit | throwError m!"{← widthLit.toExprM} is not a width literal."
  if val > (← read).blastWidth then
    throwError m!"Literal width {val} is greater than blast width ({(← read).blastWidth})"
  let o := mkNatLit (← read).blastWidth
  let n := mkNatLit val
  -- Create the concrete BitVec value corresponding to the mask of this Lit
  let lit ← mkAppM ``BitVec.ofNat #[o, mkNatLit (2 ^ val - 1)]
  let maskTy ← mkAppM ``BitVec #[o]
  -- Define the mask
  let maskName := Name.mkSimple s!"m_{← widthLit.toNameM}"
  trace[pbv_decide] m!"mask {maskName} for the literal {val}"
  let g ← g.assertExt maskName maskTy lit
  let (mask, g) ← g.intro1P
  let (_maskValue, g) ← g.introN 1 [Name.mkSimple s!"{maskName}_val"]
  -- Prove that the mask is indeed a maskOfWidth
  let (maskHyp, g) ← g.withContext do
    let applyMask ← mkAppM ``maskOfWidth #[o, n]
    let proof ← mkExpectedTypeHint (← mkEqRefl (.fvar mask)) (← mkEq (.fvar mask) applyMask)
    g.note (Name.mkSimple s!"h_{maskName}") proof
  -- Prove that the lit respects the bound
  let (hypWidthLeBound, g) ←
    g.note (Name.mkSimple s!"h_{maskName}_le_blast") <| ← mkDecideProof (mkNatLE n o)

  let info : WidthInfo := {
    widthMaskFVar := mask,
    widthMaskHypFvar := maskHyp,
    hypWidthLeBoundNote := hypWidthLeBound,
  }
  modifyGet fun s =>
    ((g, info), { s with widthInfos := s.widthInfos.insert widthLit info })

/--
Get the mask of a width term, creating it if needed. Composite masks are created
from the masks of the subterms, together with a theorem relating them.
-/
meta def getOrCreateWidthMask (g : MVarId) (widthTm : WidthTm) : TranslateM (MVarId × WidthInfo) := do
  -- Check if this width term is already in widthInfos
  if let some info := (← get).widthInfos[widthTm]? then
    trace[pbv_decide] m!"reusing the mask of {← widthTm.toExprM}"
    return (g, info)
  -- Otherwise, recurse through the term to create it
  match widthTm with
  | .atom _ => introMaskWidth g widthTm
  | .lit _ => introMaskLit g widthTm
  | .bin v op w => do
    -- Get or create masks of the children
    let (g, vInfo) ← getOrCreateWidthMask g v
    let (g, wInfo) ← getOrCreateWidthMask g w
    -- Intro the mask for this term
    let (g, thisInfo) ← introMaskWidth g widthTm
    -- Relate the mask of the sum, difference or modulo to the masks of its parts.
    let (g, thm, args) ← match op with
      | .add => pure (g, ``add_eq_shiftLeft_of_maskOfWidth, #[
        .fvar vInfo.widthMaskHypFvar,
        .fvar wInfo.widthMaskHypFvar,
        .fvar thisInfo.widthMaskHypFvar])
      | .sub => do
          let (g, vfvar) ← vInfo.getOrMakeBound v g
          pure (g, ``sub_eq_shiftRight_of_maskOfWidth, #[
            .fvar vfvar,
            .fvar vInfo.widthMaskHypFvar,
            .fvar wInfo.widthMaskHypFvar,
            .fvar thisInfo.widthMaskHypFvar])
      | .mod => do
          let vPlusOne := WidthTm.bin v .add (.lit 1)
          trace[pbv_decide] m!"bounding the modulo operand: {← vPlusOne.toExprM} ≤ {(← read).blastWidth}"
          let hypName := Name.mkSimple s!"{← vPlusOne.toNameM}_le_blast"
          let hypWidthLeBound ← getOrCreateFreshMVar g (.rel vPlusOne .le (.lit (← read).blastWidth))
          let (vFvarBound, g) ← g.withContext do g.note hypName hypWidthLeBound
          pure (g, ``mod_eq_shiftLeft_of_maskOfWidth, #[
            .fvar vFvarBound,
            .fvar vInfo.widthMaskHypFvar,
            .fvar wInfo.widthMaskHypFvar,
            .fvar thisInfo.widthMaskHypFvar])
    trace[pbv_decide] m!"the mask of {← widthTm.toExprM} is built from the masks of \
      {← v.toExprM} and {← w.toExprM} by {.ofConstName thm}"
    let (_hyp, g) ← g.withContext do
      g.note (Name.mkSimple s!"bv_{← widthTm.toNameM}")
      <| ← mkAppM thm args
    return (g, thisInfo)

/--
Given a `WidthProp` and a `proof` of it, construct a proof of the same prop
stated in terms of the masks.
-/
meta def getMaskedExprFromProp (g : MVarId) (prop : WidthProp) (proof : Expr)
    : TranslateM (MVarId × Expr) := g.withContext do
  -- Ensure the proof and prop match.
  unless ← isDefEq (← inferType proof) (← prop.toExprM)
    do throwError m!"Prop : {← prop.toExprM} doesn't match the proof : {← inferType proof}"
  -- Recurse over the prop structure
  match prop with
  | .rel v op w =>
    let (g, vInfo) ← getOrCreateWidthMask g v
    let (g, wInfo) ← getOrCreateWidthMask g w
    let (g, vfvar) ← vInfo.getOrMakeBound v g
    let (g, wfvar) ← wInfo.getOrMakeBound w g
    let thm := match op with
      | .lt => ``lt_of_lt_of_eq_maskOfWidth
      | .le => ``le_of_le_of_eq_maskOfWidth
      | .eq => ``eq_of_eq_of_eq_maskOfWidth
    let expr ← g.withContext <| mkAppM thm #[
          .fvar vfvar,
          .fvar wfvar,
          .fvar vInfo.widthMaskHypFvar,
          .fvar wInfo.widthMaskHypFvar,
          proof,
        ]
    return (g, expr)
  | .and a b => do
    let (g, aExpr) ←
      getMaskedExprFromProp g a (← mkAppM ``And.left  #[proof])
    let (g, bExpr) ←
      getMaskedExprFromProp g b (← mkAppM ``And.right #[proof])
    let expr ← g.withContext <| mkAppM ``And.intro #[aExpr, bExpr]
    return (g, expr)

/-- State each reified width prop in terms of the masks, adding it to the context. -/
public meta def translatePropsToMask (g : MVarId) : TranslateM MVarId := do
  (← read).props.foldM (init := g) fun g widthProp proof => do
    trace[pbv_decide] m!"stating the precondition {proof} : {← widthProp.toExprM} on the masks"
    -- Obtain the `Expr` of the prop in terms of the mask.
    let (g, expr) ← getMaskedExprFromProp g widthProp proof
    -- State the prop in terms of the masks.
    let (_, g) ← g.note (Name.mkSimple s!"bv_{← widthProp.toNameM}") expr
    return g

/--
Given the width terms in the formula, translate all `Nat` widths into `BitVec`
masks and introduce the hypotheses that model the masks.
-/
public meta def introMaskWidths (g : MVarId) : TranslateM MVarId
  := g.withContext do
  -- Intro all the masks
  (← read).widthTms.foldM
    (init := g)
    fun g widthTm => do
      let (g, info) ← getOrCreateWidthMask g widthTm
      -- Generate the hypothesis that the width is bounded by the blastWidth
      let (g, _) ← info.getOrMakeBound widthTm g
      return g

/--
Eliminate a single `BitVec` variable, replacing it with a variable at the blast
width constrained by the mask of its width. `Unchecked` because `widthTm` is trusted to be the width of
`bvFVarId`; it is not re-derived from the local context.
-/
meta def introBitvecFVarUnchecked (g : MVarId) (bvFVarId : FVarId) (widthTm : WidthTm) :
      TranslateM MVarId := do
  -- Revert to expose forall with the BitVec.
  let (#[oldVar], g) ← g.revert #[bvFVarId]
    | throwError m!"Reverting {g} should produce a var."
  -- Generate width mask
  let (g, info) ← getOrCreateWidthMask g widthTm
  -- Generate the hypothesis that the width is bounded by the blastWidth
  let (g, boundFvar) ← info.getOrMakeBound widthTm g
  -- Apply ``var_elim.
  let appl ← g.withContext <| mkAppM ``var_elim #[.fvar boundFvar, .fvar info.widthMaskHypFvar]
  let [g] ← g.apply appl
    | throwError m!"{``var_elim} should generate a single goal. Produced {g}"

  let name ← oldVar.getUserName
  let (#[bvVar, bvHyp], g) ← g.withContext <| g.introN 2
    [name, Name.mkSimple s!"h_{name}_maskOfWidth_{← widthTm.toNameM}"]
    | throwError m!"Expecting two intros from {g}"

  modifyGet fun s =>
    (g, { s with bitvecInfos := s.bitvecInfos.push { bvVar, bvHyp, bvWidthTm := widthTm, origVar := bvFVarId } })

/--
Eliminate the bitvector variables to introduce the masked versions.
-/
public meta def introMaskedBitvectors (g : MVarId) : TranslateM MVarId := do
  (← read).bvs.foldM (init := g) fun g bvFvarId widthTm => do
    introBitvecFVarUnchecked g bvFvarId widthTm

end Veir.Meta.Tactic.PBVDecide
