module

public import Veir.Interfaces.ConstantLikeInterfaces
public import Veir.Interpreter.Basic
public import Veir.Interpreter.Evaluate
public import Veir.PatternRewriter.Basic

/-!
  # Constant folding decision interface

  This file is the public entry point for deciding whether operations fold,
  for materializing folded constants in the IR, and for the rewrite pattern
  that applies a fold to an operation.
-/

public section

namespace Veir

/-- Rank the fold outcome of an entire operation by its first result -/
private def foldPreference (results : Option (Array FoldDecision)) : Nat :=
  match results.bind (·[0]?) with
  | none => 0
  | some (FoldDecision.useOperand _) => 1
  | some (FoldDecision.useConstant value) => if value.isPoison then 3 else 2

/-- Return the better fold outcome, retaining the first when both rank equally. -/
private def preferredFold (first second : Option (Array FoldDecision)) :
    Option (Array FoldDecision) :=
  if foldPreference first < foldPreference second then second else first

/-- Every result of the operation folds to poison, for the result types that
    have a poison representation. -/
private def allResultsPoison (resultTypes : Array TypeAttr) : Option (Array FoldDecision) := do
  return (← resultTypes.mapM RuntimeValue.getPoisonForType).map .useConstant

/--
  Fold an operation by consulting its dialect's fold table, which may fire
  whether or not the operands are known.
-/
private def foldByTable (opType : OpCode) (properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (constOperands : Array (Option RuntimeValue))
    : Option (Array FoldDecision) :=
  HasOpInfo.tryFold opType properties resultTypes constOperands

/--
  Fold an operation by evaluating it, which requires every operand to be known.
  Evaluation that triggers UB folds to poison.
-/
private def foldByEvaluation (opType : OpCode) (properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (constOperands : Array (Option RuntimeValue))
    : Option (Array FoldDecision) := do
  let values ← constOperands.mapM id
  match foldEvaluate opType properties resultTypes values with
  | .fail _ => none
  | .ok results => return results.map .useConstant
  | .ub _ => allResultsPoison resultTypes

/--
  Fold an operation that propagates poison and has a wholly poisoned operand.
  Unlike evaluation, this fires whether or not the remaining operands are known.
-/
private def foldPoisonedOperand (opType : OpCode)
    (resultTypes : Array TypeAttr) (constOperands : Array (Option RuntimeValue))
    : Option (Array FoldDecision) := do
  guard opType.propagatesPoison
  guard (constOperands.any fun
    | some value => value.isPoison
    | none => false)
  allResultsPoison resultTypes

/--
  Decide whether an operation folds, given its opcode, properties, result
  types, and the values of its constant-defined operands (`constOperands[i] =
  some rv` iff operand `i` is known to hold the constant `rv`).
-/
def OpCode.foldsTo (opType : OpCode) (properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (constOperands : Array (Option RuntimeValue))
    : Option (Array FoldDecision) := do
  guard (!opType.isConstantLike)
  if let some poisonDecision := foldPoisonedOperand opType resultTypes constOperands then
    return poisonDecision
  let tableDecision := foldByTable opType properties resultTypes constOperands
  let evaluationDecision := foldByEvaluation opType properties resultTypes constOperands
  preferredFold tableDecision evaluationDecision

/--
  Convenience wrapper around `OpCode.foldsTo`.
-/
def OperationPtr.foldsTo (op : OperationPtr)
    (ctx : WfIRContext OpCode) (opInBounds : op.InBounds ctx.raw)
    (constOperands : Array (Option RuntimeValue)) : Option (Array FoldDecision) := do
  guard (constOperands.size = op.getNumOperands ctx.raw opInBounds)
  let opType := op.getOpType ctx.raw opInBounds
  OpCode.foldsTo opType
    (op.getProperties ctx.raw opType opInBounds (by grind))
    (op.getResultTypes ctx.raw opInBounds) constOperands

/--
Try to fold an operation and materialize its replacement values. The return
values distinguish three outcomes:
* `some (rewriter, some results)` - the fold succeeded
* `some (rewriter, none)` - the operation did not fold, or the dialect declined
  to materialize one of its constants
* `none` - a hard failure indicating some sort of serious problem
-/
private structure FoldResultOf (oldBounds : GenericPtr → Prop) where
  rewriter : PatternRewriter OpCode
  results : Option (Array ValuePtr)
  preserves : ∀ ptr : GenericPtr, oldBounds ptr → ptr.InBounds rewriter.ctx.raw
  resultsIn : ∀ values, results = some values → ∀ value ∈ values, value.InBounds rewriter.ctx.raw

private abbrev FoldResult (initial : PatternRewriter OpCode) :=
  FoldResultOf (fun ptr => ptr.InBounds initial.ctx.raw)

private structure FoldStateOf (oldBounds : GenericPtr → Prop) where
  rewriter : PatternRewriter OpCode
  values : Array ValuePtr
  preserves : ∀ ptr : GenericPtr, oldBounds ptr → ptr.InBounds rewriter.ctx.raw
  valuesIn : ∀ value ∈ values, value.InBounds rewriter.ctx.raw

private abbrev FoldState (initial : PatternRewriter OpCode) :=
  FoldStateOf (fun ptr => ptr.InBounds initial.ctx.raw)

private def PatternRewriter.tryFold (rewriter : PatternRewriter OpCode) (opType : OpCode)
    (properties : propertiesOf opType) (resultTypes : Array TypeAttr)
    (operands : Array ValuePtr) (insertionPoint : InsertPoint)
    (hoper : ∀ value ∈ operands, value.InBounds rewriter.ctx.raw)
    (hip : insertionPoint.InBounds rewriter.ctx.raw) : Option (FoldResult rewriter) := do
  let some decision := opType.foldsTo properties resultTypes
      (operands.attach.map fun operand => operand.val.constantValue rewriter.ctx.raw
        (hoper operand.val operand.property))
    | return ⟨rewriter, none, by grind, by grind⟩
  rlet true := decide (decision.size = resultTypes.size) | failure
  have hdecisionSize : decision.size = resultTypes.size := by grind
  rlet some plan := decision.zipIdx.attach.mapM fun ⟨(foldResult, index), hmem⟩ =>
      have hindex : index < resultTypes.size := by
        have h := Array.snd_lt_of_mem_zipIdx hmem
        grind
      match foldResult with
      | .useOperand j =>
        if hj : j < operands.size then
          some (Sum.inl (⟨operands[j], hoper _ (Array.getElem_mem hj)⟩ :
            {v : ValuePtr // v.InBounds rewriter.ctx.raw}) :
            {v : ValuePtr // v.InBounds rewriter.ctx.raw} ⊕ Materialized OpCode)
        else none
      | .useConstant value =>
        (Sum.inr ·) <$> opType.materializeConstant value (resultTypes[index]'hindex)
    | return ⟨rewriter, none, by grind, by grind⟩
  have hplanSize : plan.size = resultTypes.size := by
    have h := Array.size_eq_of_mapM_eq_some (l := decision.zipIdx.attach) (res := plan) (by assumption)
    simp only [Array.size_attach, Array.size_zipIdx] at h
    omega
  let mut state : FoldState rewriter := ⟨rewriter, #[], by grind, by grind⟩
  for ⟨(step, index), hmem⟩ in plan.zipIdx.attach do
    have hindex : index < resultTypes.size := by
      have h := Array.snd_lt_of_mem_zipIdx hmem
      omega
    match step with
    | .inl operand =>
      have hoperand : operand.val.InBounds state.rewriter.ctx.raw := by
        have h := state.preserves (.value operand.val) (by simpa using operand.property)
        simpa using h
      state := { state with values := state.values.push operand.val, valuesIn := by grind [state.valuesIn] }
    | .inr ⟨constOpType, constProperties⟩ =>
      have hip' : insertionPoint.InBounds state.rewriter.ctx.raw := by
        cases insertionPoint with
        | before op =>
          have h := state.preserves (.operation op) (by simpa using hip)
          simpa using h
        | atEnd block =>
          have h := state.preserves (.block block) (by simpa using hip)
          simpa using h
      rlet! (newRewriter, constantOp) ← state.rewriter.createOp constOpType #[(resultTypes[index]'hindex)]
        #[] #[] #[] constProperties (some insertionPoint) (by grind) (by grind) (by grind) (by grind)
      have hmono : ∀ ptr : GenericPtr, ptr.InBounds state.rewriter.ctx.raw →
          ptr.InBounds newRewriter.ctx.raw := by grind
      state := ⟨newRewriter, state.values.push (constantOp.getResult 0),
        fun ptr h => hmono ptr (state.preserves ptr h), by
          intro value hmem
          rcases Array.mem_push.mp hmem with hmem | rfl
          · have h := hmono (.value value) (by simpa using state.valuesIn value hmem)
            simpa using h
          · grind⟩
  return ⟨state.rewriter, some state.values, state.preserves, by grind [state.valuesIn]⟩

/--
Replace every result of a foldable operation with an operand or a materialized
constant, and erase it. Operations that do not fold, and constants that the
dialect declines to represent, leave the IR alone.
-/
def foldOperation (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  let operands := op.getOperands rewriter.ctx.raw opInBounds
  let opType := op.getOpType rewriter.ctx.raw opInBounds
  let resultTypes := op.getResultTypes rewriter.ctx.raw opInBounds
  let properties := op.getProperties rewriter.ctx.raw opType opInBounds (by grind)
  let folded ← rewriter.tryFold opType properties resultTypes operands (.before op) (by grind) (by grind)
  match hresults : folded.results with
  | none => return folded.rewriter
  | some replacements =>
    have hopNew : op.InBounds folded.rewriter.ctx.raw := by
      have h := folded.preserves (.operation op) (by simpa using opInBounds)
      simpa using h
    if hsize : replacements.size = op.getNumResults folded.rewriter.ctx.raw hopNew then
      let mut rw : {r : PatternRewriter OpCode // ∀ ptr : GenericPtr,
        ptr.InBounds r.ctx.raw ↔ ptr.InBounds folded.rewriter.ctx.raw} := ⟨folded.rewriter, by grind⟩
      for hi : i in 0...replacements.size do
        let replacement := replacements[i]
        have hreplacement := folded.resultsIn replacements hresults replacement (Array.getElem_mem (by grind))
        have hnew : replacement.InBounds rw.val.ctx.raw := by
          have h := (rw.property (.value replacement)).mpr (by simpa using hreplacement)
          simpa using h
        have holdBase : (ValuePtr.opResult (op.getResult i)).InBounds folded.rewriter.ctx.raw := by grind
        have hold : (ValuePtr.opResult (op.getResult i)).InBounds rw.val.ctx.raw := by
          have h := (rw.property (.value (.opResult (op.getResult i)))).mpr (by simpa using holdBase)
          simpa using h
        if hne : (op.getResult i : ValuePtr) ≠ replacement then
          rw := ⟨rw.val.replaceValue (op.getResult i) replacement hne hold hnew,
            fun ptr => (PatternRewriter.replaceValue_inBounds (ptr := ptr)).trans (rw.property ptr)⟩
        else failure
      have hop' : op.InBounds rw.val.ctx.raw := by
        have h := (rw.property (.operation op)).mpr (by simpa using hopNew)
        simpa using h
      rw.val.tryEraseOp op hop'
    else failure

/--
Create an operation, but only if the supplied operands don't allow it to fold.
-/
def PatternRewriter.createOrFold (rewriter : PatternRewriter OpCode) (opType : OpCode)
    (resultTypes : Array TypeAttr) (operands : Array ValuePtr)
    (blockOperands : Array BlockPtr) (regions : Array RegionPtr)
    (properties : propertiesOf opType) (insertionPoint : InsertPoint)
    (hoper : ∀ value ∈ operands, value.InBounds rewriter.ctx.raw := by grind)
    (hblocks : ∀ block ∈ blockOperands, block.InBounds rewriter.ctx.raw := by grind)
    (hregions : ∀ region ∈ regions, region.InBounds rewriter.ctx.raw := by grind)
    (hip : insertionPoint.InBounds rewriter.ctx.raw := by grind) :
    Option (PatternRewriter.ValuesResult rewriter resultTypes.size) := do
  let folded ← rewriter.tryFold opType properties resultTypes operands insertionPoint hoper hip
  match hresults : folded.results with
  | some results =>
    if hsize : results.size = resultTypes.size then
      return { rewriter := folded.rewriter, values := results,
               preserves := folded.preserves, valuesIn := by grind [folded.resultsIn], size := hsize }
    else failure
  | none =>
    have hoper' : ∀ value ∈ operands, value.InBounds folded.rewriter.ctx.raw := by
      intro value hmem
      have h := folded.preserves (.value value) (by simpa using hoper value hmem)
      simpa using h
    have hblocks' : ∀ block ∈ blockOperands, block.InBounds folded.rewriter.ctx.raw := by
      intro block hmem
      have h := folded.preserves (.block block) (by simpa using hblocks block hmem)
      simpa using h
    have hregions' : ∀ region ∈ regions, region.InBounds folded.rewriter.ctx.raw := by
      intro region hmem
      have h := folded.preserves (.region region) (by simpa using hregions region hmem)
      simpa using h
    have hip' : insertionPoint.InBounds folded.rewriter.ctx.raw := by
      cases insertionPoint with
      | before op =>
        have h := folded.preserves (.operation op) (by simpa using hip)
        simpa using h
      | atEnd block =>
        have h := folded.preserves (.block block) (by simpa using hip)
        simpa using h
    rlet! (rewriter, op) ← folded.rewriter.createOp opType resultTypes operands blockOperands regions
      properties (some insertionPoint) hoper' hblocks' hregions' (by grind)
    return { rewriter, values := op.getResults rewriter.ctx.raw (by grind),
             preserves := by
               intro ptr hptr
               have h := folded.preserves ptr hptr
               grind }

end Veir
