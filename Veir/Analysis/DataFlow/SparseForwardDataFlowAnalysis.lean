module

public import Veir.Analysis.DataFlow.SparseFact
public import Veir.Interfaces.ControlFlowInterfaces
public import Veir.Analysis.DataFlow.DeadCodeAnalysis

public section

namespace Veir
namespace SparseForwardDataFlowAnalysis

variable {kind : FactKind} {Domain : Type} {bounds : LatticeAnchor → Prop}
variable [Bot Domain] [Join Domain] [DecidableEq Domain]

/-- Sparse transfer hooks receive the operation's erased allocation certificate. -/
abbrev TransferFn (Domain : Type) :=
  (op : OperationPtr) → Array Domain → (ctx : WfIRContext OpCode) → op.InBounds ctx.raw → Array Domain

/-- Entry hooks receive a certified SSA value. -/
abbrev EntryStateFn (Domain : Type) :=
  (value : ValuePtr) → (ctx : WfIRContext OpCode) → value.InBounds ctx.raw → Domain

/-- Join a value fact and schedule its certified dependents when it changes. -/
def joinAndPropagate (kind : FactKind) [spec : SparseFactSpec kind Domain]
    (target : ValuePtr) (incoming : SparsePayload Domain spec.Metadata)
    (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw) (htarget : target.InBounds irCtx.raw) :
    DataFlowContext bounds := Id.run do
  if incoming.latticeElement = ⊥ then return dfCtx
  let oldState := match dfCtx.getFact? kind (.ValuePtr target) with
    | some state => SparseFact.getPayload state
    | none => SparseFact.mkPayload ⊥
  let newValue := oldState.latticeElement ⊔ incoming.latticeElement
  if newValue = oldState.latticeElement then return dfCtx
  let newMetadata := if newValue = incoming.latticeElement then incoming.metadata else default
  let newState := SparseFact.mkPayload newValue newMetadata
  return dfCtx.modifyFactAndPropagate kind (.ValuePtr target)
    (fun fact => (SparseFact.setPayload fact newState, true)) irCtx hbounds ((hbounds _).mpr htarget)

/-- Without liveness analysis, conservatively regard all blocks as live. -/
private def isBlockLive (block : BlockPtr) (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode) (hblock : block.InBounds irCtx.raw) : Bool :=
  if !dfCtx.hasAnalysis .deadCode then true else
    let point := InsertPoint.atStart block irCtx.raw hblock
    match dfCtx.getFact? .liveness (.InsertPoint point) with
    | some fact => fact.live
    | none => false

private def isEdgeLive (edge : CFGEdge) (dfCtx : DataFlowContext bounds) : Bool :=
  if !dfCtx.hasAnalysis .deadCode then true else
    match dfCtx.getFact? .liveness (.CFGEdge edge) with
    | some fact => fact.live
    | none => false

private def subscribeToBlockLiveness (analysisKind : AnalysisKind) (block : BlockPtr)
    (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw) (hblock : block.InBounds irCtx.raw) :
    DataFlowContext bounds :=
  if !dfCtx.hasAnalysis .deadCode then dfCtx else
    let point := InsertPoint.atStart block irCtx.raw hblock
    dfCtx.modifyFact .liveness (.InsertPoint point) (fun fact => fact.subscribe analysisKind)
      ((hbounds _).mpr (by grind))

private def subscribeToEdgeLiveness (analysisKind : AnalysisKind) (edge : CFGEdge)
    (dfCtx : DataFlowContext bounds) (hedge : bounds (.CFGEdge edge)) : DataFlowContext bounds :=
  if !dfCtx.hasAnalysis .deadCode then dfCtx else
    dfCtx.modifyFact .liveness (.CFGEdge edge) (fun fact => fact.subscribe analysisKind) hedge

/-- Apply the analysis's conservative entry state to every certified argument. -/
private def joinEntryArguments (kind : FactKind) [SparseFactSpec kind Domain]
    (entryState : EntryStateFn Domain) (block : BlockPtr) (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode) (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw)
    (hblock : block.InBounds irCtx.raw) : DataFlowContext bounds := Id.run do
  let mut dfCtx := dfCtx
  for argument in block.argumentPtrs irCtx.raw hblock do
    let incoming := SparseFact.mkPayload (entryState argument.val irCtx argument.property)
    dfCtx := joinAndPropagate kind argument.val incoming dfCtx irCtx hbounds argument.property
  return dfCtx

/-- Propagate predecessor operands to non-entry block arguments. -/
private def visitBlock (kind : FactKind) [SparseFactSpec kind Domain] (analysisKind : AnalysisKind)
    (entryState : EntryStateFn Domain) (block : BlockPtr) (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode) (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw)
    (hblock : block.InBounds irCtx.raw) : DataFlowContext bounds := Id.run do
  if block.getNumArguments irCtx.raw hblock = 0 then return dfCtx
  if !isBlockLive block dfCtx irCtx hblock then return dfCtx
  rlet some parentRegion := block.getParent irCtx.raw hblock | return dfCtx
  have hregion : parentRegion.InBounds irCtx.raw := by grind
  if parentRegion.getFirstBlock irCtx.raw hregion = some block then
    return joinEntryArguments kind entryState block dfCtx irCtx hbounds hblock
  let mut dfCtx := dfCtx
  let mut nextUse : {ptr : Option BlockOperandPtr // ptr.maybe BlockOperandPtr.InBounds irCtx.raw} :=
    ⟨block.getFirstUse irCtx.raw hblock, by grind⟩
  while hu : nextUse.val.isSome do
    let predUse := nextUse.val.get hu
    have huse : predUse.InBounds irCtx.raw := by grind
    nextUse := ⟨predUse.getNextUse irCtx.raw huse, by grind⟩
    -- In a well-formed context an operand's owner is its containing operation.
    let predecessorOp := predUse.op
    have hpred : predecessorOp.InBounds irCtx.raw := by grind
    have hindex : predUse.index < predecessorOp.getNumSuccessors irCtx.raw hpred := by
      grind [BlockOperandPtr.inBounds_def]
    if (predecessorOp.getParent irCtx.raw hpred).isNone then continue
    let edge : CFGEdge := { terminator := predecessorOp, successorIndex := predUse.index }
    have hedge : bounds (.CFGEdge edge) := (hbounds _).mpr ⟨hpred, hindex⟩
    dfCtx := subscribeToEdgeLiveness analysisKind edge dfCtx hedge
    if !isEdgeLive edge dfCtx then continue
    if !(predecessorOp.getOpType irCtx.raw hpred).isTerminator then
      return joinEntryArguments kind entryState block dfCtx irCtx hbounds hblock
    rlet some successorOperands :=
        BranchOpInterface.getSuccessorOperands? predecessorOp predUse.index irCtx.raw hpred
      | return joinEntryArguments kind entryState block dfCtx irCtx hbounds hblock
    for (argument, i) in (block.argumentPtrs irCtx.raw hblock).zipIdx do
      match hforward : successorOperands.forwardedOperands[i]? with
      | some operand =>
        have hv : operand.InBounds irCtx.raw := by
          apply BranchOpInterface.getSuccessorOperands?_inBounds (by assumption)
          grind [Array.mem_of_getElem?]
        let dependentPoint := InsertPoint.atStart block irCtx.raw hblock
        let workItem : WorkItem := (dependentPoint, analysisKind)
        have hdependent : bounds (.InsertPoint dependentPoint) := (hbounds _).mpr (by grind)
        dfCtx := dfCtx.modifyFact kind (.ValuePtr operand) (fun fact => fact.addDependentOnce workItem)
          ((hbounds _).mpr hv) (by intro fact hfact; exact Fact.dependentsIn_addDependentOnce hfact hdependent)
        let incoming := match dfCtx.getFact? kind (.ValuePtr operand) with
          | some state => SparseFact.getPayload state
          | none => SparseFact.mkPayload ⊥
        dfCtx := joinAndPropagate kind argument.val incoming dfCtx irCtx hbounds argument.property
      | none =>
        let incoming := SparseFact.mkPayload (entryState argument.val irCtx argument.property)
        dfCtx := joinAndPropagate kind argument.val incoming dfCtx irCtx hbounds argument.property
  return dfCtx

/-- Subscribe an analysis to a certified operand fact. -/
def subscribeToOperand (kind : FactKind) [SparseFactSpec kind Domain] (analysisKind : AnalysisKind)
    (operand : ValuePtr) (dfCtx : DataFlowContext bounds) (hoperand : bounds (.ValuePtr operand)) :
    DataFlowContext bounds :=
  dfCtx.modifyFact kind (.ValuePtr operand) (fun fact => fact.subscribe analysisKind) hoperand

/-- Apply a transfer hook and join its updates into certified operation results. -/
def visitOperation (kind : FactKind) [spec : SparseFactSpec kind Domain] (analysisKind : AnalysisKind)
    (transfer : TransferFn Domain) (op : OperationPtr) (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode) (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw)
    (hop : op.InBounds irCtx.raw) : DataFlowContext bounds := Id.run do
  if op.getNumResults irCtx.raw hop = 0 then return dfCtx
  match hparent : op.getParent irCtx.raw hop with
  | some parent =>
    have hp : parent.InBounds irCtx.raw := by grind
    if !isBlockLive parent dfCtx irCtx hp then return dfCtx
  | none => pure ()
  let mut dfCtx := dfCtx
  for operand in (op.getOperands irCtx.raw hop).attach do
    have hv := OperationPtr.getOperands_inBounds irCtx.wellFormed.inBounds hop operand.property
    dfCtx := subscribeToOperand kind analysisKind operand.val dfCtx ((hbounds _).mpr hv)
  let operands := (op.getOperands irCtx.raw hop).map fun operand => SparseFact.getElement kind operand dfCtx
  let resultUpdates := transfer op operands irCtx hop
  let opType := op.getOpType irCtx.raw hop
  for (result, latticeElement) in (op.getResults irCtx.raw hop).attach.zip resultUpdates do
    have hv := OperationPtr.getResults_mem_inBounds hop result.val result.property
    let incoming := SparseFact.mkPayload latticeElement (SparseFactSpec.metadataOfResult opType latticeElement)
    dfCtx := joinAndPropagate kind result.val incoming dfCtx irCtx hbounds hv
  return dfCtx

/-- Initialize original operations and blocks in traversal order. -/
partial def initializeRecursively (kind : FactKind) [SparseFactSpec kind Domain]
    (analysisKind : AnalysisKind) (entryState : EntryStateFn Domain) (transfer : TransferFn Domain)
    (op : OperationPtr) (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw) (hop : op.InBounds irCtx.raw) :
    DataFlowContext bounds := Id.run do
  let mut dfCtx := visitOperation kind analysisKind transfer op dfCtx irCtx hbounds hop
  for region in (op.getRegions irCtx.raw hop).attach do
    have hr := OperationPtr.getRegions_inBounds irCtx.wellFormed.inBounds hop region.property
    let mut nextBlock : {ptr : Option BlockPtr // ptr.maybe BlockPtr.InBounds irCtx.raw} :=
      ⟨region.val.getFirstBlock irCtx.raw hr, by grind⟩
    while hb : nextBlock.val.isSome do
      let block := nextBlock.val.get hb
      have hblock : block.InBounds irCtx.raw := by grind
      dfCtx := subscribeToBlockLiveness analysisKind block dfCtx irCtx hbounds hblock
      dfCtx := visitBlock kind analysisKind entryState block dfCtx irCtx hbounds hblock
      let mut nextOp : {ptr : Option OperationPtr // ptr.maybe OperationPtr.InBounds irCtx.raw} :=
        ⟨block.getFirstOp irCtx.raw hblock, by grind⟩
      while ho : nextOp.val.isSome do
        let nested := nextOp.val.get ho
        have hnested : nested.InBounds irCtx.raw := by grind
        dfCtx := initializeRecursively kind analysisKind entryState transfer nested dfCtx irCtx hbounds hnested
        nextOp := ⟨nested.getNextOp irCtx.raw hnested, by grind⟩
      nextBlock := ⟨block.getNextBlock irCtx.raw hblock, by grind⟩
  return dfCtx

private def init (kind : FactKind) [SparseFactSpec kind Domain] (analysisKind : AnalysisKind)
    (entryState : EntryStateFn Domain) (transfer : TransferFn Domain) (top : OperationPtr)
    (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw) (htop : top.InBounds irCtx.raw) :
    DataFlowContext bounds := Id.run do
  let mut dfCtx := dfCtx
  for region in (top.getRegions irCtx.raw htop).attach do
    have hr := OperationPtr.getRegions_inBounds irCtx.wellFormed.inBounds htop region.property
    match hfirst : region.val.getFirstBlock irCtx.raw hr with
    | none => pure ()
    | some block =>
      have hb : block.InBounds irCtx.raw := by grind
      dfCtx := joinEntryArguments kind entryState block dfCtx irCtx hbounds hb
  return initializeRecursively kind analysisKind entryState transfer top dfCtx irCtx hbounds htop

private def visit (kind : FactKind) [SparseFactSpec kind Domain] (analysisKind : AnalysisKind)
    (entryState : EntryStateFn Domain) (transfer : TransferFn Domain) (point : InsertPoint)
    (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw) (hpoint : point.InBounds irCtx.raw) :
    DataFlowContext bounds :=
  match hprev : point.prev irCtx.raw hpoint with
  | some op => visitOperation kind analysisKind transfer op dfCtx irCtx hbounds (by grind)
  | none =>
    match hblock : point.block irCtx.raw hpoint with
    | some block => visitBlock kind analysisKind entryState block dfCtx irCtx hbounds (by grind)
    | none => dfCtx

/-- Construct a sparse forward analysis, defaulting conservative entry states to top. -/
def new (kind : FactKind) [SparseFactSpec kind Domain] [Top Domain] (analysisKind : AnalysisKind)
    (transfer : TransferFn Domain) (entryState : EntryStateFn Domain := fun _ _ _ => ⊤) : DataFlowAnalysis :=
  { kind := analysisKind
    init := init kind analysisKind entryState transfer
    visit := visit kind analysisKind entryState transfer }

end SparseForwardDataFlowAnalysis
end Veir
