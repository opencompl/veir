module

public import Veir.Analysis.DataFlowFramework
import Veir.Analysis.DataFlow.SparseFact
import Veir.Analysis.DataFlow.Printer
import Veir.Interfaces.ConstantLikeInterfaces
import Veir.Interfaces.ControlFlowInterfaces

public section

namespace Veir

variable {bounds : LatticeAnchor → Prop}

namespace LivenessFact

def mkDefault : LivenessFact :=
  { payload := { latticeElement := .dead } }

def propagate (state : LivenessFact) (anchor : LatticeAnchor)
    (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw) (hanchor : bounds anchor)
    (hdeps : Fact.DependentsIn (fun point => bounds (.InsertPoint point)) state) :
    DataFlowContext bounds := Id.run do
  let mut dfCtx := { dfCtx with workList := state.enqueueDependents dfCtx.workList hdeps }
  have hanchorIR := (hbounds anchor).mp hanchor
  match hkind : anchor with
  | .InsertPoint point =>
    have hp : point.InBounds irCtx.raw := by simpa [hkind, LatticeAnchor.InBounds] using hanchorIR
    if point.prev irCtx.raw hp ≠ none then
      panic! "Dead code propagate called on non block start insertion point"
    for analysisKind in state.subscribers do
      dfCtx := dfCtx.enqueue (point, analysisKind) ((hbounds _).mpr hp)
    rlet some block := point.block irCtx.raw hp
      | panic! "Dead Code propagate: block start insertion point without block"
    have hb : block.InBounds irCtx.raw := by grind
    for analysisKind in state.subscribers do
      let mut next : {op : Option OperationPtr // op.maybe OperationPtr.InBounds irCtx.raw} :=
        ⟨block.getFirstOp irCtx.raw hb, by grind⟩
      while hn : next.val.isSome do
        let op := next.val.get hn
        have hop : op.InBounds irCtx.raw := by grind
        rlet some after := InsertPoint.after? op irCtx.raw hop
          | panic! "Dead Code propagate: block operation without insertion point"
        dfCtx := dfCtx.enqueue (after, analysisKind) ((hbounds _).mpr (by grind))
        next := ⟨op.getNextOp irCtx.raw hop, by grind⟩
  | .CFGEdge edge =>
    have hedge : ∃ hop : edge.terminator.InBounds irCtx.raw,
        edge.successorIndex < edge.terminator.getNumSuccessors irCtx.raw hop := by
      simpa [hkind, LatticeAnchor.InBounds] using hanchorIR
    have hop : edge.terminator.InBounds irCtx.raw := by
      rcases hedge with ⟨hop, _⟩
      exact hop
    have hi : edge.successorIndex < edge.terminator.getNumSuccessors irCtx.raw hop := by
      rcases hedge with ⟨_, hi⟩
      exact hi
    let target := edge.terminator.getSuccessor irCtx.raw edge.successorIndex hop hi
    have ht : target.InBounds irCtx.raw :=
      OperationPtr.getSuccessors_inBounds (by grind) hop
        (OperationPtr.getSuccessors.mem_getSuccessor hop hi)
    let point := InsertPoint.atStart target irCtx.raw ht
    for analysisKind in state.subscribers do
      dfCtx := dfCtx.enqueue (point, analysisKind) ((hbounds _).mpr (by grind))
  | _ => pure ()
  return dfCtx

instance : FactSpec .liveness where
  mkDefault := LivenessFact.mkDefault
  propagate := LivenessFact.propagate

end LivenessFact

namespace DeadCodeAnalysis

variable [FactSpec .liveness]

def kind : AnalysisKind := .deadCode

/-- Mark a certified CFG edge and its destination block entry live. -/
def markEdgeLive (terminator : OperationPtr) (successorIndex : Nat)
    (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw) (hop : terminator.InBounds irCtx.raw)
    (hi : successorIndex < terminator.getNumSuccessors irCtx.raw hop) : DataFlowContext bounds := Id.run do
  let dst := terminator.getSuccessor irCtx.raw successorIndex hop hi
  have hdst : dst.InBounds irCtx.raw :=
    OperationPtr.getSuccessors_inBounds (by grind) hop
      (OperationPtr.getSuccessors.mem_getSuccessor hop hi)
  let point := InsertPoint.atStart dst irCtx.raw hdst
  have hpoint : bounds (.InsertPoint point) := (hbounds _).mpr (by grind)
  let dfCtx := dfCtx.modifyFactAndPropagate .liveness (.InsertPoint point)
    (fun fact => (fact.setToLive, !fact.live)) irCtx hbounds hpoint
  let edge : CFGEdge := { terminator, successorIndex }
  have hedge : bounds (.CFGEdge edge) := (hbounds _).mpr ⟨hop, hi⟩
  return dfCtx.modifyFactAndPropagate .liveness (.CFGEdge edge)
    (fun fact => (fact.setToLive, !fact.live)) irCtx hbounds hedge

/-- Mark the entry blocks of the certified operation's regions live. -/
def markEntryBlocksLive (op : OperationPtr) (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode) (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw)
    (hop : op.InBounds irCtx.raw) : DataFlowContext bounds := Id.run do
  let mut dfCtx := dfCtx
  for region in (op.getRegions irCtx.raw hop).attach do
    have hr := OperationPtr.getRegions_inBounds irCtx.wellFormed.inBounds hop region.property
    match hfirst : region.val.getFirstBlock irCtx.raw hr with
    | none => pure ()
    | some block =>
      have hb : block.InBounds irCtx.raw := by grind
      let point := InsertPoint.atStart block irCtx.raw hb
      dfCtx := dfCtx.modifyFactAndPropagate .liveness (.InsertPoint point)
        (fun fact => (fact.setToLive, !fact.live)) irCtx hbounds ((hbounds _).mpr (by grind))
  return dfCtx

/-- Read constant operands, subscribing to sparse facts when that analysis is registered. -/
private def getOperandValues (op : OperationPtr) (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode) (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw)
    (hop : op.InBounds irCtx.raw) :
    DataFlowContext bounds × Option (Array (Option RuntimeValue)) := Id.run do
  let mut dfCtx := dfCtx
  let mut operands : Array (Option RuntimeValue) := #[]
  for certified in (op.getOperands irCtx.raw hop).attach do
    let operand := certified.val
    have hoperand := OperationPtr.getOperands_inBounds irCtx.wellFormed.inBounds hop certified.property
    match operand.constantValue irCtx.raw hoperand with
    | some literal => operands := operands.push (some literal)
    | none =>
      if !dfCtx.hasAnalysis .sparseConstantPropagation then
        operands := operands.push none
      else
        dfCtx := dfCtx.modifyFact .sparseConstant (.ValuePtr operand)
          (fun fact => fact.subscribe kind) ((hbounds _).mpr hoperand)
        match SparseFact.getElement .sparseConstant operand dfCtx with
        | .bottom => return (dfCtx, none)
        | .top => operands := operands.push none
        | .constant value => operands := operands.push (some value)
  return (dfCtx, some operands)

/-- Select a known successor or conservatively mark every successor live. -/
def visitBranchOperation (branch : OperationPtr) (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode) (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw)
    (hop : branch.InBounds irCtx.raw) : DataFlowContext bounds := Id.run do
  let (dfCtx, operands?) := getOperandValues branch dfCtx irCtx hbounds hop
  let some operands := operands? | return dfCtx
  match hselected : BranchOpInterface.getSuccessorIndexForOperands? branch operands irCtx.raw hop with
  | some index =>
    return markEdgeLive branch index dfCtx irCtx hbounds hop
      (BranchOpInterface.getSuccessorIndexForOperands?_lt hselected)
  | none =>
    let mut dfCtx := dfCtx
    for hi : index in [0:branch.getNumSuccessors irCtx.raw hop] do
      dfCtx := markEdgeLive branch index dfCtx irCtx hbounds hop hi.2.1
    return dfCtx

private def visitOp (op : OperationPtr) (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode) (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw)
    (hop : op.InBounds irCtx.raw) : DataFlowContext bounds := Id.run do
  match hparent : op.getParent irCtx.raw hop with
  | some parent =>
    have hp : parent.InBounds irCtx.raw := by grind
    let point := InsertPoint.atStart parent irCtx.raw hp
    match dfCtx.getFact? .liveness (.InsertPoint point) with
    | some fact => if !fact.live then return dfCtx
    | none => return dfCtx
  | none => pure ()
  let mut dfCtx := dfCtx
  if op.getNumRegions irCtx.raw hop ≠ 0 then
    dfCtx := markEntryBlocksLive op dfCtx irCtx hbounds hop
  if op.getNumSuccessors irCtx.raw hop ≠ 0 && (op.getParent irCtx.raw hop).isSome then
    if op.isBranchLike irCtx.raw hop then
      dfCtx := visitBranchOperation op dfCtx irCtx hbounds hop
    else
      for hi : index in [0:op.getNumSuccessors irCtx.raw hop] do
        dfCtx := markEdgeLive op index dfCtx irCtx hbounds hop hi.2.1
  return dfCtx

def visit (point : InsertPoint) (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw) (hpoint : point.InBounds irCtx.raw) :
    DataFlowContext bounds := Id.run do
  match hprev : point.prev irCtx.raw hpoint with
  | none => return dfCtx
  | some op => return visitOp op dfCtx irCtx hbounds (by grind)

/-- Initialize every original nested operation using certificates from the parent links. -/
partial def initializeRecursively (op : OperationPtr) (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode) (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw)
    (hop : op.InBounds irCtx.raw) : DataFlowContext bounds := Id.run do
  let mut dfCtx := dfCtx
  if op.getNumRegions irCtx.raw hop ≠ 0 || op.getNumSuccessors irCtx.raw hop ≠ 0 then
    match hparent : op.getParent irCtx.raw hop with
    | none => pure ()
    | some parent =>
      have hp : parent.InBounds irCtx.raw := by grind
      let point := InsertPoint.atStart parent irCtx.raw hp
      dfCtx := dfCtx.modifyFact .liveness (.InsertPoint point)
        (fun fact => fact.subscribe kind) ((hbounds _).mpr (by grind))
    dfCtx := visitOp op dfCtx irCtx hbounds hop
  for region in (op.getRegions irCtx.raw hop).attach do
    have hr := OperationPtr.getRegions_inBounds irCtx.wellFormed.inBounds hop region.property
    let mut nextBlock : {ptr : Option BlockPtr // ptr.maybe BlockPtr.InBounds irCtx.raw} :=
      ⟨region.val.getFirstBlock irCtx.raw hr, by grind⟩
    while hb : nextBlock.val.isSome do
      let block := nextBlock.val.get hb
      have hblock : block.InBounds irCtx.raw := by grind
      let mut nextOp : {ptr : Option OperationPtr // ptr.maybe OperationPtr.InBounds irCtx.raw} :=
        ⟨block.getFirstOp irCtx.raw hblock, by grind⟩
      while ho : nextOp.val.isSome do
        let nested := nextOp.val.get ho
        have hnested : nested.InBounds irCtx.raw := by grind
        dfCtx := initializeRecursively nested dfCtx irCtx hbounds hnested
        nextOp := ⟨nested.getNextOp irCtx.raw hnested, by grind⟩
      nextBlock := ⟨block.getNextBlock irCtx.raw hblock, by grind⟩
  return dfCtx

def init (top : OperationPtr) (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw) (htop : top.InBounds irCtx.raw) :
    DataFlowContext bounds :=
  initializeRecursively top (markEntryBlocksLive top dfCtx irCtx hbounds htop) irCtx hbounds htop

end DeadCodeAnalysis

private def printer : DataFlowPrinter :=
  { name := "liveness"
    format? := fun anchor dfCtx _ _ =>
      match anchor with
      | .InsertPoint _ | .CFGEdge _ =>
        some (toString (dfCtx.getOrMkFact .liveness anchor).latticeElement)
      | _ => none }

def DeadCodeAnalysis [FactSpec .liveness] : DataFlowAnalysis :=
  { kind := DeadCodeAnalysis.kind
    init := DeadCodeAnalysis.init
    visit := DeadCodeAnalysis.visit
    printer? := some printer }

end Veir
