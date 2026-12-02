module

public import Veir.IR.OpInfo

/-!
# ControlFlowInterfaces

This file provides support for querying which operands are forwarded to a successor,
mapping those operands to successor block arguments, and selecting a successor from
known constant operands.
-/

namespace Veir

public section

/-- Whether this operation implements the branch operation interface. -/
def OperationPtr.isBranchLike {OpInfo : Type} [HasOpInfo OpInfo]
    (op : OperationPtr) (raw : IRContext OpInfo) (hop : op.InBounds raw := by grind) : Bool :=
  (HasOpInfo.branchOpInterface? (op.getOpType raw hop)).isSome

namespace BranchOpInterface

/-- Return the index of the true or false successor of a conditional branch. -/
def getConditionalSuccessorIndex (condition : Bool) : Nat :=
  if condition then 0 else 1

/--
Return the operands in the successor segment of an operation whose fixed operands
precede one operand segment per successor.
-/
def getSegmentedSuccessorOperands?
    (fixedOperandCount : Nat) (segmentSizes : Array Int) (operands : Array ValuePtr)
    (successorIndex : Nat) : Option SuccessorOperands := do
  let segmentIndex := fixedOperandCount + successorIndex
  let forwardedCountRaw ← segmentSizes[segmentIndex]?
  let forwardedCount := forwardedCountRaw.toNat
  let forwardedStart := fixedOperandCount +
    (segmentSizes.extract fixedOperandCount segmentIndex).foldl
      (init := 0) fun acc value => acc + value.toNat
  some {
    forwardedOperands := operands.extract forwardedStart (forwardedStart + forwardedCount)
    beginOperandIndex := forwardedStart
  }

@[grind →]
theorem getSegmentedSuccessorOperands?_subset
    (h : getSegmentedSuccessorOperands? fixed segments operands index = some result) :
    ∀ value ∈ result.forwardedOperands, value ∈ operands := by
  unfold getSegmentedSuccessorOperands? at h
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

/--
  Return the operands passed to `successorIndex` of a branch operation.
-/
def getSuccessorOperands? {OpInfo : Type} [HasOpInfo OpInfo]
    (branchOp : OperationPtr) (successorIndex : Nat) (raw : IRContext OpInfo)
    (hop : branchOp.InBounds raw := by grind) : Option SuccessorOperands := do
  let opType := branchOp.getOpType raw hop
  let some interface := HasOpInfo.branchOpInterface? opType | none
  interface.getSuccessorOperandsImpl? (branchOp.getProperties raw opType hop)
    (branchOp.getOperands raw hop) successorIndex

@[grind →]
theorem getSuccessorOperands?_inBounds {OpInfo : Type} [HasOpInfo OpInfo]
    {ctx : WfIRContext OpInfo} {hop : op.InBounds ctx.raw}
    (h : getSuccessorOperands? op index ctx.raw hop = some result) :
    ∀ value ∈ result.forwardedOperands, value.InBounds ctx.raw := by
  unfold getSuccessorOperands? at h
  dsimp only at h
  split at h
  · rename_i interface hinterface
    intro value hmem
    apply OperationPtr.getOperands_inBounds (operation := op) (by grind) hop
    exact interface.successorOperands_subset _ _ _ _ h value hmem
  · contradiction

/-- Return the SSA value forwarded to a successor block argument. -/
def getSuccessorOperand? {OpInfo : Type} [HasOpInfo OpInfo]
    (branchOp : OperationPtr) (successorIndex blockArgumentIndex : Nat)
    (raw : IRContext OpInfo) (hop : branchOp.InBounds raw := by grind) : Option ValuePtr :=
  getSuccessorOperands? branchOp successorIndex raw hop >>= fun operands =>
    operands[blockArgumentIndex]?

/--
Return the index of the successor selected by the known constant operands of a
branch operation. An operand is `none` when its value is unknown. Returns `none`
when the operation is not a supported branch or a single successor cannot be
determined.
-/
def getSuccessorIndexForOperands? {OpInfo : Type} [HasOpInfo OpInfo]
    (branchOp : OperationPtr) (operands : Array (Option RuntimeValue))
    (raw : IRContext OpInfo) (hop : branchOp.InBounds raw := by grind) : Option Nat := do
  let opType := branchOp.getOpType raw hop
  let some interface := HasOpInfo.branchOpInterface? opType | none
  let index ← interface.getSuccessorIndexForOperandsImpl?
    (branchOp.getProperties raw opType hop) operands
  guard (index < branchOp.getNumSuccessors raw hop)
  return index

@[grind →]
theorem getSuccessorIndexForOperands?_lt {OpInfo : Type} [HasOpInfo OpInfo]
    {ctx : IRContext OpInfo} {op : OperationPtr} {operands : Array (Option RuntimeValue)}
    {hop : op.InBounds ctx} (h : getSuccessorIndexForOperands? op operands ctx hop = some index) :
    index < op.getNumSuccessors ctx hop := by
  unfold getSuccessorIndexForOperands? at h
  dsimp only at h
  split at h
  · simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, guard, failure] at h
    grind
  · contradiction

/--
Return the successor selected by the known constant operands of a branch operation.
An operand is `none` when its value is unknown. Returns `none` when the operation is
not a supported branch or a single successor cannot be determined.
-/
def getSuccessorForOperands? {OpInfo : Type} [HasOpInfo OpInfo]
    (branchOp : OperationPtr) (operands : Array (Option RuntimeValue))
    (raw : IRContext OpInfo) (hop : branchOp.InBounds raw := by grind) : Option BlockPtr := do
  let index ← getSuccessorIndexForOperands? branchOp operands raw hop
  (branchOp.getSuccessors raw hop)[index]?

end BranchOpInterface

end

end Veir
