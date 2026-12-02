module

public import Veir.IR.Basic
public import Veir.IR.OpInfo

/-!
# SideEffectInterfaces

This file provides support for querying the side effects of operations.

Also see:
https://mlir.llvm.org/docs/Rationale/SideEffectsAndSpeculation/
https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Interfaces/SideEffectInterfaces.td
-/

namespace Veir

public section

/--
  What memory effects may this operation have?

  NOTE: An operation with no memory effects is not necessarily speculatable: it
        may still have undefined behavior or fail to terminate. MLIR models
        these properties separately with `ConditionallySpeculatable`; Veir does
        not support this interface yet.

  TODO: recursively walk regions to get a less conservative answer
-/
def OperationPtr.getEffects {OpInfo : Type} [HasOpInfo OpInfo]
    (op : OperationPtr) (ctx : IRContext OpInfo) (hop : op.InBounds ctx := by grind) : MemoryEffects :=
  if op.getNumRegions ctx hop != 0 then .unknown else
  let opType := op.getOpType ctx hop
  HasOpInfo.getEffects opType (op.getProperties ctx opType hop)

/--
  Whether this operation is known to have no memory effects. This
  does not imply that the operation is safe to speculate: it may still
  affect control flow or trigger immediate undefined behavior.
-/
def OperationPtr.isMemoryIndependent {OpInfo : Type} [HasOpInfo OpInfo]
    (op : OperationPtr) (ctx : IRContext OpInfo) (hop : op.InBounds ctx := by grind) : Bool :=
  op.getEffects ctx hop == .none

end

end Veir
