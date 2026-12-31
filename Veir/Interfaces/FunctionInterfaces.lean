module

public import Veir.Interfaces.FunctionInterfaces.Basic
public import Veir.Rewriter.WfRewriter.Basic

namespace Veir

variable {OpCode : Type} [HasOpInfo OpCode]

public section

namespace FunctionOp

variable {op : OperationPtr}

/-!
## Type Attribute Handling
-/

/-- Sets the function type to the given input/output type lists. -/
def setFunctionType (wfCtx : WfIRContext OpCode) (funcOp : FunctionOp wfCtx.raw op)
    (inputs outputs : Array Attribute)
    (opInBounds : op.InBounds wfCtx.raw := by grind) : WfIRContext OpCode :=
  let opType := op.getOpType! wfCtx.raw
  let props := op.getProperties! wfCtx.raw opType
  let newProps := funcOp.functionInterface.setFunctionType props { inputs, outputs }
  WfRewriter.setProperties wfCtx op opType newProps opInBounds

/-- Sets the function type to the given input/output type lists, panicking if the op
    is out of bounds. -/
def setFunctionType! (wfCtx : WfIRContext OpCode) (funcOp : FunctionOp wfCtx.raw op)
    (inputs outputs : Array Attribute) : WfIRContext OpCode :=
  if opInBounds : op.InBounds wfCtx.raw then
    setFunctionType wfCtx funcOp inputs outputs opInBounds
  else
    panic "FunctionOp.setFunctionType! failed: operation is out of bounds"

end FunctionOp

end

end Veir
