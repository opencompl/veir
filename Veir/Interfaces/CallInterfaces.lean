module

public import Veir.Interfaces.SymbolInterfaces
public import Veir.IR.SymbolRef

namespace Veir

variable {OpCode : Type} [HasOpInfo OpCode]

public section

/-- A certified call-like operation. -/
structure CallOp (ctx : IRContext OpCode) (op : OperationPtr) where
  inBounds : op.InBounds ctx
  callOpInterface : CallOpInterface (propertiesOf (op.getOpType ctx inBounds))
  callOpInterface?_eq : HasOpInfo.callOpInterface? (op.getOpType ctx inBounds) = some callOpInterface

namespace CallOp

/-- The call view, if this opcode implements the interface. -/
@[inline]
def of? (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (CallOp ctx op) :=
  match h : HasOpInfo.callOpInterface? (op.getOpType ctx hop) with
  | some interface => some ⟨hop, interface, h⟩
  | none => none

variable {ctx : IRContext OpCode} {op : OperationPtr}

/-- Instantiate the parametric interface on certified operands. -/
private def operands (callOp : CallOp ctx op) (hctx : ctx.FieldsInBounds) :
    Array {value : ValuePtr // value.InBounds ctx} :=
  (op.getOperands ctx callOp.inBounds).attach.map fun value =>
    ⟨value.val, OperationPtr.getOperands_inBounds hctx callOp.inBounds value.property⟩

/-- The callee, retaining a certificate when it is an SSA operand. -/
def getCallableForCallee? (callOp : CallOp ctx op) (hctx : ctx.FieldsInBounds := by grind) :
    Option (CallInterfaceCallable {value : ValuePtr // value.InBounds ctx}) :=
  let props := op.getProperties ctx (op.getOpType ctx callOp.inBounds) callOp.inBounds
  callOp.callOpInterface.getCallableForCallee? props (callOp.operands hctx)

/-- The certified operands passed to the callee. -/
def getArgOperands (callOp : CallOp ctx op) (hctx : ctx.FieldsInBounds := by grind) :
    Array {value : ValuePtr // value.InBounds ctx} :=
  let props := op.getProperties ctx (op.getOpType ctx callOp.inBounds) callOp.inBounds
  callOp.callOpInterface.getArgOperands props (callOp.operands hctx)

/-- The certified operation defining the callee. -/
def resolveCallable? (callOp : CallOp ctx op) (hop : op.InBounds ctx := callOp.inBounds)
    (hctx : ctx.FieldsInBounds := by grind) :
    Option {target : OperationPtr // target.InBounds ctx} := do
  match ← callOp.getCallableForCallee? hctx with
  | .symbol ref => op.lookupNearestSymbolFrom? ctx ⟨← ref.getName?⟩ hop hctx
  | .value value =>
    match hvalue : value.val with
    | .opResult result => return ⟨result.op, by have h := value.property; grind⟩
    | .blockArgument _ => none

end CallOp

end

end Veir
