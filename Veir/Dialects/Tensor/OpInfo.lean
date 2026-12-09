module

public import Veir.IR.OpInfo
public import Veir.Verifier.Basic
public import Veir.Interpreter.RuntimeValue.Tensor
public import Veir.Interpreter.Interp
meta import Veir.Meta.OpCode

namespace Veir

public section

@[opcodes]
inductive Tensor where
| empty
| extract
| insert
deriving Inhabited, Repr, Hashable, DecidableEq

@[expose, implicit_reducible, properties_of]
def Tensor.propertiesOf (_op : Tensor) : Type :=
  Unit

/-- Reject properties on `tensor` operations, none of which carry any. -/
def Tensor.fromAttrDict
    (op : Tensor) (attrDict : Std.HashMap ByteArray Attribute) :
    Except String (Tensor.propertiesOf op) :=
  expectNoProperties "tensor" attrDict

def Tensor.toAttrDict
    (op : Tensor) (_props : Tensor.propertiesOf op) :
    Std.HashMap ByteArray Attribute :=
  Std.HashMap.emptyWithCapacity 0

/-- All `tensor` operations are pure, as in MLIR. -/
@[get_effects]
def Tensor.getEffects
    (_op : Tensor) (_props : Tensor.propertiesOf _op) : MemoryEffects :=
  .none

def Tensor.isConstantLike (_op : Tensor) : Bool :=
  false

def Tensor.hasSSADominance (_op : Tensor) (_index : Nat) : Bool :=
  true

@[is_terminator]
def Tensor.isTerminator (_op : Tensor) : Bool :=
  false

#generate_dialect Tensor

instance : IsOpCode Tensor where
  fromName := Tensor.fromName
  name := Tensor.name
  propertiesOf := Tensor.propertiesOf
  fromAttrDict := Tensor.fromAttrDict
  toAttrDict := Tensor.toAttrDict

/-- Verify the local invariants of a `tensor` operation. -/
def Tensor.verifyLocalInvariants {OpInfo : Type} [IsOpCode OpInfo]
    [HasDialect OpInfo Tensor] (opType : Tensor) (op : OperationPtr)
    (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let instrName := String.fromUTF8! (Tensor.name opType)
  let operandType (i : Nat) := (op.getOperand! ctx.raw i).getType! ctx.raw
  let resultType (i : Nat) := (op.getResult i).getType! ctx.raw
  let numOperands := op.getNumOperands ctx.raw opIn
  match opType with
  | .empty => do
    -- Tensor types are always statically shaped, so there are no dynamic size operands.
    op.verifyPlainOpCounts ctx opIn 0 1
    let _ ← (resultType 0).verifyTensorType s!"{instrName}: Expected result to be a tensor"
  | .extract => do
    if numOperands = 0 then
      throw s!"{instrName}: Expected a tensor operand"
    let source ← (operandType 0).verifyTensorType s!"{instrName}: Expected operand 0 to be a tensor"
    op.verifyPlainOpCounts ctx opIn (1 + source.shape.size) 1
    op.verifyIndexOperands ctx 1 source.shape.size instrName
    if (resultType 0).val ≠ source.elementType then
      throw s!"{instrName}: Expected result type to match the tensor element type"
  | .insert => do
    if numOperands < 2 then
      throw s!"{instrName}: Expected a scalar and a destination operand"
    let dest ← (operandType 1).verifyTensorType s!"{instrName}: Expected operand 1 to be a tensor"
    op.verifyPlainOpCounts ctx opIn (2 + dest.shape.size) 1
    op.verifyIndexOperands ctx 2 dest.shape.size instrName
    if (operandType 0).val ≠ dest.elementType then
      throw s!"{instrName}: Expected scalar type to match the tensor element type"
    op.verifyResultTypeMatches ctx (operandType 1)
      s!"{instrName}: Expected result type to match the destination type"

/--
  Interpret supported `tensor` operations.
  `tensor.empty` fills a `.tensor` with element poison when the element type has one;
  otherwise interpretation fails. Other ops are not implemented yet.
-/
def Tensor.interpretOp' (opType : Veir.Tensor) (_properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (_operands : Array RuntimeValue)
    (_blockOperands : Array BlockPtr) :
    Interp (Array RuntimeValue × Option ControlFlowAction) :=
  match opType with
  | .empty => do
    let ⟨.tensorType ty, _⟩ ← resultTypes[0]? | none
    if h : ty.elementType.isType then
      /-
      The MLIR `tensor.empty` documentation (https://mlir.llvm.org/docs/Dialects/TensorOps/#tensorempty-tensoremptyop)
      specifies that "the content of the tensor are unspecified", which can be modeled by a non-deterministic choice
      of values for each element. However, since `poison` is being refined by any possible value, it is equivalent
      (by bi-simulation) to set the tensor contents to `poison`.
      -/
      let elemPoison ← RuntimeValue.getPoisonForType ⟨ty.elementType, h⟩
      return (#[RuntimeValue.emptyTensor ty elemPoison], none)
    else none
  | .extract | .insert => none

instance : HasOpInfo Tensor where
  verifyLocalInvariants := Tensor.verifyLocalInvariants
  getEffects := Tensor.getEffects
  isConstantLike := Tensor.isConstantLike
  hasSSADominance := Tensor.hasSSADominance
  isTerminator := Tensor.isTerminator

end
