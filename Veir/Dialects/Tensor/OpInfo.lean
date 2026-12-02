module

public import Veir.IR.OpInfo
public import Veir.Verifier.Basic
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
    (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw) (hCode : op.getOpType ctx.raw opIn = ofDialect OpInfo opType) : Except String PUnit := do
  let instrName := String.fromUTF8! (Tensor.name opType)
  let operandType (i : Nat) (hi : i < op.getNumOperands ctx.raw opIn) := (op.getOperand ctx.raw i opIn hi).getType ctx.raw
  let resultType (i : Nat) (hi : i < op.getNumResults ctx.raw opIn) := (op.getResult i).getType ctx.raw
  let numOperands := op.getNumOperands ctx.raw opIn
  match hType : opType with
  | .empty => do
    -- Tensor types are always statically shaped, so there are no dynamic size operands.
    let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 0 1).withSuccessProof
    let _ ← (resultType 0 (by grind)).verifyTensorType s!"{instrName}: Expected result to be a tensor"
  | .extract => do
    rlet false := decide (numOperands = 0) | throw s!"{instrName}: Expected a tensor operand"
    pure ()
    let source ← (operandType 0 (by grind)).verifyTensorType s!"{instrName}: Expected operand 0 to be a tensor"
    let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn (1 + source.shape.size) 1).withSuccessProof
    op.verifyIndexOperands ctx 1 source.shape.size instrName
    if (resultType 0 (by grind)).val ≠ source.elementType then
      throw s!"{instrName}: Expected result type to match the tensor element type"
  | .insert => do
    rlet false := decide (numOperands < 2) | throw s!"{instrName}: Expected a scalar and a destination operand"
    pure ()
    let dest ← (operandType 1 (by grind)).verifyTensorType s!"{instrName}: Expected operand 1 to be a tensor"
    let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn (2 + dest.shape.size) 1).withSuccessProof
    op.verifyIndexOperands ctx 2 dest.shape.size instrName
    if (operandType 0 (by grind)).val ≠ dest.elementType then
      throw s!"{instrName}: Expected scalar type to match the tensor element type"
    op.verifyResultTypeMatches ctx (operandType 1 (by grind))
      s!"{instrName}: Expected result type to match the destination type"

instance : HasOpInfo Tensor where
  verifyLocalInvariants := Tensor.verifyLocalInvariants
  getEffects := Tensor.getEffects
  isConstantLike := Tensor.isConstantLike
  hasSSADominance := Tensor.hasSSADominance
  isTerminator := Tensor.isTerminator

end
