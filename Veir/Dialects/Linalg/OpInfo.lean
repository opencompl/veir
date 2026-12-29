module

public import Veir.IR.OpInfo
public import Veir.Verifier.Basic
public import Veir.Dialects.Linalg.Properties
meta import Veir.Meta.OpCode
namespace Veir

public section

@[opcodes]
inductive Linalg where
  | matmul
  | yield
deriving Inhabited, Repr, Hashable, DecidableEq

@[expose, implicit_reducible, properties_of]
def Linalg.propertiesOf (op : Linalg) : Type :=
  match op with
  | .matmul => MatmulProperties
  | .yield => Unit

def Linalg.fromAttrDict (op : Linalg) (attrDict : Std.HashMap ByteArray Attribute)
    : Except String (Linalg.propertiesOf op) := by
  cases op
  case matmul => exact MatmulProperties.fromAttrDict attrDict
  case yield => exact expectNoProperties "linalg.yield" attrDict

def Linalg.toAttrDict (op : Linalg) (props : Linalg.propertiesOf op)
    : Std.HashMap ByteArray Attribute :=
  match op with
  | .matmul => MatmulProperties.toAttrDict props
  | .yield => Std.HashMap.emptyWithCapacity 0

#generate_dialect Linalg

instance : IsOpCode Linalg where
  fromName := Linalg.fromName
  name := Linalg.name
  propertiesOf := Linalg.propertiesOf
  fromAttrDict := Linalg.fromAttrDict
  toAttrDict := Linalg.toAttrDict

def Linalg.verifyLocalInvariants
    {OpInfo : Type} [IsOpCode OpInfo] [HasDialect OpInfo Linalg]
    (opType : Linalg)
    (op : OperationPtr) (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw)
    : Except String PUnit := do
  match opType with
  | .matmul => do
    let operandType (i : Nat) := (op.getOperand! ctx.raw i).getType! ctx.raw
    let numOperands := op.getNumOperands! ctx.raw

    unless numOperands == 3 do
      throw "linalg.matmul expects 3 operands"

    let lhs <- (operandType 0).verifyTensorType "lhs is expected to be tensor type"
    let rhs <- (operandType 1).verifyTensorType "rhs is expected to be tensor type"
    let dest <- (operandType 2).verifyTensorType "dest is expected to be tensor type"

    let props := op.getProperties! ctx.raw Linalg.matmul
    let #[lhsMap, rhsMap, destMap] := props.indexingMaps
      | throw "matmul expects three indexing maps"
    let mut extents : Array (Option Nat) := #[none, none, none]

    for (map, shape) in #[(lhsMap, lhs.shape), (rhsMap, rhs.shape), (destMap, dest.shape)] do
      unless map.numDims == 3 do
        throw "matmul expects 3 dimensions for each affine map"

      unless map.results.size == shape.size do
        throw "indexing map result must match operand rank"

      for (expr, actual) in map.results.zip shape do
        let .dim d := expr
          | throw "expected dimension reference"
        match extents[d]? with
        | .some (.some expected) =>
          unless actual == expected do
            throw "extent mismatch"
        | .some none => extents := extents.set! d (.some actual)
        | .none => throw "dimension index out of bounds"
  | .yield => op.verifyTerminatorCounts ctx opIn 0

instance : HasOpInfo Linalg where
  hasSSADominance := fun _ _ => true
  isTerminator := fun op => op == .yield
  verifyLocalInvariants := Linalg.verifyLocalInvariants
end

end Veir
