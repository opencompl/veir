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

def Linalg.fromAttrDict
  (op: Linalg)
  (attrDict: Std.HashMap ByteArray Attribute) :
  Except String (Linalg.propertiesOf op) := by

  cases op
  case matmul => exact MatmulProperties.fromAttrDict attrDict
  case yield => exact expectNoProperties "linalg.yield" attrDict

def Linalg.toAttrDict (op : Linalg) (props : Linalg.propertiesOf op) :
    Std.HashMap ByteArray Attribute :=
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
instance : HasOpInfo Linalg where
  hasSSADominance := fun _ _ => true
  isTerminator := fun op => op == .yield

end

end Veir
