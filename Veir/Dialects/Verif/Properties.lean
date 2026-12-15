module

public import Veir.IR.Attribute
public import Std.Data.HashMap

namespace Veir

public section

/--
  Properties of the `verif.assume`and `verif.assert` operations.
-/
structure VerifAssumeAssertProperties where
  label : Option StringAttr
deriving Inhabited, Repr, Hashable, DecidableEq

def VerifAssumeAssertProperties.fromAttrDict (attrDict : Std.HashMap ByteArray Attribute) :
  Except String VerifAssumeAssertProperties := do
  let label : Option StringAttr ←
  match attrDict["label".toUTF8]? with
    | none => pure none
    | some (.stringAttr l) => pure (some l)
    | some other => throw s!"verif: expected 'label' to be a string attribute, but got {other}"

  return { label }

def VerifAssumeAssertProperties.toAttrDict (props : VerifAssumeAssertProperties) :
    Std.HashMap ByteArray Attribute := Id.run do
  let mut dict := Std.HashMap.emptyWithCapacity 1
  if let some label := props.label then
    dict := dict.insert "label".toUTF8 (.stringAttr label)
  dict

/--
  Properties of the `verif.clocked_assert` and `verif.clocked_assume` operations.
-/
structure VerifClockedAssumeAssertProperties where
  edge : IntegerAttr
  label : Option StringAttr
deriving Inhabited, Repr, Hashable, DecidableEq

def VerifClockedAssumeAssertProperties.fromAttrDict
    (attrDict : Std.HashMap ByteArray Attribute) :
    Except String VerifClockedAssumeAssertProperties := do
  let some edge := attrDict["edge".toUTF8]?
    | throw "verif: requires attribute 'edge'"
  let .integerAttr edge := edge
    | throw s!"verif: expected 'edge' to be an integer attribute, but got {edge}"

  let label : Option StringAttr ←
  match attrDict["label".toUTF8]? with
    | none => pure none
    | some (.stringAttr l) => pure (some l)
    | some other => throw s!"verif: expected 'label' to be a string attribute, but got {other}"

  return { edge, label }

def VerifClockedAssumeAssertProperties.toAttrDict (props : VerifClockedAssumeAssertProperties) :
    Std.HashMap ByteArray Attribute := Id.run do
  let mut dict := Std.HashMap.emptyWithCapacity 2
  dict := dict.insert "edge".toUTF8 (.integerAttr props.edge)
  if let some label := props.label then
    dict := dict.insert "label".toUTF8 (.stringAttr label)
  dict

/--
  Properties of the `verif.symbolic_value` operation.
-/
structure VerifSymbolicValueProperties where
  name : Option StringAttr
deriving Inhabited, Repr, Hashable, DecidableEq

def VerifSymbolicValueProperties.fromAttrDict (attrDict : Std.HashMap ByteArray Attribute) :
    Except String VerifSymbolicValueProperties := do
  let name : Option StringAttr ←
  match attrDict["name".toUTF8]? with
    | none => pure none
    | some (.stringAttr n) => pure (some n)
    | some other =>
      throw s!"verif.symbolic_value: expected 'name' to be a string attribute, but got {other}"

  return { name }

def VerifSymbolicValueProperties.toAttrDict (props : VerifSymbolicValueProperties) :
    Std.HashMap ByteArray Attribute := Id.run do
  let mut dict := Std.HashMap.emptyWithCapacity 1
  if let some name := props.name then
    dict := dict.insert "name".toUTF8 (.stringAttr name)
  dict

end

end Veir
