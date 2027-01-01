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
| extract_slice
| insert_slice
deriving Inhabited, Repr, Hashable, DecidableEq

/-- Properties for rank-preserving slices with static sizes and strides and mixed offsets. -/
structure TensorSliceProperties where
  offsets : DenseArrayAttr
  sizes : DenseArrayAttr
  strides : DenseArrayAttr
  segments : DenseArrayAttr
deriving Inhabited, Repr, Hashable, DecidableEq

/-- MLIR's sentinel for an offset provided by an SSA operand. -/
def TensorSliceProperties.dynamicOffset : Int := -9223372036854775808

@[expose, implicit_reducible, properties_of]
def Tensor.propertiesOf (op : Tensor) : Type :=
  match op with
  | .extract_slice | .insert_slice => TensorSliceProperties
  | .empty | .extract | .insert => Unit

private def parseSliceProperties (attrs : Std.HashMap ByteArray Attribute) :
    Except String TensorSliceProperties := do
  let read (name : String) : Except String DenseArrayAttr := match attrs[name.toUTF8]? with
    | some (.denseArrayAttr attr) => pure attr
    | _ => throw s!"expected dense array property '{name}'"
  return ⟨← read "static_offsets", ← read "static_sizes", ← read "static_strides",
    ← read "operandSegmentSizes"⟩

def Tensor.fromAttrDict (op : Tensor) (attrs : Std.HashMap ByteArray Attribute) :
    Except String (Tensor.propertiesOf op) :=
  match op with
  | .extract_slice | .insert_slice => parseSliceProperties attrs
  | .empty | .extract | .insert => expectNoProperties "tensor" attrs

def Tensor.toAttrDict (op : Tensor) (props : Tensor.propertiesOf op) :
    Std.HashMap ByteArray Attribute :=
  match op with
  | .extract_slice | .insert_slice => .ofList [
      ("static_offsets".toUTF8, .denseArrayAttr props.offsets),
      ("static_sizes".toUTF8, .denseArrayAttr props.sizes),
      ("static_strides".toUTF8, .denseArrayAttr props.strides),
      ("operandSegmentSizes".toUTF8, .denseArrayAttr props.segments)]
  | .empty | .extract | .insert => Std.HashMap.emptyWithCapacity 0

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

private def verifySlice (props : TensorSliceProperties) (whole tile : TensorType) :
    Except String PUnit := do
  let rank := whole.shape.size
  for attr in #[props.offsets, props.sizes, props.strides] do
    unless attr.elementType == .signless 64 && attr.values.size == rank do
      throw "expected one static i64 slice parameter per dimension"
  unless whole.elementType == tile.elementType &&
      props.sizes.values == tile.shape.map Int.ofNat do
    throw "slice type must match the static sizes and element type"
  for dim in [:rank] do
    let offset := props.offsets.values[dim]!
    let size := props.sizes.values[dim]!
    let stride := props.strides.values[dim]!
    let extent := Int.ofNat whole.shape[dim]!
    unless 0 < stride do
      throw "expected positive static slice stride"
    let start := if offset == TensorSliceProperties.dynamicOffset then 0 else offset
    unless 0 ≤ start && start ≤ extent && (size == 0 || start + (size - 1) * stride < extent) do
      throw "slice exceeds the tensor bounds"

private def verifySliceOperands {OpInfo : Type} [IsOpCode OpInfo]
    (op : OperationPtr) (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw)
    (props : TensorSliceProperties) (fixedSegments : Array Int) : Except String PUnit := do
  let dynamicCount := (props.offsets.values.filter (· == TensorSliceProperties.dynamicOffset)).size
  unless props.segments == ⟨.signless 32, fixedSegments ++ #[Int.ofNat dynamicCount, 0, 0]⟩ do
    throw "slice operand segments must account for each dynamic offset"
  op.verifyPlainOpCounts ctx opIn (fixedSegments.size + dynamicCount) 1
  op.verifyIndexOperands ctx fixedSegments.size dynamicCount "tensor slice"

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

  | .extract_slice => do
    let props := op.getProperties! ctx.raw Tensor.extract_slice
    verifySliceOperands op ctx opIn props #[1]
    let source ← (operandType 0).verifyTensorType "tensor.extract_slice expects a tensor source"
    let tile ← (resultType 0).verifyTensorType "tensor.extract_slice expects a tensor result"
    verifySlice props source tile
  | .insert_slice => do
    let props := op.getProperties! ctx.raw Tensor.insert_slice
    verifySliceOperands op ctx opIn props #[1, 1]
    let tile ← (operandType 0).verifyTensorType "tensor.insert_slice expects a tensor source"
    let dest ← (operandType 1).verifyTensorType "tensor.insert_slice expects a tensor destination"
    op.verifyResultTypeMatches ctx (operandType 1) "tensor.insert_slice result must match destination"
    verifySlice props dest tile

instance : HasOpInfo Tensor where
  verifyLocalInvariants := Tensor.verifyLocalInvariants
  getEffects := Tensor.getEffects
  isConstantLike := Tensor.isConstantLike
  hasSSADominance := Tensor.hasSSADominance
  isTerminator := Tensor.isTerminator

end
