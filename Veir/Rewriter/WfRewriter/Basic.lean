module

public import Veir.Rewriter.Basic

import Veir.Rewriter.WellFormed

public section
namespace Veir

variable {OpInfo : Type} [HasOpInfo OpInfo]

/-- Insert an operation at a given location. -/
@[inline]
def WfRewriter.insertOp (wfCtx : WfIRContext OpInfo) (newOp : OperationPtr)
    (insertionPoint : InsertPoint)
    (newOpIn : newOp.InBounds wfCtx.raw := by grind)
    (insIn : insertionPoint.InBounds wfCtx.raw := by grind)
    : Option (WfIRContext OpInfo) := do
  rlet ctx ← Rewriter.insertOp wfCtx newOp insertionPoint newOpIn insIn (by grind)
  return ⟨ctx, by grind [Rewriter.insertOp_WellFormed]⟩

/-- Detach an operation from its parent. -/
@[inline]
def WfRewriter.detachOp (wfCtx : WfIRContext OpInfo) (op : OperationPtr)
    (hIn : op.InBounds wfCtx.raw)
    (hasParent : (op.getParent wfCtx.raw).isSome)
    : WfIRContext OpInfo :=
  ⟨Rewriter.detachOp wfCtx op (by grind) hIn (by grind),
    by grind [Rewriter.detachOp_WellFormed]⟩

/--
Detach an operation from its parent if it has one.
If it has no parent, return the context unchanged.
-/
@[inline]
def WfRewriter.detachOpIfAttached (wfCtx : WfIRContext OpInfo) (op : OperationPtr)
    (hop : op.InBounds wfCtx.raw := by grind)
    : WfIRContext OpInfo :=
  ⟨Rewriter.detachOpIfAttached wfCtx op (by grind) hop,
    by grind [Rewriter.detachOpIfAttached_WellFormed]⟩

/-- Erase an operation. -/
@[inline]
def WfRewriter.eraseOp (wfCtx : WfIRContext OpInfo) (op : OperationPtr)
    (opRegions : ∀ hop : op.InBounds wfCtx.raw, op.getNumRegions wfCtx.raw hop = 0 := by grind)
    (opUses : ∀ hop : op.InBounds wfCtx.raw, !op.hasUses wfCtx.raw hop := by grind)
    (hOp : op.InBounds wfCtx.raw := by grind)
    : WfIRContext OpInfo :=
  ⟨Rewriter.eraseOp wfCtx op (by grind) hOp,
    by grind [Rewriter.eraseOp_WellFormed]⟩

/-- Insert a block at a given location. -/
@[inline]
def WfRewriter.insertBlock (wfCtx : WfIRContext OpInfo) (newBlock : BlockPtr)
    (insertionPoint : BlockInsertPoint)
    (newBlockIn : newBlock.InBounds wfCtx.raw := by grind)
    (insIn : insertionPoint.InBounds wfCtx.raw := by grind)
    : Option (WfIRContext OpInfo) := do
  rlet h: ctx ← Rewriter.insertBlock wfCtx newBlock insertionPoint newBlockIn insIn (by grind)
  return ⟨ctx, by grind [Rewriter.insertBlock_WellFormed]⟩

/-- Replace the operand of an operation with a new value. -/
@[inline]
def WfRewriter.replaceOperand (wfCtx : WfIRContext OpInfo) (use : OpOperandPtr) (newValue : ValuePtr)
    (useIn : use.InBounds wfCtx.raw := by grind)
    (newIn : newValue.InBounds wfCtx.raw := by grind)
    : WfIRContext OpInfo :=
  ⟨Rewriter.replaceUse wfCtx use newValue useIn newIn (by grind),
    by grind [Rewriter.replaceUse_WellFormed]⟩

/-- Set the attributes of an operation. -/
@[inline]
def WfRewriter.setAttributes (wfCtx : WfIRContext OpInfo) (op : OperationPtr) (newAttrs : DictionaryAttr)
    (opIn : op.InBounds wfCtx.raw := by grind) : WfIRContext OpInfo :=
  ⟨Rewriter.setAttributes wfCtx.raw op newAttrs opIn,
    by grind [Rewriter.setAttributes_WellFormed]⟩

/-- Set the properties of an operation. -/
@[inline]
def WfRewriter.setProperties {Dialect : Type} [HasOpInfo Dialect]
    [HasDialect OpInfo Dialect] (wfCtx : WfIRContext OpInfo)
    (op : OperationPtr) (opCode : Dialect) (newProps : propertiesOf opCode)
    (opIn : op.InBounds wfCtx.raw := by grind)
    (hprop : op.getOpType! wfCtx.raw = opCode := by grind) :
    WfIRContext OpInfo :=
  ⟨Rewriter.setProperties wfCtx.raw op opCode newProps opIn hprop,
    by grind [Rewriter.setProperties_WellFormed]⟩

/-- Set the type of a value. -/
@[inline]
def WfRewriter.setType (wfCtx : WfIRContext OpInfo) (value : ValuePtr) (newType : TypeAttr)
    (hvalue : value.InBounds wfCtx.raw := by grind) : WfIRContext OpInfo :=
  ⟨Rewriter.setType wfCtx.raw value newType hvalue,
    by grind [IRContext.wellFormed_rewriter_setType]⟩

/-- Replace a value with another value. -/
def WfRewriter.replaceValue (ctx: WfIRContext OpInfo) (oldValue: ValuePtr) (newValue: ValuePtr)
    (neValues : oldValue ≠ newValue := by grind)
    (oldIn: oldValue.InBounds ctx.raw := by grind)
    (newIn: newValue.InBounds ctx.raw := by grind) : WfIRContext OpInfo := Id.run do
  match h : oldValue.getFirstUse ctx.raw with
  | none => return ctx
  | some firstUse =>
    let ctx := Rewriter.replaceUse ctx.raw firstUse newValue
    replaceValue ⟨ctx, by grind [Rewriter.replaceUse_WellFormed]⟩ oldValue newValue
  termination_by (ValuePtr.defUseArray oldValue ctx.raw ctx.wellFormed oldIn).size
  decreasing_by
    rename_i oldCtx
    rw [ValuePtr.defUseArray_Rewriter_replaceUse_oldValue] <;>
      grind [ValuePtr.defUseArray_contains_operand_use]

/--
Replace all results of an operation with the results of another.
Erase the replaced operation.
-/
@[inline]
def WfRewriter.replaceOp? (wfCtx : WfIRContext OpInfo) (oldOp newOp : OperationPtr)
    (opNe : oldOp ≠ newOp := by grind)
    (hpar : ∀ hop : oldOp.InBounds wfCtx.raw, (oldOp.getParent wfCtx.raw hop).isSome = true := by grind)
    (noRegions : ∀ hop : oldOp.InBounds wfCtx.raw, oldOp.getNumRegions wfCtx.raw hop = 0 := by grind)
    (oldIn : oldOp.InBounds wfCtx.raw := by grind)
    (newIn : newOp.InBounds wfCtx.raw := by grind)
    : Option (WfIRContext OpInfo) := do
  rlet h: ctx ← Rewriter.replaceOp? wfCtx oldOp newOp oldIn newIn (by grind) (hpar oldIn)
  return ⟨ctx, by apply IRContext.wellFormed_replaceOp? (hNewCtx := h) <;> grind⟩

/-- Create a new block and insert it at a given location. -/
@[inline]
def WfRewriter.createBlock (wfCtx : WfIRContext OpInfo)
    (argTypes : Array TypeAttr)
    (insertionPoint : Option BlockInsertPoint)
    (hip : insertionPoint.maybe BlockInsertPoint.InBounds wfCtx.raw)
    : Option (WfIRContext OpInfo × BlockPtr) := do
  rlet (ctx, blk) ← Rewriter.createBlock wfCtx argTypes insertionPoint (by grind) hip
  return (⟨ctx, by grind [Rewriter.createBlock_WellFormed]⟩, blk)

/--
Set the block arguments of a block.
This replaces all existing block arguments with new ones of the given types, so the existing block
arguments must have no uses.
-/
@[inline]
def WfRewriter.setBlockArguments (wfCtx : WfIRContext OpInfo) (blockPtr : BlockPtr)
    (types : Array TypeAttr)
    (hblock : blockPtr.InBounds wfCtx.raw := by grind)
    (noUses : ∀ blockArg (hArg : blockArg ∈ blockPtr.getArguments wfCtx.raw),
      ¬ blockArg.hasUses wfCtx.raw (by grind [BlockPtr.getArguments.mem_iff_exists_index]) := by grind)
    : WfIRContext OpInfo :=
  ⟨Rewriter.setBlockArguments wfCtx blockPtr types hblock,
    by grind [IRContext.wellFormed_Rewriter_setBlockArguments]⟩

/-- Create a new region. -/
@[inline]
def WfRewriter.createRegion (wfCtx : WfIRContext OpInfo)
    : Option (WfIRContext OpInfo × RegionPtr) := do
  rlet (ctx, reg) ← Rewriter.createRegion wfCtx
  return (⟨ctx, by grind [IRContext.wellFormed_Rewriter_createRegion]⟩, reg)

/-- Insert a region at the end of an operation's region list. -/
@[inline]
def WfRewriter.pushRegion (wfCtx : WfIRContext OpInfo) (op : OperationPtr) (region : RegionPtr)
    (hop : op.InBounds wfCtx.raw := by grind)
    (hregion : region.InBounds wfCtx.raw := by grind)
    (hRegionParent : region.getParent wfCtx.raw = none := by grind)
    : WfIRContext OpInfo :=
  ⟨Rewriter.pushRegion wfCtx op region hop hregion hRegionParent,
    by grind [IRContext.wellFormed_Rewriter_pushRegion]⟩

/-- Insert a result at the end of an operation's result list. -/
@[inline]
def WfRewriter.pushResult (wfCtx : WfIRContext OpInfo) (op : OperationPtr) (type : TypeAttr)
    (hop : op.InBounds wfCtx.raw := by grind)
    : WfIRContext OpInfo :=
  ⟨Rewriter.pushResult wfCtx op type hop,
    by grind [IRContext.wellFormed_Rewriter_pushResult]⟩

/-- Insert an operand at the end of an operation's operand list. -/
@[inline]
def WfRewriter.pushOperand (wfCtx : WfIRContext OpInfo) (opPtr : OperationPtr) (valuePtr : ValuePtr)
    (opPtrInBounds : opPtr.InBounds wfCtx.raw := by grind)
    (valueInBounds : valuePtr.InBounds wfCtx.raw := by grind)
    : WfIRContext OpInfo :=
  ⟨Rewriter.pushOperand wfCtx opPtr valuePtr opPtrInBounds valueInBounds (by grind),
    by grind [Rewriter.pushOperand_WellFormed]⟩

/-- Insert a block operand at the end of an operation's block operand list. -/
@[inline]
def WfRewriter.pushBlockOperand (wfCtx : WfIRContext OpInfo) (opPtr : OperationPtr) (blockPtr : BlockPtr)
    (opPtrInBounds : opPtr.InBounds wfCtx.raw := by grind)
    (blockInBounds : blockPtr.InBounds wfCtx.raw := by grind)
    : WfIRContext OpInfo :=
  ⟨Rewriter.pushBlockOperand wfCtx opPtr blockPtr opPtrInBounds blockInBounds (by grind),
    by grind [Rewriter.pushBlockOperand_WellFormed]⟩

/-- Create an operation and insert it at a given location. -/
@[inline]
def WfRewriter.createOp {Dialect : Type} [HasOpInfo Dialect]
    [HasDialect OpInfo Dialect] (wfCtx : WfIRContext OpInfo) (opType : Dialect)
    (resultTypes : Array TypeAttr) (operands : Array ValuePtr) (blockOperands : Array BlockPtr)
    (regions : Array RegionPtr) (properties : propertiesOf opType)
    (insertionPoint : Option InsertPoint)
    (hoper : ∀ oper, oper ∈ operands → oper.InBounds wfCtx.raw := by grind)
    (hblockOperands : ∀ oper, oper ∈ blockOperands → oper.InBounds wfCtx.raw := by grind)
    (hregions : ∀ reg, reg ∈ regions → reg.InBounds wfCtx.raw := by grind)
    (hins : insertionPoint.maybe InsertPoint.InBounds wfCtx.raw := by grind)
    : Option (WfIRContext OpInfo × OperationPtr) := do
  rlet (ctx, op) ← Rewriter.createOp wfCtx opType resultTypes operands blockOperands regions
    properties insertionPoint hoper hblockOperands hregions hins (by grind)
  return (⟨ctx, by grind [Rewriter.createOp_WellFormed]⟩, op)

/--
Create a new IR context with a single `builtin.module` operation at the top-level.
The operation contains a single region, which contains a single empty block.
-/
@[inline]
def WfIRContext.create (OpInfo : Type) [HasOpInfo OpInfo] [HasDialect OpInfo Builtin]
    : Option (WfIRContext OpInfo × OperationPtr) := do
  rlet (ctx, op) ← IRContext.create OpInfo
  return (WfIRContext.markLinear ⟨ctx, by grind [IRContext.wellFormed_IRContext_create]⟩, op)

end Veir
