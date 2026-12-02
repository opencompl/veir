module

public import Veir.Rewriter.WfRewriter.Basic
public import Veir.Rewriter.WfRewriter.GetSet

import all Veir.Rewriter.WfRewriter.Basic

/-!
# `InBounds` theorems for `WfRewriter`

This file contains lemmas about how the `InBounds` property of pointers is preserved (or not)
by various operations of the `WfRewriter`. All of these lemmas are annotated by `grind`, and should
in principle never need to be manually invoked.
-/

public section
namespace Veir

variable {OpInfo} [HasOpInfo OpInfo]
variable {ctx ctx' : WfIRContext OpInfo}
variable {newOp operation : OperationPtr} {region : RegionPtr} {block blockPtr : BlockPtr}
variable {oldValue newValue : ValuePtr}
variable {ptr : GenericPtr}

/-! ## `WfRewriter.insertOp` -/

@[grind =>]
theorem WfRewriter.insertOp_inBounds_iff
    (heq : WfRewriter.insertOp ctx newOp ip h₁ h₂ = some ctx') :
    ptr.InBounds ctx'.raw ↔ ptr.InBounds ctx.raw := by
  grind [insertOp]

/-! ## `WfRewriter.detachOp` -/

@[simp, grind =]
theorem WfRewriter.detachOp_inBounds_iff :
    ptr.InBounds (WfRewriter.detachOp ctx op hIn hasParent).raw ↔ ptr.InBounds ctx.raw := by
  grind [detachOp]

/-! ## `WfRewriter.detachOpIfAttached` -/

@[simp, grind =]
theorem WfRewriter.detachOpIfAttached_inBounds_iff :
    ptr.InBounds (WfRewriter.detachOpIfAttached ctx op h).raw ↔ ptr.InBounds ctx.raw := by
  grind [detachOpIfAttached]

/-! ## `WfRewriter.insertBlock` -/

@[grind =>]
theorem WfRewriter.insertBlock_inBounds_iff
    (heq : WfRewriter.insertBlock ctx newBlock ip h₁ h₂ = some ctx') :
    ptr.InBounds ctx.raw ↔ ptr.InBounds ctx'.raw := by
  grind [insertBlock]

@[grind .]
theorem WfRewriter.eraseOp_operation_inBounds
    (hop : operation.InBounds ctx.raw) (hne : operation ≠ erased) :
    operation.InBounds (WfRewriter.eraseOp ctx erased hregions huses hin).raw := by
  have := Rewriter.eraseOp_inBounds (ctx := ctx.raw) (op := erased)
    (hCtx := ctx.wellFormed.inBounds) (hOp := hin) (.operation operation) hne
  grind [WfRewriter.eraseOp]

@[grind .]
theorem WfRewriter.replaceOp?_operation_inBounds
    (heq : WfRewriter.replaceOp? ctx oldOp newOp hne hpar hreg hold hnew = some ctx')
    (hop : operation.InBounds ctx.raw) (hneOp : operation ≠ oldOp) :
    operation.InBounds ctx'.raw := by
  unfold WfRewriter.replaceOp? at heq
  grind [Rewriter.replaceOp?_inBounds (.operation operation)]

@[grind .]
theorem WfRewriter.replaceOp?_block_inBounds
    (heq : WfRewriter.replaceOp? ctx oldOp newOp hne hpar hreg hold hnew = some ctx')
    (hblock : block.InBounds ctx.raw) : block.InBounds ctx'.raw := by
  unfold WfRewriter.replaceOp? at heq
  grind [Rewriter.replaceOp?_inBounds (.block block)]

@[simp, grind =]
theorem WfRewriter.setProperties_inBounds_iff
    {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpInfo Dialect]
    {opCode : Dialect} {newProps : propertiesOf opCode}
    {hin : operation.InBounds ctx.raw}
    {hprop : operation.getOpType! ctx.raw = ofDialect OpInfo opCode} :
    ptr.InBounds (WfRewriter.setProperties ctx operation opCode newProps hin hprop).raw ↔
    ptr.InBounds ctx.raw := by grind [WfRewriter.setProperties]

/-! ## `WfRewriter.replaceOperand` -/

@[simp, grind =]
theorem WfRewriter.replaceOperand_inBounds_iff :
    ptr.InBounds (WfRewriter.replaceOperand ctx use newValue h₁ h₂).raw ↔ ptr.InBounds ctx.raw := by
  grind [replaceOperand]

/-! ## Attribute updates -/

@[simp, grind =]
theorem WfRewriter.setAttributes_inBounds_iff :
    ptr.InBounds (WfRewriter.setAttributes ctx op attrs hop).raw ↔ ptr.InBounds ctx.raw := by
  grind [WfRewriter.setAttributes]

/-! ## `WfRewriter.setType` -/

@[simp, grind =]
theorem WfRewriter.setType_inBounds_iff :
    ptr.InBounds (WfRewriter.setType ctx value newType hvalue).raw ↔ ptr.InBounds ctx.raw := by
  grind [WfRewriter.setType]

/-! ## `WfRewriter.replaceValue` -/

@[simp, grind =]
theorem WfRewriter.replaceValue_inBounds
    {ne : oldValue ≠ newValue} {oldIn : oldValue.InBounds ctx.raw}
    {newIn : newValue.InBounds ctx.raw} :
    ptr.InBounds (WfRewriter.replaceValue ctx oldValue newValue ne oldIn newIn).raw ↔
    ptr.InBounds ctx.raw := by
  fun_induction replaceValue
  grind [Id.run, pure]

/-- Value replacement does not invalidate any allocated operation. -/
@[grind .]
theorem WfRewriter.replaceValue_operation_inBounds
    {ne : oldValue ≠ newValue} {oldIn : oldValue.InBounds ctx.raw}
    {newIn : newValue.InBounds ctx.raw} (hin : operation.InBounds ctx.raw) :
    operation.InBounds (WfRewriter.replaceValue ctx oldValue newValue ne oldIn newIn).raw := by
  have h := (WfRewriter.replaceValue_inBounds (ptr := .operation operation)
    (ne := ne) (oldIn := oldIn) (newIn := newIn)).mpr
    ((GenericPtr.iff_operation operation).mpr hin)
  exact (GenericPtr.iff_operation operation).mp h

/-! ## `WfRewriter.createBlock` -/

@[grind →]
theorem WfRewriter.createBlock_new_inBounds
    (h : WfRewriter.createBlock ctx types ip hip = some (ctx', newBlock)) :
    newBlock.InBounds ctx'.raw := by
  grind [WfRewriter.createBlock]


@[grind .]
theorem WfRewriter.createBlock_inBounds_mono
    (heq : WfRewriter.createBlock ctx types ip hip = some (ctx', newBlock)) :
    ptr.InBounds ctx.raw → ptr.InBounds ctx'.raw := by
  grind [createBlock]

/-! ## `WfRewriter.setBlockArguments` -/

@[simp, grind =]
theorem WfRewriter.setBlockArguments_inBounds_iff :
    ptr.InBounds (WfRewriter.setBlockArguments ctx blockPtr types hblock noUses).raw ↔
    match ptr with
    | .blockArgument argPtr
    | .value (.blockArgument argPtr)
    | .opOperandPtr (.valueFirstUse (.blockArgument argPtr)) =>
      if argPtr.block = blockPtr then argPtr.index < types.size else argPtr.InBounds ctx.raw
    | _ => ptr.InBounds ctx.raw := by
  grind [setBlockArguments]

/-! ## `WfRewriter.createRegion` -/

@[grind →]
theorem WfRewriter.createRegion_new_inBounds
    (heq : WfRewriter.createRegion ctx = some (ctx', reg)) :
    reg.InBounds ctx'.raw := by
  grind [createRegion]

@[grind →]
theorem WfRewriter.createRegion_new_not_inBounds
    (heq : WfRewriter.createRegion ctx = some (ctx', reg)) :
    ¬ reg.InBounds ctx.raw := by
  grind [WfRewriter.createRegion]

@[grind =>]
theorem WfRewriter.createRegion_genericPtr_mono
    (heq : WfRewriter.createRegion ctx = some (ctx', ptr')) :
    ptr.InBounds ctx'.raw ↔ (ptr.InBounds ctx.raw ∨ ptr = .region ptr') := by
  grind [WfRewriter.createRegion]

@[grind .]
theorem WfRewriter.createRegion_inBounds_mono
    (heq : WfRewriter.createRegion ctx = some (ctx', region))
    (hp : ptr.InBounds ctx.raw) : ptr.InBounds ctx'.raw :=
  (WfRewriter.createRegion_genericPtr_mono heq).mpr (Or.inl hp)

/-! ## `WfRewriter.pushRegion` -/

@[simp, grind =]
theorem WfRewriter.pushRegion_inBounds_iff :
    ptr.InBounds (WfRewriter.pushRegion ctx op region hop hregion hRegionParent).raw ↔
    ptr.InBounds ctx.raw := by
  grind [WfRewriter.pushRegion]

/-! ## `WfRewriter.pushResult` -/

@[grind .]
theorem WfRewriter.pushResult_inBounds_mono :
    ptr.InBounds ctx.raw → ptr.InBounds (WfRewriter.pushResult ctx op type hop).raw := by
  grind [WfRewriter.pushResult]

@[simp, grind =]
theorem WfRewriter.pushResult_inBounds_iff :
    ptr.InBounds (WfRewriter.pushResult ctx op type hop).raw ↔
    (ptr.InBounds ctx.raw ∨
      ptr = .opResult (op.nextResult ctx.raw) ∨
      ptr = .value (op.nextResult ctx.raw) ∨
      ptr = .opOperandPtr (.valueFirstUse (op.nextResult ctx.raw))) := by
  grind [WfRewriter.pushResult]

/-! ## `WfRewriter.pushOperand` -/

@[simp, grind =]
theorem WfRewriter.pushOperand_inBounds_iff :
    ptr.InBounds (WfRewriter.pushOperand ctx opPtr valuePtr h₁ h₂).raw ↔
    (ptr.InBounds ctx.raw ∨
     ptr = .opOperand (opPtr.nextOperand ctx.raw) ∨
     ptr = .opOperandPtr (.operandNextUse (opPtr.nextOperand ctx.raw))) := by
  grind [WfRewriter.pushOperand]

@[grind .]
theorem WfRewriter.pushOperand_inBounds_mono :
    ptr.InBounds ctx.raw → ptr.InBounds (WfRewriter.pushOperand ctx opPtr valuePtr h₁ h₂).raw := by
  grind [WfRewriter.pushOperand]

/-! ## `WfRewriter.pushBlockOperand` -/

@[simp, grind =]
theorem WfRewriter.pushBlockOperand_inBounds_iff :
    ptr.InBounds (WfRewriter.pushBlockOperand ctx opPtr blockPtr h₁ h₂).raw ↔
    (ptr.InBounds ctx.raw ∨
      ptr = .blockOperand (opPtr.nextBlockOperand ctx.raw) ∨
      ptr = .blockOperandPtr (.blockOperandNextUse (opPtr.nextBlockOperand ctx.raw))) := by
  grind [WfRewriter.pushBlockOperand]

@[grind .]
theorem WfRewriter.pushBlockOperand_inBounds_mono :
    ptr.InBounds ctx.raw → ptr.InBounds (WfRewriter.pushBlockOperand ctx opPtr blockPtr h₁ h₂).raw := by
  grind [WfRewriter.pushBlockOperand]

/-! ## `WfRewriter.createOp` -/

section WfRewriter.createOp

variable {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpInfo Dialect]
variable {opType : Dialect} {properties : propertiesOf opType}

@[grind →]
theorem WfRewriter.createOp_new_inBounds (ptr : OperationPtr)
    (heq : WfRewriter.createOp ctx opType resultTypes operands blockOperands regions properties
      insertionPoint hoper hblockOperands hregions hins = some (ctx', ptr)) :
    ptr.InBounds ctx'.raw := by
  grind [WfRewriter.createOp]

@[grind →]
theorem WfRewriter.createOp_new_not_inBounds (ptr : OperationPtr)
    (heq : WfRewriter.createOp ctx opType resultTypes operands blockOperands regions properties
      insertionPoint hoper hblockOperands hregions hins = some (ctx', ptr)) :
    ¬ ptr.InBounds ctx.raw := by
  grind [WfRewriter.createOp]

@[grind .]
theorem WfRewriter.createOp_inBounds_mono
    (heq : WfRewriter.createOp ctx opType resultTypes operands blockOperands regions properties
      insertionPoint hoper hblockOperands hregions hins = some (ctx', newOp)) :
    ptr.InBounds ctx.raw → ptr.InBounds ctx'.raw := by
  grind [WfRewriter.createOp]

@[grind →]
theorem WfRewriter.createOp_operation_inBounds
    (heq : WfRewriter.createOp ctx opType resultTypes operands blockOperands regions properties
      insertionPoint hoper hblockOperands hregions hins = some (ctx', newOp))
    (hop : operation.InBounds ctx.raw) : operation.InBounds ctx'.raw := by
  have h := WfRewriter.createOp_inBounds_mono (ptr := .operation operation) heq
    ((GenericPtr.iff_operation operation).mpr hop)
  exact (GenericPtr.iff_operation operation).mp h

end WfRewriter.createOp

/-! ## `WfIRContext.create` -/

@[grind →]
theorem WfIRContext.create_new_inBounds [HasDialect OpInfo Builtin]
    (heq : WfIRContext.create OpInfo = some (ctx', op)) :
    op.InBounds ctx'.raw := by
  grind [WfIRContext.create]

/-- Certified construction supplies allocation authority for each requested result. -/
@[grind →]
theorem WfRewriter.createOp_result_inBounds
    {CreateDialect : Type} [HasOpInfo CreateDialect] [HasDialect OpInfo CreateDialect]
    {opType : CreateDialect} {resultTypes : Array TypeAttr} {operands : Array ValuePtr}
    {blockOperands : Array BlockPtr} {regions : Array RegionPtr} {properties : propertiesOf opType}
    {ip : Option InsertPoint}
    {hoper : ∀ value ∈ operands, value.InBounds ctx.raw}
    {hblocks : ∀ block ∈ blockOperands, block.InBounds ctx.raw}
    {hregions : ∀ region ∈ regions, region.InBounds ctx.raw}
    {hip : ip.maybe InsertPoint.InBounds ctx.raw}
    (heq : WfRewriter.createOp ctx opType resultTypes operands blockOperands regions properties
      ip hoper hblocks hregions hip = some (ctx', newOp)) (i : Nat) (hi : i < resultTypes.size) :
    (newOp.getResult i).InBounds ctx'.raw := by
  have hop := WfRewriter.createOp_new_inBounds newOp heq
  have hcount := OperationPtr.getNumResults!_WfRewriter_createOp (operation := newOp) heq
  have hsize : newOp.getNumResults ctx'.raw hop = resultTypes.size := by
    simpa only [OperationPtr.getNumResults!_eq_getNumResults hop, ↓reduceIte, ↓reduceDIte] using hcount
  exact OperationPtr.getResult_inBounds newOp hop i (by grind)

end Veir
