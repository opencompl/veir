module

public import Veir.Rewriter.WfRewriter

import all Veir.Rewriter.Basic
import all Veir.Rewriter.WfRewriter.Basic

/-!
Bounds transport for the values retained by the parser.  Creating and linking IR objects
preserves existing values.  Replacing empty block arguments also preserves them, while
erasing an operation requires excluding its results.
-/

public section
namespace Veir

variable {OpInfo : Type} [HasOpInfo OpInfo]
variable {ctx ctx' : WfIRContext OpInfo} {value : ValuePtr}

@[grind .]
theorem WfRewriter.createBlock_valueInBounds_mono
    (heq : WfRewriter.createBlock ctx types ip hip = some (ctx', newBlock)) :
    value.InBounds ctx.raw → value.InBounds ctx'.raw := by
  simpa only [GenericPtr.iff_value] using WfRewriter.createBlock_inBounds_mono (ptr := .value value) heq

@[grind .]
theorem WfRewriter.createRegion_valueInBounds_mono
    (heq : WfRewriter.createRegion ctx = some (ctx', newRegion)) :
    value.InBounds ctx.raw → value.InBounds ctx'.raw := by
  intro h
  simpa using (WfRewriter.createRegion_genericPtr_mono (ptr := .value value) heq).mpr (.inl (by simpa using h))

@[grind .]
theorem WfRewriter.insertOp_valueInBounds_mono
    (heq : WfRewriter.insertOp ctx newOp ip hop hip = some ctx') :
    value.InBounds ctx.raw → value.InBounds ctx'.raw := by
  simpa only [GenericPtr.iff_value] using (WfRewriter.insertOp_inBounds_iff (ptr := .value value) heq).mpr

@[grind .]
theorem WfRewriter.insertBlock_valueInBounds_mono
    (heq : WfRewriter.insertBlock ctx newBlock ip hblock hip = some ctx') :
    value.InBounds ctx.raw → value.InBounds ctx'.raw := by
  simpa only [GenericPtr.iff_value] using (WfRewriter.insertBlock_inBounds_iff (ptr := .value value) heq).mp

@[simp, grind =]
theorem WfRewriter.setAttributes_valueInBounds_iff :
    value.InBounds (WfRewriter.setAttributes ctx op attrs hop).raw ↔
    value.InBounds ctx.raw := by
  simpa only [WfRewriter.setAttributes, GenericPtr.iff_value] using
    Rewriter.setAttributes_inBounds (ctx := ctx.raw) (op := op)
      (newAttrs := attrs) (opIn := hop) (.value value)

@[grind .]
theorem WfRewriter.setBlockArguments_valueInBounds_mono
    (empty : block.getNumArguments ctx.raw = 0) :
    value.InBounds ctx.raw →
    value.InBounds (WfRewriter.setBlockArguments ctx block types hblock noUses).raw := by
  intro hvalue
  have hbounds := WfRewriter.setBlockArguments_inBounds_iff
    (ptr := .value value) (ctx := ctx) (blockPtr := block) (types := types)
    (hblock := hblock) (noUses := noUses)
  cases value with
  | opResult result => simpa only [GenericPtr.iff_value] using hbounds.mpr (by simpa using hvalue)
  | blockArgument arg =>
    have hb := hbounds.mpr (by
      simp only
      split
      · grind [BlockArgumentPtr.inBounds_def]
      · exact (ValuePtr.inBounds_blockArg _ _).mp hvalue)
    simpa only [GenericPtr.iff_value] using hb

@[grind .]
theorem WfRewriter.eraseOp_valueInBounds_iff
    (other : match value with
      | .blockArgument _ => True
      | .opResult result => result.op ≠ op) :
    value.InBounds (WfRewriter.eraseOp ctx op opRegions opUses hop).raw ↔
    value.InBounds ctx.raw := by
  have h := Rewriter.eraseOp_inBounds (ctx := ctx.raw) (op := op)
    (hCtx := ctx.wellFormed.inBounds) (hOp := hop) (.value value) (by cases value <;> exact other)
  simpa only [WfRewriter.eraseOp, GenericPtr.iff_value] using h

section createOp

variable {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpInfo Dialect]
variable {opType : Dialect} {properties : propertiesOf opType}

@[grind .]
theorem WfRewriter.createOp_valueInBounds_mono
    (heq : WfRewriter.createOp ctx opType resultTypes operands blockOperands regions properties
      ip hoper hblocks hregions hip = some (ctx', newOp)) :
    value.InBounds ctx.raw → value.InBounds ctx'.raw := by
  simpa only [GenericPtr.iff_value] using WfRewriter.createOp_inBounds_mono (ptr := .value value) heq

@[grind →]
theorem WfRewriter.createOp_existingValue_not_result
    (heq : WfRewriter.createOp ctx opType resultTypes operands blockOperands regions properties
      ip hoper hblocks hregions hip = some (ctx', newOp))
    (hvalue : value.InBounds ctx.raw) :
    match value with
    | .blockArgument _ => True
    | .opResult result => result.op ≠ newOp := by
  have hfresh := WfRewriter.createOp_new_not_inBounds newOp heq
  cases value with
  | blockArgument _ => trivial
  | opResult result => grind [OpResultPtr.inBounds_def]

end createOp
end Veir
