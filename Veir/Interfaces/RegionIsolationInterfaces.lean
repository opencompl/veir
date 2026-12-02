module

public import Veir.IR.OpInfo
public import Veir.Dialects.Builtin.OpInfo

namespace Veir

public section

variable {OpInfo : Type} [HasOpInfo OpInfo]

/-- The nearest region owned by an isolated operation, with its certificate. -/
partial def RegionPtr.nearestIsolatedScope? (region : RegionPtr) (ctx : IRContext OpInfo)
    (hregion : region.InBounds ctx) (hctx : ctx.FieldsInBounds) :
    Option {scope : RegionPtr // scope.InBounds ctx} := do
  rlet some parent := region.getParent ctx hregion | none
  have hparent : parent.InBounds ctx := by grind
  if HasOpInfo.isIsolatedFromAbove (parent.getOpType ctx hparent) then
    return ⟨region, hregion⟩
  let enclosing ← parent.getParentRegion ctx hparent hctx
  enclosing.val.nearestIsolatedScope? ctx enclosing.property hctx

/-- Treat unregistered operations as possible isolation boundaries for transformations. -/
partial def RegionPtr.nearestPossiblyIsolatedScope? [HasDialect OpInfo Builtin]
    (region : RegionPtr) (ctx : IRContext OpInfo) (hregion : region.InBounds ctx)
    (hctx : ctx.FieldsInBounds) : Option {scope : RegionPtr // scope.InBounds ctx} := do
  rlet some parent := region.getParent ctx hregion | none
  have hparent : parent.InBounds ctx := by grind
  let code := parent.getOpType ctx hparent
  if HasOpInfo.isIsolatedFromAbove code || toDialect? Builtin code == some .unregistered then
    return ⟨region, hregion⟩
  let enclosing ← parent.getParentRegion ctx hparent hctx
  enclosing.val.nearestPossiblyIsolatedScope? ctx enclosing.property hctx

/-- Convenience projection for well-formed contexts. -/
def RegionPtr.nearestPossiblyIsolatedScopeBounded? [HasDialect OpInfo Builtin]
    (ctx : WfIRContext OpInfo) (region : RegionPtr) (hregion : region.InBounds ctx.raw) :
    Option {scope : RegionPtr // scope.InBounds ctx.raw} :=
  region.nearestPossiblyIsolatedScope? ctx.raw hregion ctx.wellFormed.inBounds

end

end Veir
