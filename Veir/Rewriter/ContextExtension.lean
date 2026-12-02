module

public import Veir.Rewriter.WfRewriter

public section
namespace Veir

variable {OpInfo : Type} [HasOpInfo OpInfo]

/-- An erased certificate that a local construction preserves all its input pointers. -/
structure ContextExtensionOf (oldBounds : GenericPtr → Prop) where
  ctx : WfIRContext OpInfo
  preserves : ∀ ptr : GenericPtr, oldBounds ptr → ptr.InBounds ctx.raw

/-- The source context appears only inside an erased predicate, never as a runtime index. -/
abbrev ContextExtension (initial : WfIRContext OpInfo) :=
  ContextExtensionOf (OpInfo := OpInfo) (fun ptr => ptr.InBounds initial.raw)

namespace ContextExtension

variable {initial : WfIRContext OpInfo}

@[inline, expose]
def refl (ctx : WfIRContext OpInfo) : ContextExtension ctx := ⟨ctx, by grind⟩

@[simp, grind =]
theorem refl_ctx (ctx : WfIRContext OpInfo) : (refl ctx).ctx = ctx := rfl

@[inline, expose]
def trans (first : ContextExtension initial) (second : ContextExtension first.ctx) :
    ContextExtension initial :=
  ⟨second.ctx, fun ptr hptr => second.preserves ptr (first.preserves ptr hptr)⟩

@[grind .]
theorem value_inBounds (extension : ContextExtension initial) {value : ValuePtr}
    (h : value.InBounds initial.raw) : value.InBounds extension.ctx.raw := by
  have hp := extension.preserves (.value value) (by simpa using h)
  simpa using hp

@[grind .]
theorem operation_inBounds (extension : ContextExtension initial) {op : OperationPtr}
    (h : op.InBounds initial.raw) : op.InBounds extension.ctx.raw := by
  have hp := extension.preserves (.operation op) (by simpa using h)
  simpa using hp

@[grind .]
theorem block_inBounds (extension : ContextExtension initial) {block : BlockPtr}
    (h : block.InBounds initial.raw) : block.InBounds extension.ctx.raw := by
  have hp := extension.preserves (.block block) (by simpa using h)
  simpa using hp

@[grind .]
theorem operand_inBounds (extension : ContextExtension initial) {operand : OpOperandPtr}
    (h : operand.InBounds initial.raw) : operand.InBounds extension.ctx.raw := by
  have hp := extension.preserves (.opOperand operand) (by simpa using h)
  simpa using hp

@[grind .]
theorem insertPoint_inBounds (extension : ContextExtension initial) {ip : InsertPoint}
    (h : ip.InBounds initial.raw) : ip.InBounds extension.ctx.raw := by
  cases ip with
  | before op =>
    have hp := extension.preserves (.operation op) (by simpa using h)
    simpa using hp
  | atEnd block =>
    have hp := extension.preserves (.block block) (by simpa using h)
    simpa using hp

@[inline, grind]
def setType (extension : ContextExtension initial) (value : ValuePtr) (type : TypeAttr)
    (hv : value.InBounds extension.ctx.raw) : ContextExtension initial :=
  ⟨WfRewriter.setType extension.ctx value type hv, fun ptr hptr =>
    (WfRewriter.setType_inBounds_iff (ptr := ptr)).mpr (extension.preserves ptr hptr)⟩

@[inline, grind]
def replaceValue (extension : ContextExtension initial) (oldValue newValue : ValuePtr)
    (hold : oldValue.InBounds extension.ctx.raw) (hnew : newValue.InBounds extension.ctx.raw) :
    Option (ContextExtension initial) :=
  if hne : oldValue ≠ newValue then
    some ⟨WfRewriter.replaceValue extension.ctx oldValue newValue hne hold hnew, fun ptr hptr =>
      (WfRewriter.replaceValue_inBounds (ptr := ptr)).mpr (extension.preserves ptr hptr)⟩
  else none

@[grind .]
theorem replaceValue_inBounds_iff {extension result : ContextExtension initial}
    {oldValue newValue : ValuePtr} {hold : oldValue.InBounds extension.ctx.raw}
    {hnew : newValue.InBounds extension.ctx.raw} {ptr : GenericPtr}
    (heq : extension.replaceValue oldValue newValue hold hnew = some result) :
    ptr.InBounds result.ctx.raw ↔ ptr.InBounds extension.ctx.raw := by
  unfold replaceValue at heq
  split at heq <;> grind

@[inline, grind]
def pushOperand (extension : ContextExtension initial) (op : OperationPtr) (value : ValuePtr)
    (hop : op.InBounds extension.ctx.raw) (hv : value.InBounds extension.ctx.raw) :
    ContextExtension initial :=
  ⟨WfRewriter.pushOperand extension.ctx op value hop hv, fun ptr hptr =>
    WfRewriter.pushOperand_inBounds_mono (extension.preserves ptr hptr)⟩

@[inline, grind]
def replaceOperand (extension : ContextExtension initial) (operand : OpOperandPtr) (value : ValuePtr)
    (hoperand : operand.InBounds extension.ctx.raw) (hv : value.InBounds extension.ctx.raw) :
    ContextExtension initial :=
  ⟨WfRewriter.replaceOperand extension.ctx operand value hoperand hv, fun ptr hptr =>
    (WfRewriter.replaceOperand_inBounds_iff (ptr := ptr)).mpr (extension.preserves ptr hptr)⟩

@[inline]
def createOp (extension : ContextExtension initial) (code : OpInfo) (types : Array TypeAttr)
    (operands : Array ValuePtr) (successors : Array BlockPtr) (regions : Array RegionPtr)
    (properties : propertiesOf code) (ip : Option InsertPoint)
    (hoper : ∀ v ∈ operands, v.InBounds extension.ctx.raw := by grind)
    (hsucc : ∀ b ∈ successors, b.InBounds extension.ctx.raw := by grind)
    (hregions : ∀ r ∈ regions, r.InBounds extension.ctx.raw := by grind)
    (hip : ip.maybe InsertPoint.InBounds extension.ctx.raw := by grind) :
    Option (ContextExtension initial × OperationPtr) := do
  rlet! (ctx, op) ← WfRewriter.createOp extension.ctx code types operands successors regions properties ip
    hoper hsucc hregions hip
  return (⟨ctx, by
    intro ptr hp
    have h := extension.preserves ptr hp
    grind⟩, op)

@[grind →]
theorem createOp_context {extension result : ContextExtension initial}
    {code : OpInfo} {types : Array TypeAttr} {operands : Array ValuePtr}
    {successors : Array BlockPtr} {regions : Array RegionPtr} {properties : propertiesOf code}
    {ip : Option InsertPoint} {hoper : ∀ v ∈ operands, v.InBounds extension.ctx.raw}
    {hsucc : ∀ b ∈ successors, b.InBounds extension.ctx.raw}
    {hregions : ∀ r ∈ regions, r.InBounds extension.ctx.raw}
    {hip : ip.maybe InsertPoint.InBounds extension.ctx.raw}
    (heq : extension.createOp code types operands successors regions properties ip
      hoper hsucc hregions hip = some (result, op)) :
    WfRewriter.createOp extension.ctx code types operands successors regions properties ip
      hoper hsucc hregions hip = some (result.ctx, op) := by
  unfold createOp at heq
  grind

/-- A successful operation construction certifies every requested result index. -/
@[grind →]
theorem createOp_result_inBounds {extension result : ContextExtension initial}
    {code : OpInfo} {types : Array TypeAttr} {operands : Array ValuePtr}
    {successors : Array BlockPtr} {regions : Array RegionPtr} {properties : propertiesOf code}
    {ip : Option InsertPoint} {hoper : ∀ v ∈ operands, v.InBounds extension.ctx.raw}
    {hsucc : ∀ b ∈ successors, b.InBounds extension.ctx.raw}
    {hregions : ∀ r ∈ regions, r.InBounds extension.ctx.raw}
    {hip : ip.maybe InsertPoint.InBounds extension.ctx.raw}
    (heq : extension.createOp code types operands successors regions properties ip
      hoper hsucc hregions hip = some (result, op)) (hi : index < types.size) :
    (ValuePtr.opResult (op.getResult index)).InBounds result.ctx.raw := by
  have hcreate := createOp_context heq
  have hop := WfRewriter.createOp_new_inBounds op hcreate
  have hsize := OperationPtr.getNumResults!_WfRewriter_createOp (operation := op) hcreate
  exact (ValuePtr.inBounds_opResult _ _).mpr
    (OperationPtr.getResult_inBounds op hop index (by grind))

structure CreatedValueOf (oldBounds currentBounds : GenericPtr → Prop) where
  extension : ContextExtensionOf (OpInfo := OpInfo) oldBounds
  value : ValuePtr
  valueIn : value.InBounds extension.ctx.raw
  preservesCurrent : ∀ ptr, currentBounds ptr → ptr.InBounds extension.ctx.raw

abbrev CreatedValue (initial : WfIRContext OpInfo)
    (currentBounds : GenericPtr → Prop := fun ptr => ptr.InBounds initial.raw) :=
  CreatedValueOf (OpInfo := OpInfo) (fun ptr => ptr.InBounds initial.raw) currentBounds

/-- Create one certified result, optionally inserting its operation. -/
@[inline]
def createValue (extension : ContextExtension initial) (code : OpInfo) (type : TypeAttr)
    (operands : Array ValuePtr) (props : propertiesOf code) (ip : Option InsertPoint)
    (hoper : ∀ v ∈ operands, v.InBounds extension.ctx.raw := by grind)
    (hip : ip.maybe InsertPoint.InBounds extension.ctx.raw := by grind) :
    Option (CreatedValue initial (fun ptr => ptr.InBounds extension.ctx.raw)) := do
  rlet! (ctx, op) ← WfRewriter.createOp extension.ctx code #[type] operands #[] #[] props ip
  return {
    extension := ⟨ctx, by
      intro ptr hp
      have h := extension.preserves ptr hp
      grind⟩
    value := op.getResult 0
    valueIn := by
      apply (ValuePtr.inBounds_opResult _ _).mpr
      exact WfRewriter.createOp_result_inBounds (ctx := extension.ctx)
        (opType := code) (resultTypes := #[type]) (operands := operands)
        (blockOperands := #[]) (regions := #[]) (properties := props) (ip := ip)
        (hoper := hoper) (hblocks := by simp) (hregions := by simp) (hip := hip)
        (by grind) 0 (by simp)
    preservesCurrent := by intro ptr hp; grind }

structure CreatedBlockOf (oldBounds : GenericPtr → Prop) where
  extension : ContextExtensionOf (OpInfo := OpInfo) oldBounds
  block : BlockPtr
  blockIn : block.InBounds extension.ctx.raw

abbrev CreatedBlock (initial : WfIRContext OpInfo) :=
  CreatedBlockOf (OpInfo := OpInfo) (fun ptr => ptr.InBounds initial.raw)

@[inline]
def createBlock (extension : ContextExtension initial) (types : Array TypeAttr)
    (ip : Option BlockInsertPoint)
    (hip : ip.maybe BlockInsertPoint.InBounds extension.ctx.raw := by grind) :
    Option (CreatedBlock initial) := do
  rlet! (ctx, block) ← WfRewriter.createBlock extension.ctx types ip hip
  return {
    extension := ⟨ctx, by
      intro ptr hp
      have h := extension.preserves ptr hp
      grind⟩
    block
    blockIn := by grind }

end ContextExtension

namespace ContextExtensionOf
export ContextExtension (trans value_inBounds operation_inBounds block_inBounds operand_inBounds
  insertPoint_inBounds setType replaceValue pushOperand replaceOperand createOp createValue createBlock)
end ContextExtensionOf

end Veir
