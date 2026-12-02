module

public import Veir.Rewriter.WfRewriter
public import Veir.Rewriter.ContextExtension

import all Veir.Rewriter.WfRewriter.Basic

public section
namespace Veir

variable {OpInfo : Type} [HasOpInfo OpInfo]

/-- Local traversal state. The deletion log belongs to this traversal, not to the IR. -/
structure OperationScopeOf (oldOperations : OperationPtr → Prop) (oldBlocks : BlockPtr → Prop) where
  ctx : WfIRContext OpInfo
  deleted : Std.HashSet OperationPtr := {}
  survives : ∀ op, oldOperations op → op ∉ deleted → op.InBounds ctx.raw
  blocks : ∀ block : BlockPtr, oldBlocks block → block.InBounds ctx.raw

abbrev OperationScope (initial : WfIRContext OpInfo) :=
  OperationScopeOf (OpInfo := OpInfo) (fun op => op.InBounds initial.raw)
    (fun block => block.InBounds initial.raw)

namespace OperationScope

variable {initial : WfIRContext OpInfo}

@[inline]
def start (ctx : WfIRContext OpInfo) : OperationScope ctx :=
  ⟨ctx, {}, by grind, by grind⟩

/-- Apply a certified local construction without changing this traversal's deletion log. -/
@[inline, expose]
def extend (scope : OperationScope initial) (extension : ContextExtension scope.ctx) : OperationScope initial :=
  ⟨extension.ctx, scope.deleted, by
    intro op hop hnot
    have h := extension.preserves (.operation op) (by simpa using scope.survives op hop hnot)
    simpa using h, by
    intro block hblock
    have h := extension.preserves (.block block) (by simpa using scope.blocks block hblock)
    simpa using h⟩

@[simp, grind =]
theorem extend_ctx (scope : OperationScope initial) (extension : ContextExtension scope.ctx) :
    (scope.extend extension).ctx = extension.ctx := rfl

@[inline]
def createOp (scope : OperationScope initial) (code : OpInfo) (types : Array TypeAttr)
    (operands : Array ValuePtr) (successors : Array BlockPtr) (regions : Array RegionPtr)
    (properties : propertiesOf code) (ip : Option InsertPoint)
    (hoper : ∀ value ∈ operands, value.InBounds scope.ctx.raw := by grind)
    (hsucc : ∀ block ∈ successors, block.InBounds scope.ctx.raw := by grind)
    (hregions : ∀ region ∈ regions, region.InBounds scope.ctx.raw := by grind)
    (hip : ip.maybe InsertPoint.InBounds scope.ctx.raw := by grind) :
    Option (OperationScope initial × OperationPtr) := do
  rlet! (ctx, op) ← WfRewriter.createOp scope.ctx code types operands successors regions properties ip
    hoper hsucc hregions hip
  return (⟨ctx, scope.deleted, by
    intro candidate hcandidate hnot
    have hc := scope.survives candidate hcandidate hnot
    have : (GenericPtr.operation candidate).InBounds ctx.raw := by grind
    simpa using this, by
    intro block hblock
    have hb := scope.blocks block hblock
    have : (GenericPtr.block block).InBounds ctx.raw := by grind
    simpa using this⟩, op)

@[grind →]
theorem createOp_context {scope result : OperationScope initial}
    {code : OpInfo} {types : Array TypeAttr} {operands : Array ValuePtr}
    {successors : Array BlockPtr} {regions : Array RegionPtr} {properties : propertiesOf code}
    {ip : Option InsertPoint} {hoper : ∀ v ∈ operands, v.InBounds scope.ctx.raw}
    {hsucc : ∀ b ∈ successors, b.InBounds scope.ctx.raw}
    {hregions : ∀ r ∈ regions, r.InBounds scope.ctx.raw}
    {hip : ip.maybe InsertPoint.InBounds scope.ctx.raw}
    (heq : scope.createOp code types operands successors regions properties ip
      hoper hsucc hregions hip = some (result, op)) :
    WfRewriter.createOp scope.ctx code types operands successors regions properties ip
      hoper hsucc hregions hip = some (result.ctx, op) := by
  unfold createOp at heq
  grind

@[inline]
def eraseOp (scope : OperationScope initial) (op : OperationPtr)
    (hregions : ∀ hop : op.InBounds scope.ctx.raw, op.getNumRegions scope.ctx.raw hop = 0)
    (huses : ∀ hop : op.InBounds scope.ctx.raw, !op.hasUses scope.ctx.raw hop)
    (hop : op.InBounds scope.ctx.raw) : OperationScope initial :=
  ⟨WfRewriter.eraseOp scope.ctx op hregions huses hop, scope.deleted.insert op, by
    intro candidate hcandidate hnot
    have hne : candidate ≠ op := by grind
    have hc := scope.survives candidate hcandidate (by grind)
    exact WfRewriter.eraseOp_operation_inBounds hc hne, by
    intro block hblock
    have hb := scope.blocks block hblock
    have : (GenericPtr.block block).InBounds
        (WfRewriter.eraseOp scope.ctx op hregions huses hop).raw := by
      unfold WfRewriter.eraseOp
      exact (Rewriter.eraseOp_inBounds (.block block) (by trivial)).mpr (by simpa using hb)
    simpa using this⟩

@[inline]
def replaceOp (scope : OperationScope initial) (oldOp newOp : OperationPtr)
    (hold : oldOp.InBounds scope.ctx.raw) (hnew : newOp.InBounds scope.ctx.raw) :
    Except String (OperationScope initial) := do
  if hne : oldOp ≠ newOp then
    if hparent : (oldOp.getParent scope.ctx.raw).isSome = true then
      if hregions : oldOp.getNumRegions scope.ctx.raw = 0 then
        rlet some ctx := WfRewriter.replaceOp? scope.ctx oldOp newOp hne (fun _ => hparent) (fun _ => hregions) hold hnew
          | throw "unable to replace operation"
        return ⟨ctx, scope.deleted.insert oldOp, by
          intro candidate hc hn
          have hne : candidate ≠ oldOp := by grind
          have hin := scope.survives candidate hc (by grind)
          grind, by
          intro block hb
          have hin := scope.blocks block hb
          grind⟩
  throw "invalid operation replacement"

@[inline]
def moveOp (scope : OperationScope initial) (op : OperationPtr) (ip : InsertPoint)
    (hop : op.InBounds scope.ctx.raw) (hip : ip.InBounds scope.ctx.raw) :
    Except String (OperationScope initial) := do
  let detached := WfRewriter.detachOpIfAttached scope.ctx op hop
  have hop' : op.InBounds detached.raw := by grind
  have hip' : ip.InBounds detached.raw := by cases ip <;> grind
  rlet some inserted := WfRewriter.insertOp detached op ip hop' hip'
    | throw "unable to move operation"
  return ⟨inserted, scope.deleted, by
    intro candidate hc hn
    have h := scope.survives candidate hc hn
    grind, by
    intro block hb
    have h := scope.blocks block hb
    grind⟩

/-- Visit a snapshot of the original operations, skipping only locally recorded deletions. -/
@[inline]
def traverse (ctx : WfIRContext OpInfo) (acc : α)
    (visit : (scope : OperationScope ctx) → (op : OperationPtr) → op.InBounds ctx.raw →
      op.InBounds scope.ctx.raw → α → Except String (OperationScope ctx × α))
    (operations : Array {op : OperationPtr // op.InBounds ctx.raw} := ctx.raw.operationPtrs) :
    Except String (OperationScope ctx × α) := do
  let mut state := (start ctx, acc)
  for op in operations do
    if hnot : op.val ∉ (state : OperationScope ctx × α).1.deleted then
      state ← visit state.1 op.val op.property (state.1.survives op.val op.property hnot) state.2
  return state

/-- Recover a retained root using the local deletion log and its original certificate. -/
@[inline]
def finish (scope : OperationScope initial) (root : OperationPtr) (hroot : root.InBounds initial.raw) :
    Except String {ctx : WfIRContext OpInfo // root.InBounds ctx.raw} :=
  if hnot : root ∉ scope.deleted then
    .ok ⟨scope.ctx, scope.survives root hroot hnot⟩
  else .error "the traversal deleted its root operation"

end OperationScope
end Veir
