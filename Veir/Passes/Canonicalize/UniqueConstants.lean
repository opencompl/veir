module

public import Veir.Pass
import Veir.Rewriter.WfRewriter
import Veir.Rewriter.OperationScope
import Veir.Interfaces.RegionIsolationInterfaces

/-!
  # Constant uniquing

  Deduplicate constant-like operations and hoist the survivors to the top of
  their scope.

  The scope of a constant is the nearest enclosing region whose owner is
  `IsolatedFromAbove` or unregistered, since hoisting out of an unregistered
  operation could introduce an illegal capture. Constants with no such scope
  are left alone.
-/

namespace Veir
namespace UniqueConstants

structure Key where
  /-- The constant's opcode together with the properties holding its value. -/
  kind : OpKind OpCode
  resultType : TypeAttr
  scope : RegionPtr
deriving DecidableEq, BEq, Hashable

/--
The constant-like operations nested (at any depth) under `op`, in program
order, appended to `acc`. `op` itself is not included.
-/
partial def nestedConstantOps (op : OperationPtr) (ctx : IRContext OpCode)
    (acc : Array OperationPtr := #[]) (hctx : ctx.FieldsInBounds := by grind)
    (hop : op.InBounds ctx := by grind) : Array OperationPtr := Id.run do
  let mut acc := acc
  for ⟨region, hmem⟩ in (op.getRegions ctx hop).attach do
    have hregion : region.InBounds ctx := by grind
    let mut blocks : {next : Option BlockPtr // next.maybe BlockPtr.InBounds ctx} :=
      ⟨region.getFirstBlock ctx hregion, by grind⟩
    while hb : blocks.val.isSome do
      let block := blocks.val.get hb
      have hblock : block.InBounds ctx := by grind
      let mut children : {next : Option OperationPtr // next.maybe OperationPtr.InBounds ctx} :=
        ⟨block.getFirstOp ctx hblock, by grind⟩
      while hi : children.val.isSome do
        let inner := children.val.get hi
        have hinner : inner.InBounds ctx := by grind
        if (inner.getOpType ctx hinner).isConstantLike then
          acc := acc.push inner
        acc := nestedConstantOps inner ctx acc hctx hinner
        children := ⟨inner.getNextOp ctx hinner, by grind⟩
      blocks := ⟨block.getNextBlock ctx hblock, by grind⟩
  return acc

private def hoistPoint (ctx : WfIRContext OpCode)
    (region : {region : RegionPtr // region.InBounds ctx.raw})
    (last : Option {op : OperationPtr // op.InBounds ctx.raw}) :
    Option {ip : InsertPoint // ip.InBounds ctx.raw} := do
  match last with
  | some last =>
    match hnext : last.val.getNextOp ctx.raw last.property with
    | some next => return ⟨.before next, by grind⟩
    | none =>
      rlet! parent ← last.val.getParent ctx.raw last.property
      return ⟨.atEnd parent, by grind⟩
  | none =>
    rlet! first ← region.val.getFirstBlock ctx.raw region.property
    have hfirst : first.InBounds ctx.raw := by grind
    return ⟨InsertPoint.atStart first ctx.raw hfirst, by grind⟩

/-- Unique and hoist every constant-like operation nested under `top`. -/
public def run (ctx : WfIRContext OpCode) (top : OperationPtr)
    (htop : top.InBounds ctx.raw := by grind) :
    Except String {ctx' : WfIRContext OpCode // top.InBounds ctx'.raw} := do
  let positions := (nestedConstantOps top ctx.raw).zipIdx.foldl
    (fun (map : Std.HashMap OperationPtr Nat) (op, i) => map.insert op i) {}
  let scheduled := ctx.raw.operationPtrs.filterMap fun op => positions[op.val]?.map fun i => (i, op)
  let ordered := (scheduled.qsort (fun a b => a.1 < b.1)).map (·.2)
  let initial := (({} : Std.HashMap Key {op : OperationPtr // op.InBounds ctx.raw}),
    ({} : Std.HashMap RegionPtr {op : OperationPtr // op.InBounds ctx.raw}))
  let (state, _) ← OperationScope.traverse ctx initial (operations := ordered)
      fun state op hinitial hop (canonical, lastHoisted) => do
    let code := op.getOpType state.ctx.raw hop
    let some parent := op.getParentRegion state.ctx.raw hop (by grind)
      | return (state, (canonical, lastHoisted))
    let some region := parent.val.nearestPossiblyIsolatedScopeBounded? state.ctx parent.property
      | return (state, (canonical, lastHoisted))
    rlet true := decide (0 < op.getNumResults state.ctx.raw hop)
      | return (state, (canonical, lastHoisted))
    let key : Key := {
      kind := ⟨code, op.getProperties state.ctx.raw code hop (by grind)⟩
      resultType := (op.getResult 0 : ValuePtr).getType state.ctx.raw
      scope := region.val }
    if let some existing := canonical[key]? then
      if hnot : existing.val ∉ state.deleted then
        have hexisting := state.survives existing.val existing.property hnot
        let next ← state.replaceOp op existing.val hop hexisting
        return (next, (canonical, lastHoisted))
    let canonical := canonical.insert key ⟨op, hinitial⟩
    let last : Option {op : OperationPtr // op.InBounds state.ctx.raw} := do
      let last ← lastHoisted[region.val]?
      if hnot : last.val ∉ state.deleted then
        return ⟨last.val, state.survives last.val last.property hnot⟩
      else none
    let some ip := hoistPoint state.ctx region last
      | throw "unable to find the constant hoisting point"
    let lastHoisted := lastHoisted.insert region.val ⟨op, hinitial⟩
    let next ← if ip.val ≠ .before op then state.moveOp op ip.val hop ip.property else pure state
    return (next, (canonical, lastHoisted))
  state.finish top htop

end UniqueConstants
end Veir
