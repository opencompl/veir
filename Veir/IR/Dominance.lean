module

public import Veir.Analysis.DominanceAnalysis
public import Veir.Interfaces.RegionKindInterfaces

public section

namespace Veir

open Std (HashSet)

variable {bounds : LatticeAnchor → Prop}

/--
Normalize an insertion point into `region` by walking outward through enclosing
operations until the point lies in a block directly contained in `region`.

If `point` already lies in `region`, it is returned unchanged. If the walk
escapes the IR hierarchy before reaching `region`, return `none`.
-/
private partial def normalizeInsertPoint
    (region : RegionPtr)
    (point : InsertPoint)
    (irCtx : WfIRContext OpCode)
    (hpoint : point.InBounds irCtx.raw) :
    Option {point : InsertPoint // point.InBounds irCtx.raw} := do
  rlet some block := point.block irCtx.raw hpoint | none
  have hblock : block.InBounds irCtx.raw := by grind
  if block.getParent irCtx.raw hblock = some region then
    return ⟨point, hpoint⟩
  rlet some parentRegion := block.getParent irCtx.raw hblock | none
  have hregion : parentRegion.InBounds irCtx.raw := by grind
  rlet some parentOp := parentRegion.getParent irCtx.raw hregion | none
  normalizeInsertPoint region (.before parentOp) irCtx (by grind)

/--
Check dominance between two blocks that are already known
to lie in the same region.

This follows the immediate dominator chain from `block` upward until it either
reaches `dominator` or the chain ends.
-/
private def BlockPtr.dominatesWithinRegion
    (dominator block : BlockPtr)
    (dfCtx : DataFlowContext bounds) : Bool := Id.run do
  if dominator = block then
    return true
  -- Preserve the convention that reachable blocks dominate unreachable ones.
  if (block.getIDom? dfCtx).isNone then
    return true
  if (dominator.getIDom? dfCtx).isNone then
    return false
  let mut current := block
  while current ≠ dominator do
    let some immediateDominator := current.getIDom? dfCtx
      | return false
    if immediateDominator = current then
      return false
    current := immediateDominator
  true


/--
Check dominance between two operations that are already known 
to lie in the same block.

Iterates from `dominator` down the block until it either reaches 
`op` or reaches the end of the block.
-/
private def OperationPtr.dominatesWithinBlock
    (dominator op : OperationPtr)
    (irCtx : WfIRContext OpCode) (hdom : dominator.InBounds irCtx.raw) : Bool := Id.run do
  let mut current : {ptr : Option OperationPtr // ptr.maybe OperationPtr.InBounds irCtx.raw} :=
    ⟨some dominator, by grind⟩
  while hc : current.val.isSome do
    let operation := current.val.get hc
    have hop : operation.InBounds irCtx.raw := by grind
    if operation = op then
      return true
    current := ⟨operation.getNextOp irCtx.raw hop, by grind⟩
  false

/--
The position of every operation within its block.

Comparing two positions orders two operations of the same block without walking
the block between them. The positions are only valid as long as the IR is not
modified.
-/
def WfIRContext.opPositions (irCtx : WfIRContext OpCode) :
    Std.HashMap OperationPtr Nat := Id.run do
  let mut positions := Std.HashMap.emptyWithCapacity irCtx.raw.operations.size
  for block in irCtx.raw.blockPtrs do
    let mut position := 0
    let mut current : {ptr : Option OperationPtr // ptr.maybe OperationPtr.InBounds irCtx.raw} :=
      ⟨block.val.getFirstOp irCtx.raw block.property, by grind⟩
    while ho : current.val.isSome do
      let op := current.val.get ho
      have hop : op.InBounds irCtx.raw := by grind
      positions := positions.insert op position
      position := position + 1
      current := ⟨op.getNextOp irCtx.raw hop, by grind⟩
  return positions

namespace InsertPoint

/--
Check dominance between two points that are already known
to lie in the same block.

Two operations are ordered by `positions` if it is given (see
`WfIRContext.opPositions`), and by walking the block otherwise.
-/
private def dominatesWithinBlock
    (dominator point : InsertPoint)
    (irCtx : WfIRContext OpCode)
    (positions : Option (Std.HashMap OperationPtr Nat))
    (hdom : dominator.InBounds irCtx.raw) : Bool := Id.run do
  if dominator = point then
    return true
  match hdominator : dominator, hpoint : point with
    | .before dominatorOp, .before op =>
        match positions with
        | some positions => decide (positions[dominatorOp]! ≤ positions[op]!)
        | none => dominatorOp.dominatesWithinBlock op irCtx (by grind)
    | .before _, .atEnd _ =>
        true
    | .atEnd _, _ =>
        false

/--
Proper dominance query between two insertion points.

If `point` lies in a nested region outside the region containing `dominator`, it
is normalized into the dominator's region by replacing it with the enclosing
operation position. Once both insertion points lie in the same region,
dominance is decided by same block insertion point order or by block
dominance.

In a graph region there is no ordering between points, so every point in the
region properly dominates every other, including itself.

If `enclosingOk` is set, `dominator` properly dominates `point` when it encloses
it. Callers checking that a definition dominates a use pass `false`, since an
operation's results are not available inside its own regions.

`positions`, if given, orders operations of the same block, as in
`InsertPoint.dominatesWithinBlock`.
-/
private def properlyDominates
    (dominator : InsertPoint)
    (point : InsertPoint)
    (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode)
    (enclosingOk : Bool := true)
    (positions : Option (Std.HashMap OperationPtr Nat) := none)
    (hdom : dominator.InBounds irCtx.raw := by grind)
    (hpoint : point.InBounds irCtx.raw := by grind) : Bool := Id.run do
  rlet some dominatorBlock := dominator.block irCtx.raw | return false
  rlet some dominatorRegion := dominatorBlock.getParent irCtx.raw | return false
  let hasSSADominance := dominatorRegion.hasSSADominance irCtx

  if dominator = point then
    return !hasSSADominance

  -- If the point does not lie in the same region as `dominator`, scoot up
  -- the point's region tree until we find a location in the dominator's
  -- region that encloses it. If this fails, then we know `dominator`
  -- doesn't properly dominate the point.
  let some normalized := normalizeInsertPoint dominatorRegion point irCtx hpoint
    | return false
  let point := normalized.val
  have hnormalized : point.InBounds irCtx.raw := normalized.property
  let some pointBlock := point.block irCtx.raw
    | return false

  if dominator = point then
    return enclosingOk || !hasSSADominance

  if dominatorBlock = pointBlock then
    return !hasSSADominance || dominator.dominatesWithinBlock point irCtx positions hdom
  else
    return dominatorBlock.dominatesWithinRegion pointBlock dfCtx

/--
Dominance query between two insertion points.

A point always dominates itself. Otherwise this is the same query as
`InsertPoint.properlyDominates`.
-/
private def dominates
    (dominator : InsertPoint)
    (point : InsertPoint)
    (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode)
    (positions : Option (Std.HashMap OperationPtr Nat) := none)
    (hdom : dominator.InBounds irCtx.raw := by grind)
    (hpoint : point.InBounds irCtx.raw := by grind) : Bool :=
  dominator = point || dominator.properlyDominates point dfCtx irCtx (positions := positions)


end InsertPoint

namespace BlockPtr

/--
Immediate dominator for the block entry, if the dominance analysis has
initialized this block's region.
-/
def immediateDominator?
    [FactSpec .dominator]
    (block : BlockPtr)
    (dfCtx : DataFlowContext bounds) : Option BlockPtr :=
  block.getIDom? dfCtx

/--
Dominance query between two blocks, where a block dominates itself.
-/
def dominates
    [FactSpec .dominator]
    (dominator block : BlockPtr)
    (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode)
    (hdom : dominator.InBounds irCtx.raw := by grind)
    (hblock : block.InBounds irCtx.raw := by grind) : Bool :=
  (InsertPoint.atStart dominator irCtx.raw hdom).dominates
    (InsertPoint.atStart block irCtx.raw) dfCtx irCtx

/--
Proper dominance query between two blocks. A block does not properly dominate
itself in an SSACFG region, while the sole block of a graph region properly
dominates itself.
-/
def properlyDominates
    [FactSpec .dominator]
    (dominator block : BlockPtr)
    (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode)
    (hdom : dominator.InBounds irCtx.raw := by grind)
    (hblock : block.InBounds irCtx.raw := by grind) : Bool :=
  (InsertPoint.atStart dominator irCtx.raw hdom).properlyDominates
    (InsertPoint.atStart block irCtx.raw) dfCtx irCtx

end BlockPtr

namespace OperationPtr

/--
Dominance query between two operations, where an operation dominates itself.
-/
def dominates
    (dominator op : OperationPtr)
    (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode)
    (hdom : dominator.InBounds irCtx.raw := by grind)
    (hop : op.InBounds irCtx.raw := by grind) : Bool :=
  (InsertPoint.before dominator).dominates (InsertPoint.before op) dfCtx irCtx

/--
Proper dominance query between two operations. An operation does not properly
dominate itself in an SSACFG region, while operations in a graph region properly
dominate every operation in the same block, including themselves.

`positions`, if given, orders operations of the same block, as in
`InsertPoint.dominatesWithinBlock`.
-/
def properlyDominates
    (dominator op : OperationPtr)
    (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode)
    (enclosingOk : Bool := true)
    (positions : Option (Std.HashMap OperationPtr Nat) := none)
    (hdom : dominator.InBounds irCtx.raw := by grind)
    (hop : op.InBounds irCtx.raw := by grind) : Bool :=
  (InsertPoint.before dominator).properlyDominates (InsertPoint.before op) dfCtx irCtx
    enclosingOk positions

/-- Collect certified nested operations in reverse postorder. Unreachable blocks are omitted.
Cached pointers supply ranks only: IR reads follow certified region/block links, never
unchecked pointers stored in analysis facts. -/
partial def opsInDominanceOrder
    (op : OperationPtr)
    (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode)
    (hop : op.InBounds irCtx.raw := by grind) :
    Array {nested : OperationPtr // nested.InBounds irCtx.raw} := Id.run do
  let mut ops := #[]
  for region in (op.getRegions irCtx.raw hop).attach do
    have hr := OperationPtr.getRegions_inBounds irCtx.wellFormed.inBounds hop region.property
    let firstBlock := region.val.getFirstBlock irCtx.raw hr
    let mut ranks : Std.HashMap BlockPtr Nat := {}
    let mut rankedBlock := firstBlock
    while let some block := rankedBlock do
      let some fact := block.getDominatorFact? dfCtx | break
      ranks := ranks.insert block ranks.size
      rankedBlock := fact.nextInReversePostOrder
    let mut blocks : Array (Nat × {block : BlockPtr // block.InBounds irCtx.raw}) := #[]
    let mut currentBlock : {ptr : Option BlockPtr // ptr.maybe BlockPtr.InBounds irCtx.raw} :=
      ⟨firstBlock, by grind⟩
    while hb : currentBlock.val.isSome do
      let block := currentBlock.val.get hb
      have hblock : block.InBounds irCtx.raw := by grind
      if let some rank := ranks[block]? then
        blocks := blocks.push (rank, ⟨block, hblock⟩)
      currentBlock := ⟨block.getNextBlock irCtx.raw hblock, by grind⟩
    for (_, block) in blocks.qsort (fun left right => left.1 < right.1) do
      let mut currentOp : {ptr : Option OperationPtr // ptr.maybe OperationPtr.InBounds irCtx.raw} :=
        ⟨block.val.getFirstOp irCtx.raw block.property, by grind⟩
      while ho : currentOp.val.isSome do
        let innerOp := currentOp.val.get ho
        have hinner : innerOp.InBounds irCtx.raw := by grind
        ops := ops.push ⟨innerOp, hinner⟩
        ops := ops ++ innerOp.opsInDominanceOrder dfCtx irCtx hinner
        currentOp := ⟨innerOp.getNextOp irCtx.raw hinner, by grind⟩
  return ops

end OperationPtr

namespace ValuePtr

/--
Does the definition of `value` properly dominate the use of it by `op`?

`positions` must be `irCtx.opPositions`, so that operations of the same block
are ordered without walking the block.
-/
def properlyDominatesUse
    (value : ValuePtr)
    (op : OperationPtr)
    (dfCtx : DataFlowContext bounds)
    (positions : Std.HashMap OperationPtr Nat)
    (irCtx : WfIRContext OpCode)
    (hvalue : value.InBounds irCtx.raw := by grind)
    (hop : op.InBounds irCtx.raw := by grind) : Bool :=
  match value with
  | .opResult result =>
      result.op.properlyDominates op dfCtx irCtx (enclosingOk := false)
        (positions := some positions)
  | .blockArgument argument =>
      (InsertPoint.atStart argument.block irCtx.raw).dominates (.before op) dfCtx irCtx
        (positions := some positions)

end ValuePtr

end Veir
