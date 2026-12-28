module

public import Veir.Rewriter.WfRewriter
public import Veir.GlobalOpInfo
public import Veir.Analysis.DominanceFrontier

import Veir.Interfaces.ConstantLikeInterfaces
import Veir.Interfaces.RegionKindInterfaces

/-!
# Scalar allocation promotion

Promote integer allocas of one element in an SSACFG region, with direct,
nonvolatile accesses matching the allocated type. Under the current memory
model, checking the pointer's uses does not rule out accesses through other
pointers. Correctness also requires a justification for removing the allocation.
-/

public section

namespace Veir.Mem2Reg

private def blockOperations (ctx : IRContext OpCode) (block : BlockPtr) :
    Array OperationPtr := Id.run do
  let mut result := #[]
  let mut next := block.getFirstOp! ctx
  while let some op := next do
    result := result.push op
    next := op.getNextOp! ctx
  return result

/-- Check an entry-block allocation and its direct load/store uses in the same
region and return the entry block. Initialisation is checked separately. -/
private def analyseSlot? (ctx : WfIRContext OpCode) (region : RegionPtr)
    (allocation : OperationPtr) : Option BlockPtr := do
  guard (region.InBounds ctx.raw ∧ allocation.InBounds ctx.raw)
  guard (region.hasSSADominance ctx)
  let block ← region.getFirstBlock! ctx.raw
  guard (allocation.getParent! ctx.raw = some block)
  guard (allocation.getOpType! ctx.raw = .llvm .alloca)
  guard (allocation.getNumOperands! ctx.raw = 1 ∧ allocation.getNumResults! ctx.raw = 1)
  let properties := allocation.getProperties! ctx.raw Llvm.alloca
  guard (!properties.inalloca)
  let .integerType type := properties.elem_type.val | none
  guard ([8, 16, 32, 64].contains type.bitwidth)
  let some (.int _ (.val count)) :=
    (allocation.getOperand! ctx.raw 0).constantValue ctx.raw | none
  guard (count.toNat = 1)
  let pointer : ValuePtr := allocation.getResult 0
  let mut next := pointer.getFirstUse! ctx.raw
  while let some use := next do
    let owner := use.getOwner! ctx.raw
    guard (owner.getParentRegion! ctx.raw = some region)
    match owner.getOpType! ctx.raw with
    | .llvm .load =>
      guard (use.index = 0 ∧ owner.getOperands! ctx.raw = #[pointer])
      guard (owner.getResultTypes! ctx.raw = #[properties.elem_type])
      let load := owner.getProperties! ctx.raw Llvm.load
      guard (!load.volatile_ ∧ load.syncscope.isNone)
    | .llvm .store =>
      guard (use.index = 1 ∧ owner.getNumOperands! ctx.raw = 2)
      guard ((owner.getOperand! ctx.raw 0).getType! ctx.raw = properties.elem_type)
      let store := owner.getProperties! ctx.raw Llvm.store
      guard (!store.volatile_ ∧ store.syncscope.isNone)
    | _ => none
    next := use.getNextUse! ctx.raw
  return block

/-- Check the single-block restrictions and collect the operations before
forwarding erases any loads. Each load from the allocation must follow a store. -/
private def singleBlockOperations? (ctx : WfIRContext OpCode) (block : BlockPtr)
    (pointer : ValuePtr) : Option (Array OperationPtr) := do
  guard (block.getNextBlock! ctx.raw = none)
  let operations := blockOperations ctx.raw block
  let mut initialised := false
  for op in operations do
    guard (op.getNumRegions! ctx.raw = 0 ∧ op.getNumSuccessors! ctx.raw = 0)
    let opType := op.getOpType! ctx.raw
    guard ((HasOpInfo.callOpInterface? opType).isNone)
    -- Intrinsic calls do not implement the ordinary call interface.
    guard (opType ≠ .llvm .call_intrinsic)
    match opType with
    | .llvm .store =>
      if op.getOperand! ctx.raw 1 = pointer then initialised := true
    | .llvm .load =>
      if op.getOperand! ctx.raw 0 = pointer then guard initialised
    | _ => pure ()
  guard initialised
  return operations

/-- Forward loads from the incoming value or the most recent store, and return
the value available at block exit. Read store operands from the updated context,
since they may refer to an earlier load. -/
private def forwardBlock (ctx : WfIRContext OpCode) (pointer : ValuePtr)
    (operations : Array OperationPtr) (incoming : Option ValuePtr) :
    Option (WfIRContext OpCode × Option ValuePtr) := do
  let mut ctx := ctx
  let mut current := incoming
  for op in operations do
    match op.getOpType! ctx.raw with
    | .llvm .store =>
      if op.getOperand! ctx.raw 1 = pointer then
        current := some (op.getOperand! ctx.raw 0)
    | .llvm .load =>
      if op.getOperand! ctx.raw 0 = pointer then
        let value ← current
        ctx := WfRewriter.replaceValue! ctx (op.getResult 0) value
        ctx := WfRewriter.eraseOp! ctx op
    | _ => pure ()
  return (ctx, current)

/-- Remove the remaining stores and the allocation. Collect the stores before
erasing them, since erasure changes the pointer's use list. -/
private def eraseSlot? (ctx : WfIRContext OpCode) (allocation : OperationPtr) :
    Option (WfIRContext OpCode) := do
  let pointer : ValuePtr := allocation.getResult 0
  let mut stores := #[]
  let mut next := pointer.getFirstUse! ctx.raw
  while let some use := next do
    let owner := use.getOwner! ctx.raw
    guard (owner.getOpType! ctx.raw = .llvm .store ∧ use.index = 1)
    stores := stores.push owner
    next := use.getNextUse! ctx.raw
  let mut ctx := ctx
  for store in stores do
    ctx := WfRewriter.eraseOp! ctx store
  return WfRewriter.eraseOp! ctx allocation

/-- Promote one initialised i8/i16/i32/i64 allocation in a single-block SSACFG
region with no calls, successors or nested regions. The input must be verified.
Return a changed flag with the context, or `none` if forwarding or cleanup fails.
Unsupported allocations, uses or block shapes return `(false, ctx)`. -/
def promoteSingleBlock? (ctx : WfIRContext OpCode) (region : RegionPtr)
    (allocation : OperationPtr) : Option (Bool × WfIRContext OpCode) := do
  let some block := analyseSlot? ctx region allocation | return (false, ctx)
  let pointer : ValuePtr := allocation.getResult 0
  let some operations := singleBlockOperations? ctx block pointer | return (false, ctx)
  let (ctx, _) ← forwardBlock ctx pointer operations none
  let ctx ← eraseSlot? ctx allocation
  return (true, ctx)

private structure CFGPromotionPlan where
  blocks : Array BlockPtr
  mergeBlocks : Array BlockPtr
  children : Std.HashMap BlockPtr (Array BlockPtr)

/-- Check the reachable CFG and every edge that will need a new operand before mutation. -/
private def prepareCFG? (ctx : WfIRContext OpCode) (region : RegionPtr)
    (entry : BlockPtr) (pointer : ValuePtr) (dfCtx : DataFlowContext) : Option CFGPromotionPlan := do
  let frontier := DominanceFrontier.compute region dfCtx ctx
  let blocks := frontier.blocks
  guard (blocks.contains entry)
  let mut definingBlocks := #[]
  let mut children : Std.HashMap BlockPtr (Array BlockPtr) := {}
  for block in blocks do
    if block ≠ entry then
      let parent ← block.getIDom? dfCtx
      guard (parent ≠ block ∧ blocks.contains parent)
      children := children.insert parent ((children[parent]?.getD #[]).push block)
    let mut initialised := false
    for op in blockOperations ctx.raw block do
      guard (op.getNumRegions! ctx.raw = 0)
      let opType := op.getOpType! ctx.raw
      guard ((HasOpInfo.callOpInterface? opType).isNone ∧ opType ≠ .llvm .call_intrinsic)
      if op.getNumSuccessors! ctx.raw ≠ 0 then
        guard ([.cf .br, .cf .cond_br, .llvm .br, .llvm .cond_br].contains opType)
      match opType with
      | .llvm .store =>
        if op.getOperand! ctx.raw 1 = pointer then
          definingBlocks := definingBlocks.push block
          initialised := true
      | .llvm .load =>
        if block = entry ∧ op.getOperand! ctx.raw 0 = pointer then guard initialised
      | _ => pure ()
    if block = entry then guard initialised
  let mut nextUse := pointer.getFirstUse! ctx.raw
  while let some use := nextUse do
    let block ← (use.getOwner! ctx.raw).getParent! ctx.raw
    guard (block.isReachable dfCtx)
    nextUse := use.getNextUse! ctx.raw
  let mergeBlocks := frontier.iterated definingBlocks
  for block in mergeBlocks do
    guard (block ≠ entry)
    let mut nextEdge := block.getFirstUse! ctx.raw
    while let some edge := nextEdge do
      let branch := edge.getOwner! ctx.raw
      let parent ← branch.getParent! ctx.raw
      guard (parent.isReachable dfCtx ∧ parent.getParent! ctx.raw = some region)
      guard (parent.getLastOp! ctx.raw = some branch)
      guard ([.cf .br, .cf .cond_br, .llvm .br, .llvm .cond_br].contains
        (branch.getOpType! ctx.raw))
      nextEdge := edge.getNextUse! ctx.raw
  return { blocks, mergeBlocks, children }

/-- Thread the slot through one merge block, retaining memory as the source of its value. -/
private def threadBlock? (ctx : WfIRContext OpCode) (block : BlockPtr)
    (pointer : ValuePtr) (type : TypeAttr) : Option (WfIRContext OpCode × ValuePtr) := do
  let mut branches := #[]
  let mut next := block.getFirstUse! ctx.raw
  while let some edge := next do
    let branch := edge.getOwner! ctx.raw
    if !branches.contains branch then branches := branches.push branch
    next := edge.getNextUse! ctx.raw
  let mut ctx := ctx
  let mut incoming : Std.HashMap OperationPtr ValuePtr := {}
  for branch in branches do
    let (updated, load) ← WfRewriter.createOp! ctx Llvm.load #[type] #[pointer] #[] #[]
      { (default : LoadProperties) with alignment := IntegerAttr.mk 1 (IntegerType.signless 64) }
      (some (.before branch))
    ctx := updated
    incoming := incoming.insert branch (load.getResult 0)
  let (updated, argument) := WfRewriter.appendBlockArgument? ctx block type (fun edge => incoming[edge.op]?)
  let some argument := argument | none
  let (updated, _) ← WfRewriter.createOp! updated Llvm.store #[] #[.blockArgument argument, pointer] #[] #[]
    { (default : StoreProperties) with alignment := IntegerAttr.mk 1 (IntegerType.signless 64) }
    (some (InsertPoint.atStart! block updated.raw))
  return (updated, .blockArgument argument)

/-- Visit each dominator-tree child with its parent's outgoing value. Siblings share the incoming
value, but not the value left by a previously visited sibling. -/
private def forwardCFG? (ctx : WfIRContext OpCode) (entry : BlockPtr) (pointer : ValuePtr)
    (plan : CFGPromotionPlan) (arguments : Std.HashMap BlockPtr ValuePtr) :
    Option (WfIRContext OpCode) := do
  let mut ctx := ctx
  let mut worklist : Array (BlockPtr × Option ValuePtr) := #[(entry, none)]
  let mut visited : Std.HashSet BlockPtr := {}
  for _ in [:plan.blocks.size] do
    let some (block, incoming) := worklist.back? | break
    worklist := worklist.pop
    guard (!visited.contains block)
    visited := visited.insert block
    let incoming := if let some argument := arguments[block]? then some argument else incoming
    let (updated, outgoing) ← forwardBlock ctx pointer (blockOperations ctx.raw block) incoming
    ctx := updated
    for child in plan.children[block]?.getD #[] do
      worklist := worklist.push (child, outgoing)
  guard (worklist.isEmpty ∧ visited.size = plan.blocks.size)
  return ctx

/-- Promote an initialised scalar allocation using IDF placement and dominator-tree forwarding.
The input must be verified and `dfCtx` must describe the current CFG. Unsupported candidates are
left unchanged. Forwarding and cleanup failures return `none`. -/
def promote? (ctx : WfIRContext OpCode) (region : RegionPtr)
    (allocation : OperationPtr) (dfCtx : DataFlowContext) : Option (Bool × WfIRContext OpCode) := do
  let some entry := analyseSlot? ctx region allocation | return (false, ctx)
  if (entry.getNextBlock! ctx.raw).isNone then
    return ← promoteSingleBlock? ctx region allocation
  let pointer : ValuePtr := allocation.getResult 0
  let some plan := prepareCFG? ctx region entry pointer dfCtx | return (false, ctx)
  let type := (allocation.getProperties! ctx.raw Llvm.alloca).elem_type
  let mut ctx := ctx
  let mut arguments : Std.HashMap BlockPtr ValuePtr := {}
  for block in plan.mergeBlocks do
    let (updated, argument) ← threadBlock? ctx block pointer type
    ctx := updated
    arguments := arguments.insert block argument
  let updated ← forwardCFG? ctx entry pointer plan arguments
  let updated ← eraseSlot? updated allocation
  return (true, updated)

end Veir.Mem2Reg
