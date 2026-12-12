module

public import Veir.Rewriter.WfRewriter.Basic

public section
namespace Veir

private structure BranchOperandUpdate (OpInfo : Type) [HasOpInfo OpInfo] where
  branch : OperationPtr
  opCode : OpInfo
  properties : propertiesOf opCode
  operands : Array ValuePtr

/-- Compute all branch updates before changing the block signature. -/
private def prepareBlockArgument? {OpInfo : Type} [HasOpInfo OpInfo]
    (ctx : WfIRContext OpInfo) (block : BlockPtr) (type : TypeAttr)
    (incoming : BlockOperandPtr → Option ValuePtr) : Option (Array (BranchOperandUpdate OpInfo)) := do
  guard (block.InBounds ctx.raw)
  let region ← block.getParent! ctx.raw
  guard (region.getFirstBlock! ctx.raw ≠ some block)
  let count := block.getNumArguments! ctx.raw
  let mut owners : Array OperationPtr := #[]
  let mut next := block.getFirstUse! ctx.raw
  while let some edge := next do
    let branch := edge.getOwner! ctx.raw
    let parent ← branch.getParent! ctx.raw
    guard (parent.getParent! ctx.raw = some region)
    guard (parent.getLastOp! ctx.raw = some branch)
    if !owners.contains branch then owners := owners.push branch
    next := edge.getNextUse! ctx.raw
  let mut updates := #[]
  for branch in owners do
    let opCode := branch.getOpType! ctx.raw
    let interface ← HasOpInfo.branchOpInterface? opCode
    let mut properties := branch.getProperties! ctx.raw opCode
    let mut operands := branch.getOperands! ctx.raw
    for (successor, index) in (branch.getSuccessors! ctx.raw).zipIdx do
      if successor = block then
        let value ← incoming { op := branch, index := index }
        guard (value.InBounds ctx.raw ∧ value.getType! ctx.raw = type)
        let forwarded ← interface.getSuccessorOperandsImpl? properties operands index
        guard (forwarded.forwardedOperands.size = count)
        let (newProperties, newOperands) ← interface.setSuccessorOperandsImpl?
          properties operands index (forwarded.forwardedOperands.push value)
        properties := newProperties
        operands := newOperands
    guard (branch.getNumOperands! ctx.raw ≤ operands.size)
    guard (∀ value ∈ operands, value.InBounds ctx.raw)
    updates := updates.push { branch, opCode, properties, operands }
  return updates

/-- Append an argument to a non-entry block and pass `incoming` on each incoming edge.
Return the unchanged context and `none` if an incoming value or branch update is unsupported.
Every successor occurrence is updated, including duplicate destinations. The caller must ensure
that each incoming value dominates its branch. -/
def WfRewriter.appendBlockArgument? {OpInfo : Type} [HasOpInfo OpInfo]
    (ctx : WfIRContext OpInfo) (block : BlockPtr) (type : TypeAttr)
    (incoming : BlockOperandPtr → Option ValuePtr) : WfIRContext OpInfo × Option BlockArgumentPtr := Id.run do
  let some updates := prepareBlockArgument? ctx block type incoming | return (ctx, none)
  if bounded : block.InBounds ctx.raw then
    let argument := block.nextArgument ctx.raw bounded
    let mut ctx := WfRewriter.pushBlockArgument ctx block type bounded
    for update in updates do
      let count := update.branch.getNumOperands! ctx.raw
      for value in update.operands.extract count update.operands.size do
        ctx := WfRewriter.pushOperand! ctx update.branch value
      for (value, index) in update.operands.zipIdx do
        if update.branch.getOperand! ctx.raw index ≠ value then
          ctx := WfRewriter.replaceOperand! ctx { op := update.branch, index := index } value
      ctx := WfRewriter.setProperties! ctx update.branch update.opCode update.properties
    return (ctx, some argument)
  else
    return (ctx, none)

end Veir
