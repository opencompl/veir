module

public import Veir.IR.OpInfo
public import Veir.IR.Basic

public section

/-! Proof-carrying helpers for matching operations when defining a rewrite. -/

namespace Veir

variable {OpCode Dialect : Type} [HasOpInfo OpCode] [HasOpInfo Dialect] [HasDialect OpCode Dialect]

/-- Match a single-result operation with the given opcode and operand count. -/
def matchOp (op : OperationPtr) (ctx : IRContext OpCode) (opType : Dialect)
    (numOperands : Nat) (hop : op.InBounds ctx := by grind) :
    Option (Array ValuePtr × propertiesOf opType) := do
  if hcode : op.getOpType ctx hop = opType then
    guard (op.getNumOperands ctx hop = numOperands)
    guard (op.getNumResults ctx hop = 1)
    return (op.getOperands ctx hop, op.getProperties ctx opType hop hcode)
  else none

/-- Matching certifies the shape, including the opcode needed to read properties. -/
@[grind →]
theorem matchOp_implies {op : OperationPtr} {ctx : IRContext OpCode}
    {opType : Dialect} {numOperands operands props} {hop : op.InBounds ctx} :
    matchOp op ctx opType numOperands hop = some (operands, props) →
    ∃ hcode : op.getOpType ctx hop = opType,
      op.getNumOperands ctx hop = numOperands ∧
      op.getNumResults ctx hop = 1 ∧
      operands = op.getOperands ctx hop ∧
      props = op.getProperties ctx opType hop hcode := by
  intro hmatch
  simp only [matchOp, bind, pure, Option.bind, guard, failure] at hmatch
  split at hmatch <;> grind

/-- A successful match supplies both the array index and operand validity. -/
@[grind .]
theorem matchOp_operand_inBounds {op : OperationPtr} {ctx : IRContext OpCode}
    {opType : Dialect} {operands : Array ValuePtr} {props : propertiesOf opType}
    {hop : op.InBounds ctx} (hctx : ctx.FieldsInBounds)
    (hmatch : matchOp op ctx opType n hop = some (operands, props)) (hi : i < n) :
    (operands[i]'(by have h := matchOp_implies hmatch; grind)).InBounds ctx := by
  have h := matchOp_implies hmatch
  have hsize : operands.size = n := by grind
  apply OperationPtr.getOperands_inBounds (operation := op) hctx hop
  have hmem : operands[i]'(by grind) ∈ operands := Array.getElem_mem (by grind)
  grind

end Veir
