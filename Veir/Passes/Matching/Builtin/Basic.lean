module

public import Veir.Passes.Matching.Basic
public import Veir.Dialects.Builtin.OpInfo

public section

/-! This file contains helper functions to match Builtin operations when defining a rewrite. -/

namespace Veir

variable {OpCode : Type} [HasOpInfo OpCode] [HasDialect OpCode Builtin]

def matchCastOp (op : OperationPtr) (ctx : IRContext OpCode)
    (hop : op.InBounds ctx := by grind) : Option ValuePtr := do
  rlet! (operands, _) ← matchOp op ctx Builtin.unrealized_conversion_cast 1 hop
  return operands[0]'(by grind)

/-- Look through a cast value while retaining the matched operand's certificate. -/
def matchCastValue (value : ValuePtr) (ctx : IRContext OpCode) (hv : value.InBounds ctx)
    (hctx : ctx.FieldsInBounds) : Option {input : ValuePtr // input.InBounds ctx} := do
  rlet .opResult result := value | none
  rlet! input ← matchCastOp result.op ctx (by grind)
  have hinput : input.InBounds ctx := by
    grind [matchCastOp, Option.bind_eq_some_iff]
  return ⟨input, hinput⟩
