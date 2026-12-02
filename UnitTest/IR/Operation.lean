import UnitTest.Helpers

open Veir
open Veir.Input

/- The snippets only exercise IR accessors, so they need not verify. -/

private def noRegions :=
  parseFixture r#""arith.muli"() : () -> ()"# (verifyAfterParse := false)
#guard noRegions.op.getNumRegions noRegions.ctx.raw noRegions.opIn == 0

private def oneRegion := parseFixture r#""arith.addi"() ({
  "arith.muli"() : () -> ()
}) : () -> ()"# (verifyAfterParse := false)
#guard oneRegion.op.getNumRegions oneRegion.ctx.raw oneRegion.opIn == 1

private def twoRegions := parseFixture r#""arith.addi"() ({
  "arith.muli"() : () -> ()
}, {
  "arith.muli"() : () -> ()
}) : () -> ()"# (verifyAfterParse := false)
#guard twoRegions.op.getNumRegions twoRegions.ctx.raw twoRegions.opIn == 2
#guard (twoRegions.op.getRegions twoRegions.ctx.raw twoRegions.opIn).size ==
  twoRegions.op.getNumRegions twoRegions.ctx.raw twoRegions.opIn
#guard (twoRegions.op.getRegions twoRegions.ctx.raw twoRegions.opIn)[0]'(by native_decide) ==
  twoRegions.op.getRegion twoRegions.ctx.raw 0 twoRegions.opIn (by native_decide)
#guard (twoRegions.op.getRegions twoRegions.ctx.raw twoRegions.opIn)[1]'(by native_decide) ==
  twoRegions.op.getRegion twoRegions.ctx.raw 1 twoRegions.opIn (by native_decide)

private def flattenOps (top : OperationPtr) (ctx : WfIRContext OpCode) (htop : top.InBounds ctx.raw) :
    Array {op : OperationPtr // op.InBounds ctx.raw} := Id.run do
  let mut ops := #[]
  for region in (top.getRegions ctx.raw htop).attach do
    have hregion := OperationPtr.getRegions_inBounds ctx.wellFormed.inBounds htop region.property
    let mut currentBlock : {ptr : Option BlockPtr // ptr.maybe BlockPtr.InBounds ctx.raw} :=
      ⟨region.val.getFirstBlock ctx.raw hregion, by grind⟩
    while hb : currentBlock.val.isSome do
      let block := currentBlock.val.get hb
      have hblock : block.InBounds ctx.raw := by grind
      let mut currentOp : {ptr : Option OperationPtr // ptr.maybe OperationPtr.InBounds ctx.raw} :=
        ⟨block.getFirstOp ctx.raw hblock, by grind⟩
      while ho : currentOp.val.isSome do
        let op := currentOp.val.get ho
        have hop : op.InBounds ctx.raw := by grind
        ops := ops.push ⟨op, hop⟩
        currentOp := ⟨op.getNextOp ctx.raw hop, by grind⟩
      currentBlock := ⟨block.getNextBlock ctx.raw hblock, by grind⟩
  ops

private def parsed := parseFixture r#""builtin.module"() ({
  %a = "test.test"() : () -> i32
  %b = "test.test"() : () -> i32
  %c = "arith.muli"(%a, %b) : (i32, i32) -> i32
}) : () -> ()"# (verifyAfterParse := false)

private def ctx := parsed.ctx.raw
private def ops := flattenOps parsed.op parsed.ctx parsed.opIn
private def a := ops[0]'(by native_decide)
private def b := ops[1]'(by native_decide)
private def c := ops[2]'(by native_decide)
private def operands := c.val.getOpOperands ctx c.property

#guard a.val.getNumOperands ctx a.property == 0
#guard (a.val.getOpOperands ctx a.property).size == 0

#guard c.val.getNumOperands ctx c.property == 2
#guard operands.size == c.val.getNumOperands ctx c.property
#guard operands[0]'(by native_decide) == c.val.getOpOperand 0
#guard operands[1]'(by native_decide) == c.val.getOpOperand 1

#guard (operands[0]'(by native_decide)).op == c.val
#guard (operands[0]'(by native_decide)).index == 0
#guard (operands[1]'(by native_decide)).index == 1

#guard c.val.getOperand ctx 0 c.property (by native_decide) == (a.val.getResult 0 : ValuePtr)
#guard c.val.getOperand ctx 1 c.property (by native_decide) == (b.val.getResult 0 : ValuePtr)
