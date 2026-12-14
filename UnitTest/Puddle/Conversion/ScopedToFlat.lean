import Veir.PatternRewriter.Puddle.Conversion.ScopedToFlat
import Veir.PatternRewriter.Puddle.Execution
import UnitTest.Puddle.Inputs
import UnitTest.Puddle.IR.Scoped.Examples

open Veir Veir.Puddle Veir.Puddle.Scoped

namespace ScopedProgramTest

def testAdd : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
  let x := mod.body! ctx.raw
  let a := (((x.next! ctx.raw).next! ctx.raw).next! ctx.raw).next! ctx.raw
  let b := a.next! ctx.raw
  let c := b.next! ctx.raw
  for (commuted, root, expected) in [(false, a, -2048#64), (true, b, 2047#64)] do
    let rule := (foldAdd commuted).lower
    let some (after, some (ops, _)) := rule.interpret ctx root | none
    guard (ops.size = 1)
    let op := ops[0]!
    guard (op.getOpType! after.raw = .riscv .addi)
    guard ((op.getProperties! after.raw (OpCode.riscv .addi)).value = expected)
    guard (op.getOperands! after.raw = #[(x.getResult 0 : ValuePtr)])
    guard (((foldAdd (!commuted)).lower.matcher.run ctx.raw root).isNone)
  guard (((foldAdd false).lower.matcher.run ctx.raw c).isNone)

#guard testAdd.isSome

def testInspect : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
  let mut op := mod.body! ctx.raw
  for _ in [:7] do op := op.next! ctx.raw
  guard (((inspectUser true).lower.matcher.run ctx.raw op).isNone)
  let some (after, some (ops, vs)) := (inspectUser false).lower.interpret ctx op | none
  guard (ops.size = 1 && vs.isEmpty)
  guard (ops[0]!.getOperands! after.raw = op.getOperands! ctx.raw)

#guard testInspect.isSome

def testRebuild : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
  let x := mod.body! ctx.raw
  guard (((rebuild true).lower.interpret ctx x).isNone)
  let some (after, some (ops, vs)) := (rebuild false).lower.interpret ctx x | none
  guard (vs = #[(ops[0]!.getResult 0 : ValuePtr)])
  guard ((ops[0]!.getProperties! after.raw (OpCode.riscv .li)).value = 5000)

#guard testRebuild.isSome

def testPair : Option Unit := do
  let source := r#""builtin.module"() ({
    %a = "arith.constant"() <{value = 255 : i8}> : () -> i8
    %b = "arith.constant"() <{value = 3 : i8}> : () -> i8
    %sum, %flag = "arith.addui_extended"(%a, %b) : (i8, i8) -> (i8, i1)
    %and = "arith.andi"(%flag, %flag) : (i1, i1) -> i1
    "test.test"(%sum, %and) : (i8, i1) -> ()
  }) : () -> ()"#
  let (ctx, mod, _) ← (Input.parseSourceString source.toUTF8).toOption
  let a := mod.body! ctx.raw
  let b := a.next! ctx.raw
  let add := b.next! ctx.raw
  let user := add.next! ctx.raw
  let some (after, some (ops, vs)) := pairRule.lower.interpret ctx add | none
  guard (ops.size = 1)
  guard (ops[0]!.getOperands! after.raw = #[(b.getResult 0 : ValuePtr), (a.getResult 0 : ValuePtr)])
  guard (vs = #[(ops[0]!.getResult 0 : ValuePtr), (ops[0]!.getResult 1 : ValuePtr)])
  let some (_, some (_, flag)) := viaFlag.lower.interpret ctx user | none
  guard (flag = #[(add.getResult 1 : ValuePtr)])

#guard testPair.isSome

end ScopedProgramTest
