import Veir.PatternRewriter.Puddle.ScopedProgramValidity
import Veir.PatternRewriter.Puddle.Execution
import Veir.PatternRewriter.Puddle.CTreeValidityTactics
import Veir.Passes.RISCVCombines.Simp
import Veir.Dialects.RISCV.InterpreterLemmas
import Veir.Meta.Tactic.BVDecide
import Veir.Input
import UnitTest.Helpers

open Veir Veir.Puddle Veir.Puddle.Scoped Veir.Puddle.Scoped.Program

namespace ScopedProgramTest

attribute [local puddle] OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp'
  Puddle.CTree.CanInterpretTo Riscv.interpretOp' Riscv.interpretOpCTree RuntimeValue.isRefinedBy

def fits (p : RISCVImmediateProperties) : Bool :=
  p.value != 0#64 && -2048 ≤ p.value.toInt && p.value.toInt ≤ 2047

abbrev Li := Handle OpCode (.prop (.riscv .li))
abbrev Addi := Handle OpCode (.prop (.riscv .addi))
abbrev Ty := Handle OpCode .type
abbrev Constant := Slot.pair .value (.prop (.riscv .li))
abbrev Inputs := Slot.pair (.pair .value .type) Constant

def matchLi (test : PropertyMatcher (OpCode.riscv .li)) : Graph Γ Constant := puddle_do
  let t ← Match.attr RegisterType
  let li ← Match.op { code := .riscv .li, inputs := [], types := [t], test }
  return .pair li.snd.fst li.fst.snd

-- A single reusable fact for a helper that emits multiple declarations.
@[puddle, puddle_match] theorem matchLi_models {Γ : Slot} (test : PropertyMatcher (OpCode.riscv .li))
    (env : Γ.V) (k : Constant.V → Prop) :
    (matchLi test).Models env k ↔ ∀ reg : RegisterType,
      let t := TypeAttr.of RegisterType reg
      ∀ p : propertiesOf (.riscv .li : OpCode), test p = true →
        IsFromVerifiedOp (.riscv .li) #[] #[t] p →
        k ((.reg ⟨p.value⟩, t), p) := by
  simp [matchLi, puddle, Data.RISCV.li]

attribute [local irreducible] matchLi

def foldAdd (commuted : Bool) : Rule Inputs Inputs where
  graph := puddle_do
    let t ← Match.attr RegisterType (fun ty => ty.index.isNone)
    let x ← Match.value t
    let c ← matchLi fits
    return .pair (.pair x t) c
  root := {
    code := .riscv .add
    inputs := if commuted then [.fst (.snd .input), .fst (.fst .input)]
      else [.fst (.fst .input), .fst (.snd .input)]
    types := [.snd (.fst .input)]
  }
  checks := .ret (.snd .input)
  create := puddle_do
    let args ← Build.ret .input
    let p ← Build.native (I := Li) (O := Addi) args.snd.snd (fun p => some p)
    let result ← Build.op (.riscv .addi) [args.fst.fst] [args.fst.snd] p
    return result

theorem foldAdd_valid (commuted : Bool) : Puddle.CTree.Pattern.Valid (foldAdd commuted).lower := by
  refine Rule.valid _ ?_
  simp only [puddle_match, foldAdd, RuntimeValue.Conforms.registerType]
  rintro t _ _ ⟨x, rfl⟩ reg p hp _ root _ _ mem
  -- Normalize the shared computation once, while the operand order is symbolic.
  revert hp
  simp [puddle, fits, RISCVImmediateProperties.immField]
  cases commuted <;> simp [puddle] <;> veir_bv_decide

def sample := r#""builtin.module"() ({
  %x = "riscv.li"() <{value = 5000 : i64}> : () -> !riscv.reg
  %lo = "riscv.li"() <{value = -2048 : i64}> : () -> !riscv.reg
  %hi = "riscv.li"() <{value = 2047 : i64}> : () -> !riscv.reg
  %zero = "riscv.li"() <{value = 0 : i64}> : () -> !riscv.reg
  %a = "riscv.add"(%x, %lo) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %b = "riscv.add"(%hi, %x) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %c = "riscv.add"(%x, %zero) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  "test.test"(%a) : (!riscv.reg) -> ()
}) : () -> ()"#

def testAdd : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
  let x := mod.body! ctx.raw
  let a := (((x.next! ctx.raw).next! ctx.raw).next! ctx.raw).next! ctx.raw
  let b := a.next! ctx.raw
  let c := b.next! ctx.raw
  let user := c.next! ctx.raw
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
  let after ← RewritePattern.applyInContext (foldAdd false).lower.compile.run ctx mod
  let newAdd ← (user.getOperand! after.raw 0).definingOp?
  guard (newAdd.getOpType! after.raw = .riscv .addi)

#guard testAdd.isSome

/-- The inspector can reject a match. Its metadata has to pass a separate guard
before a proof can use any relationship with the input. -/
def inspectUser (reject : Bool) : Rule (.pair .value .type) (.pair .value (.prop (.test .test))) where
  graph := puddle_do
    let t ← Match.type (fun _ => true)
    let x ← Match.value t
    return .pair x t
  root := { code := .test .test, inputs := [.fst .input], types := [] }
  checks := puddle_do
    let args ← Match.ret .input
    let md ← Match.inspect (O := Ty × Li) args.fst.fst (fun ctx root => do
      guard (!reject)
      return ((root.getOperand! ctx 0).getType! ctx, .mk 42))
    let _ok ← Match.guard (I := Ty × Ty × Li) (.pair args.snd.snd md)
      (fun (t, t', p) => t == t' && p.value == 42)
    return .pair args.snd.fst args.fst.snd
  create := .op (.test .test) [.fst .input] [] (.snd .input)

theorem inspectUser_valid : Puddle.CTree.Pattern.Valid (inspectUser false).lower := by
  refine Rule.valid _ ?_
  simp [Rule.Preserves, inspectUser, puddle]

def testInspect : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
  let mut op := mod.body! ctx.raw
  for _ in [:7] do op := op.next! ctx.raw
  guard (((inspectUser true).lower.matcher.run ctx.raw op).isNone)
  let some (after, some (ops, vs)) := (inspectUser false).lower.interpret ctx op | none
  guard (ops.size = 1 && vs.isEmpty)
  guard (ops[0]!.getOperands! after.raw = op.getOperands! ctx.raw)

#guard testInspect.isSome

-- A disconnected producer cannot supply a value to the replacement.
#guard !(connected (matchLi fits) { code := .test .test, inputs := [], types := [] })

/-- A native computation may return multiple results. Failure during creation
invalidates execution, unlike an ordinary guard rejecting a candidate. -/
def rebuild (reject : Bool) : Rule .type (.pair .type (.prop (.riscv .li))) where
  graph := .attr RegisterType
  root := { code := .riscv .li, inputs := [], types := [.input] }
  checks := .ret (.pair (.snd .input) (.snd (.fst .input)))
  create := puddle_do
    let md ← Build.native (I := Ty × Li) (O := Ty × Li) .input
      (fun data => if reject then none else some data)
    let c ← Build.op (.riscv .li) [] [md.fst] md.snd
    return c

theorem rebuild_valid : Puddle.CTree.Pattern.Valid (rebuild false).lower := by
  refine Rule.valid _ ?_
  simp [Rule.Preserves, rebuild, puddle]

def testRebuild : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
  let x := mod.body! ctx.raw
  guard (((rebuild true).lower.interpret ctx x).isNone)
  let some (after, some (ops, vs)) := (rebuild false).lower.interpret ctx x | none
  guard (vs = #[(ops[0]!.getResult 0 : ValuePtr)])
  guard ((ops[0]!.getProperties! after.raw (OpCode.riscv .li)).value = 5000)

#guard testRebuild.isSome

-- Only the second result anchors the producer. Both results are available.
abbrev PairInputs := Slot.pair (.pair .value .value) (.pair .type .type)

def pairInputs : Graph .unit PairInputs := puddle_do
  let t ← Match.attr IntegerType
  let flag ← Match.attr IntegerType
  let x ← Match.value t
  let y ← Match.value t
  return .pair (.pair x y) (.pair t flag)

def pairRule : Rule PairInputs PairInputs where
  graph := pairInputs
  root := {
    code := .arith .addui_extended
    inputs := [.fst (.fst .input), .snd (.fst .input)]
    types := [.fst (.snd .input), .snd (.snd .input)]
  }
  checks := .ret (.snd .input)
  create := puddle_do
    let a ← Build.ret .input
    let p ← Build.prop (.arith .addui_extended) default
    let sum ← Build.op (.arith .addui_extended) [a.fst.snd, a.fst.fst] [a.snd.fst, a.snd.snd] p
    return sum

def viaFlag : Rule (.pair (many 2) .type) (many 2) where
  graph := puddle_do
    let a ← pairInputs
    let sum ← Match.op {
      code := .arith .addui_extended, inputs := [a.fst.fst, a.fst.snd],
      types := [a.snd.fst, a.snd.snd] }
    return .pair sum.snd a.snd.snd
  root := {
    code := .arith .andi
    inputs := [.get (.fst .input) ⟨1, by decide⟩, .get (.fst .input) ⟨1, by decide⟩]
    types := [.snd .input]
  }
  checks := .ret (.fst (.snd .input))
  create := .ret (.pair (.get .input ⟨1, by decide⟩) .unit)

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
