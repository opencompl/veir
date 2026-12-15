import Veir.PatternRewriter.Puddle.ScopedExecution
import Veir.PatternRewriter.Puddle.FastExecution
import UnitTest.ScopedCreation
import UnitTest.ScopedMatchers
import UnitTest.ScopedPuddleIR

open Veir Veir.Puddle Veir.Puddle.Scoped.Program
namespace ScopedExecutionTest

-- Transfer an arbitrary property of the standard rewrite without reducing
-- the rule, constructing a new proof about captures, or rerunning the compiler.
example (p : PatternDef) (P : RewritePattern OpCode → Prop) (h : P p.lower.compile.run) :
    P p.compileDirect.run := by
  rw [p.compileDirect_eq]
  exact h

-- Compare rejected matches, fatal failures and successful replacements separately.
def agree (a b : LocalRewritePattern OpCode) (ctx : WfIRContext OpCode) (op : OperationPtr) : Bool :=
  match a ctx op, b ctx op with
  | none, none | some (_, none), some (_, none) => true
  | some (x, some (ops, vs)), some (y, some (ops', vs')) =>
    ops == ops' && vs == vs' && ops.all fun p =>
      let code := p.getOpType! x.raw
      decide (code = p.getOpType! y.raw) &&
      decide (p.getProperties! x.raw code = p.getProperties! y.raw code) &&
      p.getOperands! x.raw == p.getOperands! y.raw &&
      p.getResultTypes! x.raw == p.getResultTypes! y.raw
  | _, _ => false

open Monadic

def matchLbu := matcher do
  let addrType ← attr RegisterType
  let addr ← value addrType
  let ty ← attr RegisterType
  let load ← operation (.riscv .lbu) [addr] [ty]
  return load.res 0

def packLow := pattern do
  let x ← useMatcher matchLbu
  let y ← useMatcher matchLbu
  let t ← attr RegisterType
  let shift ← operation (.riscv .slli) [y] [t] (fun p => p.value == 8)
  let out ← attr RegisterType
  let user := root (.riscv .or) [x, shift.res 0] [out]
  rewriteRoot user do
    let pair ← createOp (.riscv .packh) [x, y] [out]
    replace [pair.get 0]

def packHigh := pattern do
  let x ← useMatcher matchLbu
  let y ← useMatcher matchLbu
  let a ← attr RegisterType
  let lo ← operation (.riscv .slli) [x] [a] (fun p => p.value == 16)
  let b ← attr RegisterType
  let hi ← operation (.riscv .slli) [y] [b] (fun p => p.value == 24)
  let out ← attr RegisterType
  let user := root (.riscv .or) [lo.res 0, hi.res 0] [out]
  rewriteRoot user do
    let pair ← createOp (.riscv .packh) [x, y] [out]
    let result ← createOp (.riscv .slli) [pair.get 0] [out] (.literal (.mk 16))
    replace [result.get 0]

def compareRule (ctx : WfIRContext OpCode) (first : OperationPtr) (count : Nat)
    (r : Rule Γ Δ) : Bool := Id.run do
  let direct := r.compileDirect
  let old := r.lower
  let fast := old.compileLocal
  let probe := old.matcher.compileTest
  let mut op := first
  for i in [:count] do
    let accepted := (old.matcher.run ctx.raw op).isSome
    unless (direct.matchRoot ctx.raw op).isSome == accepted && probe.run ctx.raw op == accepted &&
        agree direct.interpret old.interpret ctx op && agree fast.run old.interpret ctx op do
      return false
    if i+1 < count then op := op.next! ctx.raw
  return true

open ScopedProgramTest in
def checkRules : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
  let first := mod.body! ctx.raw
  for flag in [false, true] do
    guard (compareRule ctx first 8 (foldAdd flag))
    guard (compareRule ctx first 8 (inspectUser flag))
    guard (compareRule ctx first 8 (ScopedProgramTest.rebuild flag))
    for p in [ScopedChecks.checkedAdd flag false, ScopedChecks.checkedAdd false flag,
        ScopedMatchers.addZero flag, ScopedMatchers.addi flag] do
      guard (compareRule ctx first 8 p.rule)
  for p in [ScopedChecks.rebuild, ScopedCreation.copyLi, ScopedCreation.copyAddDirect,
      ScopedFrontends.Do.addZero, ScopedFrontends.Do.addi] do
    guard (compareRule ctx first 8 p.rule)
  -- A rejected native creation is fatal even though the matcher succeeds.
  guard (((ScopedProgramTest.rebuild true).compileDirect.interpret ctx first).isNone)
  let after ← RewritePattern.applyInContext (ScopedMatchers.addi false).compileDirect.run ctx mod
  let mut user := first
  for _ in [:7] do user := user.next! ctx.raw
  let replacement ← (user.getOperand! after.raw 0).definingOp?
  guard (replacement.getOpType! after.raw == .riscv .addi)

#guard checkRules.isSome

def checkPack : Option Unit := do
  for (sample, n) in [(ScopedPuddleIRTest.packSample, 6), (ScopedPuddleIRTest.highSample, 7)] do
    let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
    for p in [packLow, packHigh] do
      guard (compareRule ctx (mod.body! ctx.raw) n p.rule)

#guard checkPack.isSome

-- Both results must belong to the same producer, in the requested order.
def siblings := pattern do
  let i ← attr IntegerType
  let flag ← attr IntegerType
  let x ← value i
  let y ← value i
  let add ← operation (.arith .addui_extended) [x, y] [i, flag]
  let user := root (.test .test) [add.res 0, add.res 1] []
  rewriteRoot user do replace []

open ScopedProgramTest in
def checkResults : Option Unit := do
  let source := r#""builtin.module"() ({
    %a = "arith.constant"() <{value = 255 : i8}> : () -> i8
    %b = "arith.constant"() <{value = 3 : i8}> : () -> i8
    %s, %f = "arith.addui_extended"(%a, %b) : (i8, i8) -> (i8, i1)
    %t, %g = "arith.addui_extended"(%b, %a) : (i8, i8) -> (i8, i1)
    %ok = "arith.andi"(%f, %f) : (i1, i1) -> i1
    %alias = "arith.andi"(%f, %g) : (i1, i1) -> i1
    %index = "arith.andi"(%s, %s) : (i8, i8) -> i8
    "test.test"(%s, %f) : (i8, i1) -> ()
    "test.test"(%s, %g) : (i8, i1) -> ()
    "test.test"(%f, %s) : (i1, i8) -> ()
  }) : () -> ()"#
  let (ctx, mod, _) ← (Input.parseSourceString source.toUTF8).toOption
  let a := mod.body! ctx.raw
  guard (compareRule ctx a 10 pairRule)
  guard (compareRule ctx a 10 viaFlag)
  guard (compareRule ctx a 10 siblings.rule)
  let add := (a.next! ctx.raw).next! ctx.raw
  let andOp := (add.next! ctx.raw).next! ctx.raw
  let user := ((andOp.next! ctx.raw).next! ctx.raw).next! ctx.raw
  let some (_, some (_, vs)) := viaFlag.compileDirect.interpret ctx andOp | none
  guard (vs == #[(add.getResult 1 : ValuePtr)])
  let some (_, some (ops, vs)) := pairRule.compileDirect.interpret ctx add | none
  guard (vs == #[(ops[0]!.getResult 0 : ValuePtr), (ops[0]!.getResult 1 : ValuePtr)])
  guard (siblings.compileDirect.matchRoot ctx.raw user).isSome
  guard (siblings.compileDirect.matchRoot ctx.raw (user.next! ctx.raw)).isNone

#guard checkResults.isSome

-- The private producer is inspected after matching. Both branches must
-- use the same SSA value even when two producers have identical properties.
private def diamond : Matcher .value := matcher do
  let ty ← attr RegisterType
  let leaf ← operation (.riscv .li) [] [ty]
  inspectOperation (O := Unit) leaf.op (ScopedMatchers.inspectLi false)
  let x := leaf.res 0
  let a ← operation (.riscv .add) [x, x] [ty]
  let b ← operation (.riscv .xor) [x, x] [ty]
  let y ← operation (.riscv .or) [a.res 0, b.res 0] [ty]
  return y.res 0

private def copyDiamond := pattern do
  let v ← useMatcher diamond
  let user := root (.test .test) [v] []
  rewriteRoot user do
    let _ ← createOp (.test .test) [v] [] user.properties
    replace []

private def checkDiamond : Option Unit := do
  let source := r#""builtin.module"() ({
    %x = "riscv.li"() <{value = 42 : i64}> : () -> !riscv.reg
    %y = "riscv.li"() <{value = 42 : i64}> : () -> !riscv.reg
    %a = "riscv.add"(%x, %x) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %b = "riscv.xor"(%x, %x) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %c = "riscv.xor"(%y, %y) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %good = "riscv.or"(%a, %b) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %bad = "riscv.or"(%a, %c) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    "test.test"(%good) : (!riscv.reg) -> ()
    "test.test"(%bad) : (!riscv.reg) -> ()
  }) : () -> ()"#
  let (ctx, mod, _) ← (Input.parseSourceString source.toUTF8).toOption
  let user := Nat.repeat (fun op : OperationPtr => op.next! ctx.raw) 7 (mod.body! ctx.raw)
  guard (compareRule ctx user 2 copyDiamond.rule)
  let direct := copyDiamond.compileDirect
  guard (direct.matchRoot ctx.raw user).isSome
  guard (direct.matchRoot ctx.raw (user.next! ctx.raw)).isNone

#guard checkDiamond.isSome
end ScopedExecutionTest
