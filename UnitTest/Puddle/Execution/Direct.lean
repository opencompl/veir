import Veir.PatternRewriter.Puddle.Execution.Rewrite
import UnitTest.Puddle.Inputs
import UnitTest.Puddle.Frontend.Creation
import UnitTest.Puddle.Frontend.Matchers
import UnitTest.Puddle.IR.Scoped.Examples

open Veir Veir.Puddle Veir.Puddle.Scoped

namespace ScopedProgramTest

def testCompiledAdd : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
  let user := Nat.repeat (fun op : OperationPtr => op.next! ctx.raw) 7 (mod.body! ctx.raw)
  let after ← RewritePattern.applyInContext (foldAdd false).compile.run ctx mod
  let newAdd ← (user.getOperand! after.raw 0).definingOp?
  guard (newAdd.getOpType! after.raw = .riscv .addi)

#guard testCompiledAdd.isSome

end ScopedProgramTest

namespace ScopedExecutionTest

-- Transfer an arbitrary property of the standard rewrite without reducing
-- the rule, constructing a new proof about captures, or rerunning the compiler.
example (p : PatternDef) (P : RewritePattern OpCode → Prop)
    (h : P (RewritePattern.fromLocalRewrite p.lower.interpret)) : P p.compile.run := by
  rw [p.compile_eq]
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

open Veir.Puddle.Frontend

def matchLbu := matcher do
  let addrType ← typeOf RegisterType
  let addr ← value addrType
  let ty ← typeOf RegisterType
  let load ← operation (.riscv .lbu) [addr] [ty]
  return load.res 0

def packLow := pattern do
  let x ← useMatcher matchLbu
  let y ← useMatcher matchLbu
  let t ← typeOf RegisterType
  let shift ← operation (.riscv .slli) [y] [t] (fun p => p.value == 8)
  let out ← typeOf RegisterType
  let user := root (.riscv .or) [x, shift.res 0] [out]
  rewriteRoot user do
    let pair ← createOp (.riscv .packh) [x, y] [out]
    replace [pair.get 0]

def packHigh := pattern do
  let x ← useMatcher matchLbu
  let y ← useMatcher matchLbu
  let a ← typeOf RegisterType
  let lo ← operation (.riscv .slli) [x] [a] (fun p => p.value == 16)
  let b ← typeOf RegisterType
  let hi ← operation (.riscv .slli) [y] [b] (fun p => p.value == 24)
  let out ← typeOf RegisterType
  let user := root (.riscv .or) [lo.res 0, hi.res 0] [out]
  rewriteRoot user do
    let pair ← createOp (.riscv .packh) [x, y] [out]
    let result ← createOp (.riscv .slli) [pair.get 0] [out] (.literal (.mk 16))
    replace [result.get 0]

-- A mixture of original and freshly created values in a wide operand list.
private def wide := pattern do
  let t ← typeOf RegisterType
  let x ← value t
  let y ← value t
  let anchor := root (.riscv .add) [x, y] [t]
  rewriteRoot anchor do
    let sum ← createOp (.riscv .add) [x, y] [t]
    let user ← createOp (.test .test) [x, sum.get 0, y, x] [t]
    replace [user.get 0]

-- A syntactically valid rule may have no origin for an exported binding.
private def disconnected := pattern do
  let t ← typeOf RegisterType
  let unused ← value t
  let anchor := root (.riscv .li) [] [t]
  rewriteRoot anchor do replace [unused]

def compareRule (ctx : WfIRContext OpCode) (first : OperationPtr) (count : Nat)
    (r : Scoped.Pattern Γ Δ) : Bool := Id.run do
  let compiled := r.compile.run
  let reference := RewritePattern.fromLocalRewrite r.lower.interpret
  let mut op := first
  for i in [:count] do
    if h : op.InBounds ctx.raw then
      let rw : PatternRewriter OpCode := ⟨ctx, false, default⟩
      match compiled rw op h, reference rw op h with
      | none, none => pure ()
      | some result, some ref =>
        unless result.hasDoneAction == ref.hasDoneAction &&
            result.worklist.stack == ref.worklist.stack &&
            reprStr result.ctx.raw == reprStr ref.ctx.raw do
          return false
      | _, _ => return false
    else return false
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
  for p in [wide, disconnected, ScopedChecks.rebuild, ScopedMatchers.twoZeros,
      ScopedCreation.copyLi, ScopedCreation.copyAdd,
      ScopedFrontends.Do.addZero, ScopedFrontends.Do.addi] do
    guard (compareRule ctx first 8 p.rule)
  -- A rejected native creation is fatal even though the matcher succeeds.
  if h : first.InBounds ctx.raw then
    let rw : PatternRewriter OpCode := ⟨ctx, true, default⟩
    guard (((ScopedProgramTest.rebuild true).compile.run rw first h).isNone)
    guard (((ScopedProgramTest.rebuild true).compile.runInPlace rw first h).isNone)
    let reused ← (ScopedProgramTest.rebuild false).compile.runInPlace rw first h
    guard (reused.hasDoneAction && mod.body! reused.ctx.raw == first)
    guard (reused.ctx.raw.nextID == ctx.raw.nextID)
    guard ((first.getProperties! reused.ctx.raw (OpCode.riscv .li)).value == 5000)
    let rebuilt ← (ScopedProgramTest.rebuild false).compile.run rw first h
    let copy := mod.body! rebuilt.ctx.raw
    guard (rebuilt.hasDoneAction && copy != first && copy.getOperands! rebuilt.ctx.raw == #[])
    guard (copy.getResultTypes! rebuilt.ctx.raw == first.getResultTypes! ctx.raw)
    -- A single pattern must clear the incoming action flag on a miss.
    let miss ← (ScopedMatchers.addi false).compile.run rw first h
    guard (!miss.hasDoneAction)
  else failure
  let after ← RewritePattern.applyInContext (ScopedMatchers.addi false).compile.run ctx mod
  let mut user := first
  for _ in [:7] do user := user.next! ctx.raw
  let replacement ← (user.getOperand! after.raw 0).definingOp?
  guard (replacement.getOpType! after.raw == .riscv .addi)

#guard checkRules.isSome

-- Exercise the scalar forward and contextual checks on a matching opcode.
private def checkSingle : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString ScopedInputs.sample.toUTF8).toOption
  let a := mod.body! ctx.raw
  let sum := (a.next! ctx.raw).next! ctx.raw
  let user := Nat.repeat (fun o : OperationPtr => o.next! ctx.raw) 3 sum
  if h : sum.InBounds ctx.raw then
    let rw : PatternRewriter OpCode := ⟨ctx, false, default⟩
    let after ← ScopedFrontends.Do.addZero.compile.run rw sum h
    guard (after.hasDoneAction && user.getOperand! after.ctx.raw 0 == (a.getResult 0 : ValuePtr))
  else failure
  -- The immediate guard excludes zero. The swapped add uses 42.
  let swapped := sum.next! ctx.raw
  if h : swapped.InBounds ctx.raw then
    let rw : PatternRewriter OpCode := ⟨ctx, false, default⟩
    for reject in [false, true] do
      let checked ← (ScopedChecks.checkedAdd false reject).compile.run rw swapped h
      guard (checked.hasDoneAction != reject)
  else failure

  -- Both operands of %same use %a. After replacing it, the two new
  -- operands must precede earlier users, in reverse order of insertion.
  let same := swapped.next! ctx.raw
  if h : same.InBounds ctx.raw then
    let after ← ScopedCreation.copyAdd.compile.run ⟨ctx, false, default⟩ same h
    let raw := after.ctx.raw
    let copy := swapped.next! raw
    guard (after.hasDoneAction && copy != same)
    let head ← (a.getResult 0 : ValuePtr).getFirstUse! raw
    guard (head == ⟨copy, 1⟩)
    let second ← head.getNextUse! raw
    guard (second == ⟨copy, 0⟩ && second.getBack! raw == .operandNextUse head)
    guard (second.getNextUse! raw == some ⟨swapped, 1⟩)
  else failure

#guard checkSingle.isSome

-- Reuse one creation plan. Both the operand and the native immediate
-- must come from the current hit, even when the roots have the same opcode.
private def checkReuse : Option Unit := do
  let source := r#""builtin.module"() ({
    %x = "riscv.li"() <{value = 17 : i64}> : () -> !riscv.reg
    %y = "riscv.li"() <{value = 42 : i64}> : () -> !riscv.reg
    %a = "riscv.add"(%x, %y) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %b = "riscv.add"(%y, %x) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    "test.test"(%a, %b) : (!riscv.reg, !riscv.reg) -> ()
  }) : () -> ()"#
  let (ctx, mod, _) ← (Input.parseSourceString source.toUTF8).toOption
  let x := mod.body! ctx.raw
  let y := x.next! ctx.raw
  let a := y.next! ctx.raw
  let b := a.next! ctx.raw
  let reference := ScopedFrontends.Do.addi.lower
  let compiled := ScopedFrontends.Do.addi.compile
  for (root, operand, imm) in [(a, x, 42#64), (b, y, 17#64)] do
    let some (after, some (ops, vs)) := reference.interpret ctx root | none
    guard (ops.size = 1)
    let op := ops[0]!
    guard (op.getOpType! after.raw = .riscv .addi)
    guard ((op.getProperties! after.raw (OpCode.riscv .addi)).value = imm)
    guard (op.getOperands! after.raw = #[(operand.getResult 0 : ValuePtr)])
    guard (vs = #[(op.getResult 0 : ValuePtr)])
    if h : root.InBounds ctx.raw then
      let full ← compiled.run ⟨ctx, false, default⟩ root h
      guard full.hasDoneAction
      guard ((op.getProperties! full.ctx.raw (OpCode.riscv .addi)).value = imm)
      guard (op.getOperands! full.ctx.raw = #[(operand.getResult 0 : ValuePtr)])
    else failure

#guard checkReuse.isSome

def checkPack : Option Unit := do
  for (sample, n) in [(ScopedInputs.packSample, 6), (ScopedInputs.highSample, 7)] do
    let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
    for p in [packLow, packHigh] do
      guard (compareRule ctx (mod.body! ctx.raw) n p.rule)
    let p := if n == 6 then packLow else packHigh
    let after ← RewritePattern.applyInContext p.compile.run ctx mod
    let user := Nat.repeat (fun o : OperationPtr => o.next! ctx.raw) (n - 1) (mod.body! ctx.raw)
    let result ← (user.getOperand! after.raw 0).definingOp?
    if n == 6 then guard (result.getOpType! after.raw == .riscv .packh)
    else
      guard (result.getOpType! after.raw == .riscv .slli)
      let pack ← (result.getOperand! after.raw 0).definingOp?
      guard (pack.getOpType! after.raw == .riscv .packh && pack.next! after.raw == result)

#guard checkPack.isSome

-- Both results must belong to the same producer, in the requested order.
def siblings := pattern do
  let i ← typeOf IntegerType
  let flag ← typeOf IntegerType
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
  let prev := (andOp.next! ctx.raw).next! ctx.raw
  let user := prev.next! ctx.raw
  let some (_, some (_, vs)) := viaFlag.lower.interpret ctx andOp | none
  guard (vs == #[(add.getResult 1 : ValuePtr)])
  let some (_, some (ops, vs)) := pairRule.lower.interpret ctx add | none
  guard (vs == #[(ops[0]!.getResult 0 : ValuePtr), (ops[0]!.getResult 1 : ValuePtr)])
  if h : add.InBounds ctx.raw then
    let after ← pairRule.compile.run ⟨ctx, false, default⟩ add h
    guard (after.hasDoneAction && user.getOperands! after.ctx.raw == vs)
    guard (!after.worklist.isEmpty)
  else failure
  if h : user.InBounds ctx.raw then
    let after ← siblings.compile.run ⟨ctx, false, default⟩ user h
    guard (after.hasDoneAction && prev.next! after.ctx.raw == user.next! ctx.raw)
  else failure
  guard (siblings.lower.matcher.run ctx.raw user).isSome
  guard (siblings.lower.matcher.run ctx.raw (user.next! ctx.raw)).isNone

#guard checkResults.isSome

-- The private producer is inspected after matching. Both branches must
-- use the same SSA value even when two producers have identical properties.
private def diamond : Matcher .unit .value := matcher do
  let ty ← typeOf RegisterType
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
  for (op, accepts) in [(user, true), (user.next! ctx.raw, false)] do
    if h : op.InBounds ctx.raw then
      let after ← copyDiamond.compile.run ⟨ctx, false, default⟩ op h
      guard (after.hasDoneAction == accepts)
    else failure

#guard checkDiamond.isSome
end ScopedExecutionTest
