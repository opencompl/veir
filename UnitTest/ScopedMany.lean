import Veir.PatternRewriter.Puddle.ScopedMany
import UnitTest.ScopedExecution

open Veir Puddle.Scoped.Program ScopedExecutionTest ScopedProgramTest

namespace ScopedManyTest

-- Selection is stable for every budget, including a linear residual scan.
example (ps : List PatternDef) (a b : Many.Config) :
    (Many.compileMany ps a).run = (Many.compileMany ps b).run := by
  rw [Many.run_eq, Many.run_eq]

def configs : List Many.Config :=
  [{ budget := 0 }, { budget := 1 }, {}, { budget := 16, minRows := 1 }]

def checkOrder : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
  let first := mod.body! ctx.raw
  let add := Nat.repeat (fun op : OperationPtr => op.next! ctx.raw) 6 first
  let specific := ScopedMatchers.addZero false
  let wildcard := ScopedCreation.copyAddDirect
  let reject := ScopedChecks.checkedAdd false true
  let fatal : PatternDef := ⟨_, _, rebuild true⟩
  for cfg in configs do
    for (ps, expected) in [
        ([reject, specific, wildcard], specific),
        ([reject, wildcard, specific], wildcard),
        ([wildcard, specific], wildcard),
        ([reject, reject, specific], specific)] do
      let t := Many.compileMany ps cfg
      guard (agree t.interpret expected.compileDirect.interpret ctx add)
      guard (agree t.interpret (Many.ordered (ps.map PatternDef.lower)) ctx add)
    -- Missing opcodes and exhausted alternatives both preserve earlier work.
    let misses := Many.compileMany [reject, reject] cfg
    for op in [first, add] do
      if h : op.InBounds ctx.raw then
        for changed in [false, true] do
          let after ← misses.run ⟨ctx, changed, default⟩ op h
          guard (after.hasDoneAction == changed)
      else failure
    guard ((Many.compileMany [fatal, ScopedCreation.copyLi] cfg).interpret ctx first).isNone
    guard (agree (Many.compileMany [] cfg).interpret (Many.ordered []) ctx first)
  return ()

#guard checkOrder.isSome

-- Clients can traverse the compiled branches without opening any Lean predicate.
def depth : Many.Decision → Nat
  | .leaf _ => 0
  | .choice a b => max (depth a) (depth b)
  | .switch _ keys branch => 1 + keys.foldl (fun d k => max d (depth (branch k))) 0

def checkPaths : Option Unit := do
  let ps := [packLow, packHigh, packLow]
  let pathDepth := fun cfg => ((Many.compileMany ps cfg)[OpCode.riscv .or]?.map depth).getD 0
  guard (pathDepth { budget := 0 } == 0)
  guard (pathDepth { budget := 1 } == 1)
  guard (pathDepth {} > 1)
  guard ((Many.prepare packHigh).facts.any fun (p, _) => p.length == 2)
  for (text, n) in [(ScopedPuddleIRTest.packSample, 6), (ScopedPuddleIRTest.highSample, 7)] do
    let (ctx, mod, _) ← (Input.parseSourceString text.toUTF8).toOption
    for cfg in configs do
      let t := Many.compileMany ps cfg
      let mut op := mod.body! ctx.raw
      for i in [:n] do
        guard (agree t.interpret (Many.ordered (ps.map PatternDef.lower)) ctx op)
        if i + 1 < n then op := op.next! ctx.raw
  return ()

#guard checkPaths.isSome

def checkResults : Option Unit := do
  let text := r#""builtin.module"() ({
    %a = "arith.constant"() <{value = 255 : i8}> : () -> i8
    %b = "arith.constant"() <{value = 3 : i8}> : () -> i8
    %s, %f = "arith.addui_extended"(%a, %b) : (i8, i8) -> (i8, i1)
    %ok = "arith.andi"(%f, %f) : (i1, i1) -> i1
    %bad = "arith.andi"(%s, %s) : (i8, i8) -> i8
  }) : () -> ()"#
  let (ctx, mod, _) ← (Input.parseSourceString text.toUTF8).toOption
  let flag : PatternDef := ⟨_, _, viaFlag⟩
  let ps := [flag, ⟨_, _, pairRule⟩, flag]
  let add := Nat.repeat (fun op : OperationPtr => op.next! ctx.raw) 2 (mod.body! ctx.raw)
  let ok := add.next! ctx.raw
  let bad := ok.next! ctx.raw
  for cfg in configs do
    let t := Many.compileMany ps cfg
    let some (_, some (_, xs)) := t.interpret ctx add | none
    guard (xs.size == 2)
    let some (_, some (_, ys)) := t.interpret ctx ok | none
    guard (ys == #[(add.getResult 1 : ValuePtr)])
    let some (_, none) := t.interpret ctx bad | none
  return ()

#guard checkResults.isSome

end ScopedManyTest
