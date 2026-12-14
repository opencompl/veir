import Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode
import Veir.PatternRewriter.Puddle.Execution.Optimized
import UnitTest.Puddle.Execution.Direct
import UnitTest.Puddle.IR.Scoped.Examples

open Veir Veir.Puddle Puddle.Scoped ScopedExecutionTest ScopedProgramTest
namespace ScopedBytecodeTest

-- Check complete replacements (including created ops), rejected matches,
-- and fatal failures against the ordered Puddle interpreter.
private def check (text : String) (n : Nat) (ps : List PatternDef) : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString text.toUTF8).toOption
  let reference := Many.ordered (ps.map PatternDef.lower)
  let optimized := Optimized.compile ps
  let mut current := mod.body! ctx.raw
  for i in [:n] do
    guard (agree optimized.interpret reference ctx current)
    if i + 1 < n then current := current.next! ctx.raw
  for stage in [Bytecode.Stage.flat, .registers, .fused, .hybrid] do
    for cfg in [({stage} : Bytecode.Config), {stage, budget := 0},
        {stage, budget := 1}, {stage, extraCopies := 0}, {stage, minRows := 1},
        {stage, precompileCreation := true}] do
      let code := Bytecode.compile ps cfg
      let mut op := mod.body! ctx.raw
      for i in [:n] do
        guard (agree code.interpret reference ctx op)
        if i + 1 < n then op := op.next! ctx.raw

private def checkRules : Option Unit := do
  let reject := ScopedMatchers.addZero true
  let specific := ScopedMatchers.addZero false
  let wildcard := ScopedCreation.copyAdd
  let fatal : PatternDef := ⟨_, _, rebuild true⟩
  for rules in [[], [reject, specific, wildcard], [reject, wildcard, specific],
      [reject, reject, specific], [fatal, ScopedCreation.copyLi],
      [ScopedCreation.copyLi, ⟨_, _, inspectUser false⟩], [⟨_, _, rebuild false⟩],
      [ScopedChecks.checkedAdd false true, ScopedMatchers.addi false, wildcard],
      [ScopedMatchers.addi true, ScopedChecks.checkedAdd false false]] do
    check sample 8 rules
  -- A failed branch may have appended private captures. The fallback has
  -- different numbering, and an operand can be reached via a cached parent.
  for rules in [[packLow, packHigh, packLow], [packHigh, packLow, packHigh]] do
    check ScopedInputs.packSample 6 rules
    check ScopedInputs.highSample 7 rules

#guard checkRules.isSome

-- A miss must preserve the existing worklist flag. An accepted matcher
-- whose builder fails must not jump to the next candidate.
private def checkDriver : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
  let first := mod.body! ctx.raw
  let add := Nat.repeat (fun op : OperationPtr => op.next! ctx.raw) 6 first
  let reject := ScopedMatchers.addZero true
  let fatal : PatternDef := ⟨_, _, rebuild true⟩
  let opt := Optimized.compile [fatal, ScopedCreation.copyLi, reject, reject]
  if h : first.InBounds ctx.raw then
    guard (opt.run ⟨ctx, true, default⟩ first h).isNone
  else none
  if h : add.InBounds ctx.raw then
    for changed in [false, true] do
      let out ← opt.run ⟨ctx, changed, default⟩ add h
      guard (out.hasDoneAction == changed)
  else none
  for stage in [Bytecode.Stage.flat, .registers, .fused, .hybrid] do
    let misses := Bytecode.compile [reject, reject] {stage}
    let failure := Bytecode.compile [fatal, ScopedCreation.copyLi] {stage}
    for op in [first, add] do
      if h : op.InBounds ctx.raw then
        for changed in [false, true] do
          let out ← misses.run ⟨ctx, changed, default⟩ op h
          guard (out.hasDoneAction == changed)
      else none
    guard (failure.interpret ctx first).isNone

#guard checkDriver.isSome

private def checkResults : Option Unit := do
  let text := r#""builtin.module"() ({
    %a = "arith.constant"() <{value = 255 : i8}> : () -> i8
    %b = "arith.constant"() <{value = 3 : i8}> : () -> i8
    %s, %f = "arith.addui_extended"(%a, %b) : (i8, i8) -> (i8, i1)
    %ok = "arith.andi"(%f, %f) : (i1, i1) -> i1
    %bad = "arith.andi"(%s, %s) : (i8, i8) -> i8
  }) : () -> ()"#
  let flag : PatternDef := ⟨_, _, viaFlag⟩
  let ps := [flag, ⟨_, _, pairRule⟩, flag]
  check text 5 ps
  let (ctx, mod, _) ← (Input.parseSourceString text.toUTF8).toOption
  let add := Nat.repeat (fun op : OperationPtr => op.next! ctx.raw) 2 (mod.body! ctx.raw)
  let ok := add.next! ctx.raw
  let bad := ok.next! ctx.raw
  if h : add.InBounds ctx.raw then
    let out ← (Optimized.compile ps).run ⟨ctx, false, default⟩ add h
    let some sum := (bad.getOperand! out.ctx.raw 0).definingOp? | none
    guard (sum != add && out.hasDoneAction)
    guard (ok.getOperand! out.ctx.raw 0 == (sum.getResult 1 : ValuePtr))
    guard (bad.getOperand! out.ctx.raw 0 == (sum.getResult 0 : ValuePtr))
  else none

#guard checkResults.isSome

end ScopedBytecodeTest
