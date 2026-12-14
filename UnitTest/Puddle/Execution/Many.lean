import Veir.PatternRewriter.Puddle.Execution.InPlace
import UnitTest.Puddle.Execution.Direct
import UnitTest.Puddle.IR.Scoped.Examples

open Veir Puddle.Scoped ScopedExecutionTest ScopedProgramTest

namespace ScopedManyTest

-- Selection is stable for every budget, including a linear residual scan.
example (ps : List PatternDef) (a b : Many.Config) :
    (Many.compileMany ps a).run = (Many.compileMany ps b).run := by
  rw [Many.run_eq, Many.run_eq]

def configs : List Many.Config :=
  [{ budget := 0 }, { budget := 1 }, {}, { budget := 16, minRows := 1 },
   { strategy := .tree }, { strategy := .tree, budget := 1 },
   { strategy := .tree, extraCopies := 0 }, { strategy := .tree, minRows := 1 },
   { strategy := .explicit }, { strategy := .shared }, { strategy := .shared, budget := 0 },
   { strategy := .shared, extraCopies := 0 }, { strategy := .shared, minRows := 1 }]

def checkOrder : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
  let first := mod.body! ctx.raw
  let add := Nat.repeat (fun op : OperationPtr => op.next! ctx.raw) 6 first
  let specific := ScopedMatchers.addZero false
  let wildcard := ScopedCreation.copyAdd
  let reject := ScopedChecks.checkedAdd false true
  let fatal : PatternDef := ⟨_, _, rebuild true⟩
  for cfg in configs do
    for (ps, expected) in [
        ([reject, specific, wildcard], specific),
        ([reject, wildcard, specific], wildcard),
        ([wildcard, specific], wildcard),
        ([reject, reject, specific], specific)] do
      let t := Many.compileMany ps cfg
      guard (agree t.interpret expected.lower.interpret ctx add)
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

-- Exercise actual worklist updates for a scalar forward, two creations in
-- insertion order, and a failing native creation with a matching fallback.
private def checkFused : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString ScopedInputs.sample.toUTF8).toOption
  let a := mod.body! ctx.raw
  let b := a.next! ctx.raw
  let sum := b.next! ctx.raw
  let user := Nat.repeat (fun op : OperationPtr => op.next! ctx.raw) 3 sum
  let specific := ScopedFrontends.Do.addZero
  let wildcard := ScopedCreation.copyAdd
  let fatal : PatternDef := ⟨_, _, rebuild true⟩
  for cfg in configs do
    if h : sum.InBounds ctx.raw then
      let rw : PatternRewriter OpCode := ⟨ctx, false, default⟩
      let forward ← (Many.compileFused [specific, wildcard] cfg).run rw sum h
      guard (forward.hasDoneAction && user.getOperand! forward.ctx.raw 0 == (a.getResult 0 : ValuePtr))
      let created ← (Many.compileFused [wildcard, specific] cfg).run rw sum h
      let raw := created.ctx.raw
      let add := b.next! raw
      let addi := add.next! raw
      guard (created.hasDoneAction && !created.worklist.isEmpty)
      guard (add != sum && add.getOpType! raw == .riscv .add && addi.getOpType! raw == .riscv .addi)
      guard (addi.getOperand! raw 0 == (add.getResult 0 : ValuePtr))
      guard (user.getOperand! raw 0 == (addi.getResult 0 : ValuePtr))
    else failure
    if h : a.InBounds ctx.raw then
      let rw : PatternRewriter OpCode := ⟨ctx, true, default⟩
      let miss ← (Many.compileFused [specific] cfg).run rw a h
      guard miss.hasDoneAction
      guard ((Many.compileFused [fatal, ScopedCreation.copyLi] cfg).run rw a h).isNone
    else failure

#guard checkFused.isSome

-- Leave a hole before add and an out-of-range slot for li. An unnumbered
-- root in the rule list must switch the entire plan to the general index.
private def slots : Many.RootSlots where
  slot
    | .riscv .add => some 1
    | .riscv .li => some 2
    | _ => none
  decode
    | 1 => .riscv .add
    | _ => .riscv .li
  inverse := by
    intro c i h
    split at h <;> simp at h <;> subst i <;> rfl

private def checkDense : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString ScopedInputs.sample.toUTF8).toOption
  let a := mod.body! ctx.raw
  let sum := (a.next! ctx.raw).next! ctx.raw
  let ps := [ScopedFrontends.Do.addZero, ScopedCreation.copyAdd]
  let pair : PatternDef := ⟨_, _, pairRule⟩
  let dense := (Many.compileFused ps {strategy := .tree}).toDense slots
  let .dense roots := dense | none
  guard (roots.size == 2 && roots[0]?.join.isNone && roots[1]?.join.isSome)
  let mixed := (Many.compileFused (pair :: ps)).toDense slots
  let .fallback _ := mixed | none
  for plan in [dense, mixed] do
    if h : sum.InBounds ctx.raw then
      let after ← plan.run ⟨ctx, false, default⟩ sum h
      let user := Nat.repeat (fun op : OperationPtr => op.next! ctx.raw) 3 sum
      guard (after.hasDoneAction && user.getOperand! after.ctx.raw 0 == (a.getResult 0 : ValuePtr))
    else failure
    if h : a.InBounds ctx.raw then
      let miss ← plan.run ⟨ctx, true, default⟩ a h
      guard miss.hasDoneAction
    else failure

#guard checkDense.isSome

-- Exercise the executor with a change of opcode and optionally of operand order.
open Veir.Puddle.Frontend in
private def replaceAdd (swap : Bool) := pattern do
  let t ← typeOf RegisterType
  let x ← value t
  let y ← value t
  let add := root (.riscv .add) [x, y] [t]
  rewriteRoot add do
    let diff ← createOp (.riscv .sub) (if swap then [y, x] else [x, y]) [t]
    replace [diff.get 0]

private def checkInPlace : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString ScopedInputs.sample.toUTF8).toOption
  let a := mod.body! ctx.raw
  let b := a.next! ctx.raw
  let sum := b.next! ctx.raw
  let user := Nat.repeat (fun op : OperationPtr => op.next! ctx.raw) 3 sum
  let rw : PatternRewriter OpCode := ⟨ctx, false, default⟩
  let plan := fun ps => (Many.compileFused ps {strategy := .tree}).toDense slots
  let same := replaceAdd false
  let swap := replaceAdd true
  if h : sum.InBounds ctx.raw then
    -- The allocating entry point still implements exact reference semantics.
    let allocated ← same.compile.run rw sum h
    guard (sum != b.next! allocated.ctx.raw)
    for run in [same.compile.runInPlace, same.lower.compile.runInPlace,
        (plan [same, swap]).runInPlace] do
      let updated ← run rw sum h
      let raw := updated.ctx.raw
      guard (updated.hasDoneAction && raw.nextID == ctx.raw.nextID)
      guard (b.next! raw == sum && sum.getOpType! raw == .riscv .sub)
      guard (sum.getOperands! raw == sum.getOperands! ctx.raw)
      guard (user.getOperand! raw 0 == (sum.getResult 0 : ValuePtr))
      guard (updated.worklist.indexInStack.contains sum && updated.worklist.indexInStack.contains user)
    -- The first rule wins even when only the second can reuse the root.
    for run in [swap.compile.runInPlace, swap.lower.compile.runInPlace,
        (plan [swap, same]).runInPlace] do
      let changed ← run rw sum h
      let raw := changed.ctx.raw
      let fresh := b.next! raw
      guard (fresh != sum && fresh.getOpType! raw == .riscv .sub)
      guard (fresh.getOperands! raw == (sum.getOperands! ctx.raw).reverse)
      guard (user.getOperand! raw 0 == (fresh.getResult 0 : ValuePtr))
  else failure
  if h : a.InBounds ctx.raw then
    let active := {rw with hasDoneAction := true}
    let miss ← same.compile.runInPlace active a h
    guard (!miss.hasDoneAction && miss.worklist.isEmpty)
    let merged ← (plan [same]).runInPlace active a h
    guard (merged.hasDoneAction && merged.worklist.isEmpty)
    let fatal : PatternDef := ⟨_, _, rebuild true⟩
    guard ((plan [fatal, ScopedCreation.copyLi]).runInPlace rw a h).isNone
  else failure

#guard checkInPlace.isSome

-- Clients can traverse the compiled branches without opening any Lean predicate.
private partial def packedSize : Many.Packed → Nat × Nat
  | .leaf rs => (0, rs.length)
  | .test _ _ yes other =>
    let (d, n) := packedSize yes
    let (e, m) := packedSize other
    (1 + max d e, n + m)
  | .table _ _ children other =>
    let (depth, entries) := children.foldl (fun (d,n) t =>
      let (e, m) := packedSize t
      (max d e, n + m)) (packedSize other)
    (1 + depth, entries)

def depth : Many.Decision → Nat
  | .packed t => (packedSize t).1
  | .leaf _ => 0
  | .choice a b => max (depth a) (depth b)
  | .switch _ keys branch => 1 + keys.foldl (fun d k => max d (depth (branch k))) 0

-- Count the references in every reachable leaf. A choice would imply a
-- continuation after a failed branch and is forbidden in tree mode.
private def treeEntries : Many.Decision → Option Nat
  | .packed t => some (packedSize t).2
  | .choice .. => none
  | .leaf rs => some rs.length
  | .switch _ keys branch => keys.foldlM (fun n k => do return n + (← treeEntries (branch k))) 0

private def checkTree : Option Unit := do
  let specific := ScopedMatchers.addZero false
  let wildcard := ScopedCreation.copyAdd
  let rules := [ScopedChecks.checkedAdd false true, wildcard, specific]
  let tree := Many.compileMany rules { strategy := .tree }
  let some d := tree[OpCode.riscv .add]? | none
  guard (treeEntries d == some 4)
  let .switch _ keys child := d | none
  guard (keys.length == 2)
  guard (treeEntries (child none) == some 1)
  guard (treeEntries (child (some ⟨.riscv .li, 1, 0⟩)) == some 3)
  -- A producer shape absent from the table must still reach the wildcard.
  let text := r#""builtin.module"() ({
    %x = "riscv.li"() <{value = 0 : i64}> : () -> !riscv.reg
    %y = "riscv.add"(%x, %x) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %z = "riscv.add"(%x, %y) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  }) : () -> ()"#
  let (ctx, mod, _) ← (Input.parseSourceString text.toUTF8).toOption
  let add := Nat.repeat (fun op : OperationPtr => op.next! ctx.raw) 2 (mod.body! ctx.raw)
  for strategy in [Many.Strategy.tree, .explicit, .shared] do
    let t := Many.compileMany rules { strategy }
    let some branch := t[OpCode.riscv .add]? | none
    guard (treeEntries branch == some 4)
    guard (agree t.interpret wildcard.lower.interpret ctx add)
  -- With no extra copies available, keep a single ordered leaf.
  let capped := Many.compileMany rules { strategy := .tree, extraCopies := 0 }
  let some (.leaf rs) := capped[OpCode.riscv .add]? | none
  guard (rs.length == rules.length)
  -- A split without wildcards still fits in that budget, even at depth two.
  let packs := Many.compileMany [packHigh, packHigh] { strategy := .tree, extraCopies := 0 }
  let some pack := packs[OpCode.riscv .or]? | none
  guard (depth pack > 1 && treeEntries pack == some 2)

#guard checkTree.isSome

-- Synthetic matrix for the compiler only. Every row constrains a different
-- path, so splitting all paths without a limit would double the branches
-- at each level. Do not execute these hand-edited facts.
private def checkGrowth : Option Unit := do
  let base := Many.prepare ScopedCreation.copyAdd
  let rows := (List.range 32).map fun i =>
    { base with facts := [([(i, 0)], ⟨.riscv .li, 1, 0⟩)] }
  for strategy in [Many.Strategy.tree, .explicit, .shared] do
    for spare in [0, 1, 3, 8] do
      let t := Many.index {strategy, budget := 16, extraCopies := spare} rows
      let some d := t[OpCode.riscv .add]? | none
      let entries ← treeEntries d
      guard (entries ≤ (spare + 1) * rows.length)
      if spare > 0 then guard (entries > rows.length)

#guard checkGrowth.isSome

def checkPaths : Option Unit := do
  let ps := [packLow, packHigh, packLow]
  -- These two real rules share two unary tests, then require different
  -- producer shapes. Exercise the dense table as well as its single-key parent.
  for strategy in [Many.Strategy.explicit, .shared] do
    let t := Many.compileMany ps { strategy }
    let some (.packed (.test _ _ (.test _ _ (.table _ slots children _) _) _)) :=
      t[OpCode.riscv .or]? | none
    guard (slots.size == 2 && children.size == 2)
    guard (slots.contains ⟨.riscv .slli, 1, 1⟩ && slots.contains ⟨.riscv .lbu, 1, 1⟩)
  let pathDepth := fun cfg => ((Many.compileMany ps cfg)[OpCode.riscv .or]?.map depth).getD 0
  guard (pathDepth { budget := 0 } == 0)
  guard (pathDepth { budget := 1 } == 1)
  guard (pathDepth {} > 1)
  guard ((Many.prepare packHigh).facts.any fun (p, _) => p.length == 2)
  for (text, n) in [(ScopedInputs.packSample, 6), (ScopedInputs.highSample, 7)] do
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
    if h : add.InBounds ctx.raw then
      let after ← (Many.compileFused ps cfg).run ⟨ctx, false, default⟩ add h
      guard (after.hasDoneAction && !after.worklist.isEmpty)
      guard (ok.getOperand! after.ctx.raw 0 == xs[1]! && bad.getOperand! after.ctx.raw 0 == xs[0]!)
    else failure
    let some (_, some (_, ys)) := t.interpret ctx ok | none
    guard (ys == #[(add.getResult 1 : ValuePtr)])
    let some (_, none) := t.interpret ctx bad | none
  return ()

#guard checkResults.isSome

end ScopedManyTest
