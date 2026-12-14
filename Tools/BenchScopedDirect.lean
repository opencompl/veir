import UnitTest.Puddle.Execution.Direct
import UnitTest.Puddle.Execution.Baseline

/-! Run with `lake exe bench-scoped-direct 6`. Each round times both compilers
twice in ABBA order. All timings exclude parsing. The execution benchmark
reuses the same immutable input, so successful hits include copying a small
context. The owned benchmark consumes a freshly parsed module each time. -/

open Veir Veir.Puddle Veir.Puddle.Scoped ScopedExecutionTest

abbrev Compiler := PatternDef → CompiledPattern OpCode
abbrev Timed := IO Nat

@[noinline, nospecialize] def prepare (compile : Compiler) (input : Nat → PatternDef) (count : Nat) : Timed := do
  let ref ← IO.mkRef (compile (input 0))
  let start ← IO.monoNanosNow
  for i in [:count] do ref.set (compile (input i))
  return (← IO.monoNanosNow) - start

@[noinline] def execute (pattern : CompiledPattern OpCode) (ctx : WfIRContext OpCode)
    (op : OperationPtr) (hit : Bool) (count : Nat) : Timed := do
  let rw : PatternRewriter OpCode := ⟨ctx, false, default⟩
  if h : op.InBounds rw.ctx.raw then
    let mut hits := 0
    let start ← IO.monoNanosNow
    for _ in [:count] do
      let some after := pattern.run rw op h | throw (IO.userError "rewrite failed")
      if after.hasDoneAction then hits := hits + 1
    let ns := (← IO.monoNanosNow) - start
    unless hits == (if hit then count else 0) do throw (IO.userError "wrong hit count")
    return ns
  else throw (IO.userError "invalid candidate")

def median (xs : Array Nat) : Float :=
  let xs := xs.qsort (· < ·)
  (xs[xs.size / 2 - 1]! + xs[xs.size / 2]!).toFloat / 2

def compare (name : String) (rounds count : Nat) (base direct : Timed) : IO Unit := do
  let _ ← base
  let _ ← direct
  let mut a := #[]
  let mut b := #[]
  for _ in [:rounds] do
    a := a.push (← base)
    b := b.push (← direct)
    b := b.push (← direct)
    a := a.push (← base)
  let x := median a / count.toFloat
  let y := median b / count.toFloat
  IO.println s!"{name} {x} {y} {100 * (y / x - 1)}"

def measureRule (rounds : Nat) (name : String) (p : PatternDef) (src : String) (off : Nat)
    (hit := true) (scale := 1) : IO Unit := do
  let .ok (ctx, mod, _) := Input.parseSourceString src.toUTF8 | throw (IO.userError "bad input")
  let op := Nat.repeat (fun o : OperationPtr => o.next! ctx.raw) off (mod.body! ctx.raw)
  let n := 5000 / scale
  compare (name ++ "/prepare") rounds n (prepare baseline (fun _ => p) n)
    (prepare direct (fun _ => p) n)
  let m := (if hit then 12000 else 80000) / scale
  compare (name ++ "/run") rounds m (execute (baseline p) ctx op hit m)
    (execute (direct p) ctx op hit m)

namespace Dag
open Veir.Puddle.Frontend

/-- Both branches use the previous result and the original leaf. Only
the final SSA value escapes, regardless of the number of diamonds. -/
def diamonds (leaf : Value) : Nat → Value → MatchM Value
  | 0, x => pure x
  | n + 1, x => do
    let a ← operation (.riscv .add) [x, leaf] [← typeOf RegisterType]
    let b ← operation (.riscv .xor) [x, leaf] [← typeOf RegisterType]
    let y ← operation (.riscv .or) [a.res 0, b.res 0] [← typeOf RegisterType]
    diamonds leaf n (y.res 0)

def graph (n : Nat) : MatchM Value := do
  let leaf ← operation (.riscv .li) [] [← typeOf RegisterType] (fun p => p.value == 42)
  diamonds (leaf.res 0) n (leaf.res 0)

def rule (n : Nat) (helper : Bool) : Option PatternDef := do
  let q := graph n
  let body ← if helper then do
    let some m := buildMatcher (do return (← q, Var.unit)) | none
    pure (useMatcher m)
  else pure q
  reify do
    let v ← body
    let user := root (.test .test) [v] []
    rewriteRoot user do
      let _ ← createOp (.test .test) [v] [] user.properties
      replace []

def input (n immediate : Nat) : String := Id.run do
  let mut s := "\"builtin.module\"() ({\n  %v0 = \"riscv.li\"() <{value = " ++
    toString immediate ++ " : i64}> : () -> !riscv.reg\n"
  let ty := " : (!riscv.reg, !riscv.reg) -> !riscv.reg\n"
  for i in [:n] do
    s := s ++ s!"  %a{i} = \"riscv.add\"(%v{i}, %v0){ty}"
    s := s ++ s!"  %b{i} = \"riscv.xor\"(%v{i}, %v0){ty}"
    s := s ++ s!"  %v{i+1} = \"riscv.or\"(%a{i}, %b{i}){ty}"
  return s ++ s!"  \"test.test\"(%v{n}) : (!riscv.reg) -> ()\n}) : () -> ()"

end Dag

-- Unlike the isolated cases above, each timed pass consumes a fresh module.
def chain (n : Nat) : ByteArray := Id.run do
  let mut s := "\"builtin.module\"() ({\n  %v0 = \"riscv.li\"() <{value = 42 : i64}> : () -> !riscv.reg\n"
  for i in [:n] do
    s := s ++ s!"  %v{i+1} = \"riscv.add\"(%v{i}, %v0) : (!riscv.reg, !riscv.reg) -> !riscv.reg\n"
  return (s ++ s!"  \"test.test\"(%v{n}) : (!riscv.reg) -> ()\n" ++ "}) : () -> ()").toUTF8

@[noinline] def owned (p : CompiledPattern OpCode) (bytes : ByteArray) (n : Nat) : Timed := do
  let .ok (ctx, mod, _) := Input.parseSourceString bytes | throw (IO.userError "bad chain")
  let start ← IO.monoNanosNow
  let some ctx := RewritePattern.applyInContext p.run ctx.markLinear mod
    | throw (IO.userError "pass failed")
  let ns := (← IO.monoNanosNow) - start
  let mut op := (mod.body! ctx.raw).next! ctx.raw
  for _ in [:n] do
    unless op.getOpType! ctx.raw == .riscv .addi do throw (IO.userError "unexpected chain")
    op := op.next! ctx.raw
  return ns

def main (args : List String) : IO Unit := do
  let rounds := max 1 ((args.head?.bind String.toNat?).getD 5)
  IO.println "case baseline_ns direct_ns delta_percent"
  let sample := ScopedProgramTest.sample
  measureRule rounds "forward" ScopedFrontends.Do.addZero sample 6
  measureRule rounds "native" ScopedFrontends.Do.addi sample 4
  measureRule rounds "copyLi" ScopedCreation.copyLi sample 0
  measureRule rounds "copyAdd" ScopedCreation.copyAdd sample 4
  measureRule rounds "guard" ScopedChecks.addZero sample 6
  measureRule rounds "inspect" (ScopedChecks.checkedAdd false false) sample 4
  measureRule rounds "guardMiss" (ScopedChecks.checkedAdd true false) sample 4 false
  measureRule rounds "inspectMiss" (ScopedChecks.checkedAdd false true) sample 4 false
  measureRule rounds "tuple" ScopedChecks.rebuild sample 1
  measureRule rounds "helper" (ScopedMatchers.addi false) sample 4
  measureRule rounds "packLow" packLow ScopedInputs.packSample 4
  measureRule rounds "packHigh" packHigh ScopedInputs.highSample 5
  for helper in [true, false] do
    let some rule := Dag.rule 32 helper | throw (IO.userError "bad graph")
    measureRule rounds (if helper then "dagHelper" else "dagInline") rule (Dag.input 32 42) 97 true 24
  let n := 1000
  let input := chain n
  let checked := ScopedChecks.checkedAdd false false
  compare "ownedChain/run" rounds n (owned (baseline checked) input n) (owned (direct checked) input n)
