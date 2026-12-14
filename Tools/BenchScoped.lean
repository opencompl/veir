import UnitTest.ScopedPuddleIR
import UnitTest.ScopedPuddleProgram
import BenchScoped.Baseline

open Veir Veir.Puddle ScopedPuddleIRTest

/-- Time the compiled rewrite, including creating operations, rewiring and erasing.
Each run starts from the same immutable input. Exclude parsing and compilation. -/
@[noinline] def timeRule (label : String) (pattern : CompiledPattern OpCode)
    (ctx : WfIRContext OpCode) (ops : Array OperationPtr) (count : Nat) : IO Unit := do
  let rw : PatternRewriter OpCode := { ctx, hasDoneAction := false, worklist := .empty }
  let mut hits := 0
  let start ← IO.monoNanosNow
  for i in [:count] do
    let op := ops[i % ops.size]!
    if h : op.InBounds ctx.raw then
      let some after := pattern.run rw op h | throw (IO.userError "rewrite failed")
      if after.hasDoneAction then hits := hits + 1
    else throw (IO.userError "invalid operation")
  let stop ← IO.monoNanosNow
  IO.println s!"{label} {hits}/{count} hits, {(stop - start) / count} ns/op"

def compareRules (name input : String) (distance : Nat)
    (prod candidate : CompiledPattern OpCode) : IO Unit := do
  let some (ctx, mod, _) := (Input.parseSourceString input.toUTF8).toOption
    | throw (IO.userError "parse failed")
  let a := mod.body! ctx.raw
  let mut target := a
  for _ in [:distance] do target := target.next! ctx.raw
  IO.println name
  for ops in [#[target], #[target, a, a, a], #[a]] do
    let runs := [("ordinary", prod), ("scoped", candidate), ("scoped", candidate), ("ordinary", prod)]
    for (label, pat) in runs do
      timeRule label pat ctx ops 30000

def main : IO Unit := do
  compareRules "add" sample 2 RISCV.benchmarkAdd addZero.forward.compile
  compareRules "addi" ScopedProgramTest.sample 4 RISCV.benchmarkAddi
    (ScopedProgramTest.foldAdd false).lower.compile
  compareRules "pack low" packSample 4 RISCV.benchmarkLow packPattern.compile
  compareRules "pack high" highSample 5 RISCV.benchmarkHigh highPattern.compile
