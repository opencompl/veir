import UnitTest.ScopedPuddleIR
import UnitTest.ScopedPuddleProgram
import UnitTest.ScopedFrontends
import BenchScoped.Baseline

open Veir Veir.Puddle ScopedPuddleIRTest

/-- Time the compiled rewrite, including creating operations, rewiring and erasing.
Each run starts from the same immutable input. Exclude parsing and compilation. -/
@[noinline] def timeRule (label : String) (pattern : CompiledPattern OpCode)
    (ctx : WfIRContext OpCode) (ops : Array OperationPtr) (count : Nat) (expected : Option Nat := none) : IO Unit := do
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
  if let some n := expected then
    unless n == hits do throw (IO.userError s!"{label} expected {n} hits, got {hits}")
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

namespace Frontends
open ScopedFrontends

def sample := r#""builtin.module"() ({
  %x = "riscv.li"() <{value = 42 : i64}> : () -> !riscv.reg
  %zero = "riscv.li"() <{value = 0 : i64}> : () -> !riscv.reg
  %a = "riscv.add"(%x, %zero) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %b = "riscv.add"(%a, %x) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %s = "riscv.srli"(%x) <{value = 63 : i64}> : (!riscv.reg) -> !riscv.reg
  %m = "riscv.andi"(%s) <{value = 1 : i64}> : (!riscv.reg) -> !riscv.reg
  %u = "riscv.zextw"(%x) : (!riscv.reg) -> !riscv.reg
  %v = "riscv.zextw"(%u) : (!riscv.reg) -> !riscv.reg
  "test.test"(%a, %b, %m, %v) : (!riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg) -> ()
}) : () -> ()"#

def run : IO Unit := do
  let some (ctx, mod, _) := (Input.parseSourceString sample.toUTF8).toOption
    | throw (IO.userError "parse failed")
  let a := mod.body! ctx.raw
  for (name, offset, prod, monad, syntaxRule) in [
      ("addZero", 2, RISCV.benchmarkAdd, Do.addZero, Syntax.addZero),
      ("addi", 3, RISCV.benchmarkAddi, Do.addi, Syntax.addi),
      ("mask", 5, RISCV.benchmarkMask, Do.mask, Syntax.mask),
      ("extend", 7, RISCV.benchmarkExtend, Do.extend, Syntax.extend)] do
    let mut target := a
    for _ in [:offset] do target := target.next! ctx.raw
    IO.println name
    let pats := [("ordinary", prod), ("monad", monad.lower.compile), ("syntax", syntaxRule.lower.compile)]
    for (ops, hits) in [(#[target], 30000), (#[target, a, a, a], 7500), (#[a], 0)] do
      for (label, pat) in pats ++ pats.reverse do
        timeRule label pat ctx ops 30000 (some hits)

end Frontends

def main (args : List String) : IO Unit := do
  if args.contains "--frontends" then return ← Frontends.run
  compareRules "add" sample 2 RISCV.benchmarkAdd addZero.forward.compile
  compareRules "addi" ScopedProgramTest.sample 4 RISCV.benchmarkAddi
    (ScopedProgramTest.foldAdd false).lower.compile
  compareRules "pack low" packSample 4 RISCV.benchmarkLow packPattern.compile
  compareRules "pack high" highSample 5 RISCV.benchmarkHigh highPattern.compile
