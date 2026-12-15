import UnitTest.ScopedPuddleIR
import UnitTest.ScopedPuddleProgram
import UnitTest.ScopedFrontends
import UnitTest.ScopedExecution
import BenchScoped.Baseline
import Veir.PatternRewriter.Puddle.FastExecution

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

namespace Backends
open Veir.Puddle.Scoped.Program ScopedExecutionTest

/-- Force fresh preparation each iteration. Get the input through an opaque function
to prevent loop hoisting and retain the last closure to keep the work observable. -/
@[noinline, nospecialize] def timeCompile {α : Type u} (label : String)
    (compile : α → CompiledPattern OpCode) (input : Nat → α) (count : Nat := 3000) : IO Unit := do
  let output ← IO.mkRef (compile (input 0))
  let start ← IO.monoNanosNow
  for i in [:count] do
    output.set (compile (input i))
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{label} {count} preparations, {elapsed / count} ns/op"

@[noinline] def timeMatch (label : String) (test : IRContext OpCode → OperationPtr → Bool)
    (ctx : IRContext OpCode) (op : OperationPtr) (expected : Nat) (count : Nat := 30000) : IO Unit := do
  let mut hits := 0
  let start ← IO.monoNanosNow
  for _ in [:count] do
    if test ctx op then hits := hits + 1
  let elapsed := (← IO.monoNanosNow) - start
  unless hits == expected do throw (IO.userError s!"{label} expected {expected} hits, got {hits}")
  IO.println s!"{label} {hits}/{count} hits, {elapsed / count} ns/op"

def compare (name input : String) (offset : Nat) (prod : Pattern OpCode)
    (p : PatternDef) (late : Option Nat := none) : IO Unit := do
  let some (ctx, mod, _) := (Input.parseSourceString input.toUTF8).toOption
    | throw (IO.userError "parse failed")
  let first := mod.body! ctx.raw
  let nth := fun (i : Nat) => Nat.repeat (fun op : OperationPtr => op.next! ctx.raw) i first
  let lowered := p.lower
  let direct := p.compileDirect
  let probes : List (String × (IRContext OpCode → OperationPtr → Bool)) := [
    ("puddle", fun ctx op => (prod.matcher.run ctx op).isSome),
    ("fast", prod.matcher.compileTest.run),
    ("lowered", fun ctx op => (lowered.matcher.run ctx op).isSome),
    ("loweredFast", lowered.matcher.compileTest.run),
    ("direct", fun ctx op => (direct.matchRoot ctx op).isSome)]
  let patterns : List (String × CompiledPattern OpCode) := [
    ("puddle", prod.compile), ("fast", prod.compileFast),
    ("lowered", lowered.compile), ("loweredFast", lowered.compileFast), ("direct", ⟨direct.run⟩)]
  IO.println s!"{name}/prepare"
  let compilers := [("puddle", Pattern.compile (OpInfo := OpCode)), ("fast", Pattern.compileFast)]
  for (label, compile) in compilers ++ compilers.reverse do timeCompile label compile (fun _ => prod)
  let scenarios := [("hit", nth offset, 30000), ("opcode", first, 0)] ++
    late.toList.map (fun i => ("late", nth i, 0))
  for (kind, op, hits) in scenarios do
    unless agree prod.compileLocal.run prod.interpret ctx op &&
        agree lowered.compileLocal.run lowered.interpret ctx op &&
        agree direct.interpret lowered.interpret ctx op && agree direct.interpret prod.interpret ctx op do
      throw (IO.userError s!"{name} {kind}: inconsistent replacements")
    IO.println s!"{name}/{kind}/match"
    for (label, test) in probes ++ probes.reverse do timeMatch label test ctx.raw op hits
    IO.println s!"{name}/{kind}/rewrite"
    for (label, pat) in patterns ++ patterns.reverse do timeRule label pat ctx #[op] 30000 (some hits)

  -- One hit, a same-opcode rejection when available, and two cheap misses.
  IO.println s!"{name}/mixed/rewrite"
  let mixed := #[nth offset, (late.map nth).getD first, first, first]
  for (label, pat) in patterns ++ patterns.reverse do timeRule label pat ctx mixed 30000 (some 7500)

def run : IO Unit := do
  compare "addZero" Frontends.sample 2 RISCV.matchAdd ScopedFrontends.Do.addZero (some 3)
  compare "addi" Frontends.sample 3 RISCV.matchAddi ScopedFrontends.Do.addi (some 2)
  compare "mask" Frontends.sample 5 RISCV.matchMask ScopedFrontends.Do.mask
  compare "extend" Frontends.sample 7 RISCV.matchExtend ScopedFrontends.Do.extend (some 6)
  compare "packLow" packSample 4 RISCV.matchLow packLow
  compare "packHigh" highSample 5 RISCV.matchHigh packHigh

namespace Dag
open Monadic

-- Force compilation before packaging the rewrite closure for timeCompile.
@[noinline, nospecialize] def compileDirect (r : PatternDef) : CompiledPattern OpCode :=
  let e := r.compileDirect
  ⟨e.run⟩

/-- Both branches use the previous result and the original leaf. Only
the final SSA value escapes, regardless of the number of diamonds. -/
def diamonds (leaf : Value) : Nat → Value → MatchM Value
  | 0, x => pure x
  | n + 1, x => do
    let a ← operation (.riscv .add) [x, leaf] [← attr RegisterType]
    let b ← operation (.riscv .xor) [x, leaf] [← attr RegisterType]
    let y ← operation (.riscv .or) [a.res 0, b.res 0] [← attr RegisterType]
    diamonds leaf n (y.res 0)

def graph (n : Nat) : MatchM Value := do
  let leaf ← operation (.riscv .li) [] [← attr RegisterType] (fun p => p.value == 42)
  diamonds (leaf.res 0) n (leaf.res 0)

def rule (n : Nat) (helper : Bool) : Option PatternDef := do
  let q := graph n
  let body ← if helper then do
    let some m := buildMatcher (do return (← q, Var.unit)) | none
    pure (useMatcher m)
  else pure q
  let d ← reify do
    let v ← body
    let user := root (.test .test) [v] []
    rewriteRoot user do
      let _ ← createOp (.test .test) [v] [] user.properties
      replace []
  if h : d.check then return d.seal h else none

def input (n immediate : Nat) : String := Id.run do
  let mut s := "\"builtin.module\"() ({\n  %v0 = \"riscv.li\"() <{value = " ++
    toString immediate ++ " : i64}> : () -> !riscv.reg\n"
  let ty := " : (!riscv.reg, !riscv.reg) -> !riscv.reg\n"
  for i in [:n] do
    s := s ++ s!"  %a{i} = \"riscv.add\"(%v{i}, %v0){ty}"
    s := s ++ s!"  %b{i} = \"riscv.xor\"(%v{i}, %v0){ty}"
    s := s ++ s!"  %v{i+1} = \"riscv.or\"(%a{i}, %b{i}){ty}"
  return s ++ s!"  \"test.test\"(%v{n}) : (!riscv.reg) -> ()\n}) : () -> ()"

def run : IO Unit := do
  for n in [1, 4, 16, 64] do
    let count := max 1000 (30000 / n)
    for helper in [true, false] do
      let name := s!"{if helper then "helper" else "inline"}/{3 * n + 1}"
      let some p := rule n helper | throw (IO.userError s!"{name} invalid graph")
      let lower := p.lower
      let direct := p.compileDirect
      let probes : List (String × (IRContext OpCode → OperationPtr → Bool)) := [
        ("puddle", fun ctx op => (lower.matcher.run ctx op).isSome),
        ("fast", lower.matcher.compileTest.run),
        ("direct", fun ctx op => (direct.matchRoot ctx op).isSome)]
      let patterns : List (String × CompiledPattern OpCode) := [
        ("puddle", lower.compile), ("fast", lower.compileFast), ("direct", ⟨direct.run⟩)]
      IO.println s!"{name}/prepare"
      let reps := max 10 (1000 / n)
      timeCompile "puddle" Pattern.compile (fun _ => lower) reps
      timeCompile "fast" Pattern.compileFast (fun _ => lower) reps
      timeCompile "direct" compileDirect (fun _ => p) reps
      for (kind, imm, hits) in [("hit", 42, count), ("late", 43, 0)] do
        let some (ctx, mod, _) := (Input.parseSourceString (input n imm).toUTF8).toOption
          | throw (IO.userError s!"{name} parse failed")
        let op := Nat.repeat (fun o : OperationPtr => o.next! ctx.raw) (3 * n + 1) (mod.body! ctx.raw)
        unless agree direct.interpret lower.interpret ctx op && agree lower.compileLocal.run lower.interpret ctx op do
          throw (IO.userError s!"{name} {kind} inconsistent replacements")
        IO.println s!"{name}/{kind}/match"
        for (label, probe) in probes ++ probes.reverse do timeMatch label probe ctx.raw op hits count
        if hits > 0 then
          IO.println s!"{name}/hit/rewrite"
          for (label, pat) in patterns ++ patterns.reverse do timeRule label pat ctx #[op] count (some hits)
end Dag

end Backends

def main (args : List String) : IO Unit := do
  if args.contains "--dag" then return ← Backends.Dag.run
  if args.contains "--backends" then return ← Backends.run
  if args.contains "--frontends" then return ← Frontends.run
  compareRules "add" sample 2 RISCV.benchmarkAdd addZero.forward.compile
  compareRules "addi" ScopedProgramTest.sample 4 RISCV.benchmarkAddi
    (ScopedProgramTest.foldAdd false).lower.compile
  compareRules "pack low" packSample 4 RISCV.benchmarkLow packPattern.compile
  compareRules "pack high" highSample 5 RISCV.benchmarkHigh highPattern.compile
