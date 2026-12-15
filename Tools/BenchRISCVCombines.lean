module

import Veir.Input
import Veir.PatternRewriter.Puddle.ScopedMany
import all Veir.Passes.RISCVCombines.Combine

/-! Time the entire greedy pass on fresh modules. Parsing is outside the timed
region and each input is consumed once so that the IR stays unshared. -/

open Veir

@[noinline] def timePass (path : String) (input : ByteArray) : IO Nat := do
  let .ok (ctx, op, _) := Input.parseSourceString input path
    | throw (IO.userError s!"failed to parse {path}")
  let start ← IO.monoNanosNow
  let some _ := RISCV.Combine.run ctx op | throw (IO.userError s!"failed to rewrite {path}")
  return (← IO.monoNanosNow) - start

open Puddle.Scoped.Program

/-- Time preparation from already closed rules. Keep the list and config as
parameters so the compiler cannot lift the entire index into a constant. -/
@[noinline] def timePrepare (ps : List PatternDef) (cfg : Option Many.Config) : IO Nat := do
  let start ← IO.monoNanosNow
  let count := match cfg with
    | none => (ps.map PatternDef.compileDirect).length
    | some c => (Many.compileMany ps c).size
  let stop ← IO.monoNanosNow
  if count == 0 then throw (IO.userError "empty rule list")
  return stop - start

public def main (args : List String) : IO Unit := do
  if let ["--prepare", runs] := args then
    for (name, cfg) in [("linear", none), ("root", some {budget := 0}),
        ("one", some {budget := 1}), ("dag", some {}), ("production", some RISCV.combineConfig)] do
      for i in [:runs.toNat! + 1] do
        let ns ← timePrepare RISCV.combineRules cfg
        if i > 0 then IO.println s!"{name} {ns}"
    return
  let runs :: paths := args | throw (IO.userError "expected a repetition count and input paths")
  let inputs ← paths.mapM fun (p : String) => do return (p, ← IO.FS.readBinFile p)
  if inputs.isEmpty then throw (IO.userError "empty input corpus")
  for i in [:runs.toNat! + 1] do
    let mut elapsed := 0
    for (path, bytes) in inputs do
      elapsed := elapsed + (← timePass path bytes)
    if i > 0 then IO.println s!"{elapsed}"
