module

import Veir.Input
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

public def main (args : List String) : IO Unit := do
  let runs :: paths := args | throw (IO.userError "expected a repetition count and input paths")
  let inputs ← paths.mapM fun (p : String) => do return (p, ← IO.FS.readBinFile p)
  if inputs.isEmpty then throw (IO.userError "empty input corpus")
  for i in [:runs.toNat! + 1] do
    let mut elapsed := 0
    for (path, bytes) in inputs do
      elapsed := elapsed + (← timePass path bytes)
    if i > 0 then IO.println s!"{elapsed}"
