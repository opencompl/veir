module

import Veir.Input
import Veir.Passes.LLVMToGMIR

open Veir

/-- Parse a fresh module for each timed pass so the rewriter owns the context. -/
@[noinline] def timePass (path : String) (input : ByteArray) : IO Nat := do
  let .ok (ctx, op, _) := Input.parseSourceString input path
    | throw (IO.userError s!"failed to parse {path}")
  if h : op.InBounds ctx.raw then
    let start ← IO.monoNanosNow
    let result ← (LLVMToGMIRPass.run {} ctx op h).run
    let stop ← IO.monoNanosNow
    if let .error err := result then throw (IO.userError s!"{path}: {err}")
    return stop - start
  else
    throw (IO.userError s!"missing root in {path}")

public def main (args : List String) : IO Unit := do
  let runs :: paths := args | throw (IO.userError "expected a repetition count and input paths")
  let inputs ← paths.mapM fun (p : String) => do return (p, ← IO.FS.readBinFile p)
  if inputs.isEmpty then throw (IO.userError "empty corpus")
  for i in [:runs.toNat! + 1] do
    let mut elapsed := 0
    for (path, bytes) in inputs do
      elapsed := elapsed + (← timePass path bytes)
    if i > 0 then IO.println elapsed
