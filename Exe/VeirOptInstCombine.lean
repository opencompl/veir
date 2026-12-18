import Exe.VeirOpt.Driver
import Veir.Passes.InstCombine.InstructionSimplify

/-!
`veir-opt-instcombine` supplies `Veir.InstructionSimplify.rules` to `veirOptMain`, extending
the `instcombine` and `apply-patterns` passes. It is not a default target; build it with
`make instcombine`.
-/

def main (args : List String) : IO Unit := veirOptMain Veir.InstructionSimplify.rules args
