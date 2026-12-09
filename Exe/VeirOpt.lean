import Exe.VeirOpt.Driver

/-! `veir-opt` with the built-in rewrite patterns. -/

def main (args : List String) : IO Unit := veirOptMain #[] args
