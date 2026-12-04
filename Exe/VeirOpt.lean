import Exe.VeirOpt.Driver

/-! `veir-opt` without the optional InstCombine rule table; see `Exe.VeirOptInstCombine`. -/

def main (args : List String) : IO Unit := veirOptMain #[] args
