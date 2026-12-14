module

public import Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Puddle.Execution.Projections
import all Veir.PatternRewriter.Basic
import all Veir.IR.Basic

namespace Veir.Puddle.Bytecode
open Scoped Execution Many

abbrev Op := Veir.Operation OpCode
abbrev Layout := Array (Option (Path × Many.Shape))

structure Address where
  base : Nat
  path : Path

inductive Cached where
  | step (s : Step)
  | cached (slot : Nat) (c : OpCode) (test : PropertyMatcher c)

@[inline] def Cached.run (ctx : Context) (regs ops : Matches) : Cached → Option Matches
  | .step s => s.run ctx ops
  | .cached j c t => do
    let v := regs[j]!
    if h : v.2.opType = c then
      guard (t (h ▸ v.2.properties))
      return ops.push v
    else none

end Veir.Puddle.Bytecode
