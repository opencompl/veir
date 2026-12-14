module

public import Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Puddle.Execution.Direct
import all Veir.PatternRewriter.Puddle.Execution.DirectProof

open Veir Veir.Puddle Veir.Puddle.Scoped

namespace ScopedExecutionTest

/-- Keep the original single-rule compiler available to the benchmark
after the pass adds specialized forwarding and in-place execution. -/
public def baseline (p : PatternDef) : CompiledPattern OpCode :=
  {run := (Execution.recipe p.rule).compile.run}

example (p : PatternDef) :
    (baseline p).run = RewritePattern.fromLocalRewrite p.lower.interpret := by
  change (Execution.recipe p.rule).compile.run = RewritePattern.fromLocalRewrite p.rule.lower.interpret
  rw [Executable.run_eq, Execution.interpret_eq_lower]

/-- Measure the general scoped compiler without the later specializations. -/
public def direct (p : PatternDef) : CompiledPattern OpCode :=
  {run := (Direct.compile p.rule).run}

example (p : PatternDef) :
    (direct p).run = RewritePattern.fromLocalRewrite p.lower.interpret := by
  change (Direct.compile p.rule).run = RewritePattern.fromLocalRewrite p.rule.lower.interpret
  rw [Executable.run_eq, Direct.interpret_eq]

end ScopedExecutionTest
