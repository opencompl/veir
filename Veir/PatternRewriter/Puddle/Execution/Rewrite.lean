module

public import Veir.PatternRewriter.Puddle.Execution.Direct
import all Veir.PatternRewriter.Puddle.Execution.Direct
import all Veir.PatternRewriter.Puddle.Execution.Basic

/-! # Single-pattern compilation to a full rewrite

Prepare `p.compile` once and pass its `run` field to the greedy driver.
Only the backwards graph walk uses lowered declarations. Checks and
creation compile from scoped references.
-/

namespace Veir.Puddle.Scoped

/-- Compile structural matching, deferred checks and creation once per rule. -/
public def Pattern.compile (r : Pattern Γ Δ) : CompiledPattern OpCode :=
  {run := (Direct.compile r).run}

/-- Keep the compiled value outside the loop over candidate operations. -/
public def PatternDef.compile (p : PatternDef) : CompiledPattern OpCode :=
  p.rule.compile

end Veir.Puddle.Scoped
