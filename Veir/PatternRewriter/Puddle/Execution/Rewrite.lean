module

public import Veir.PatternRewriter.Puddle.Execution.DirectProof
import all Veir.PatternRewriter.Puddle.Execution.DirectProof
import all Veir.PatternRewriter.Puddle.Execution.Direct
import all Veir.PatternRewriter.Puddle.Execution.Basic

/-! # Single-pattern compilation to a full rewrite

Prepare `p.compile` once and pass its `run` field to the greedy driver.
`PatternDef.compile_eq` identifies this rewrite with the standard adapter
applied to the lowered Puddle pattern. Only the backwards graph walk uses
lowered declarations. Checks and creation compile from scoped references.
-/

namespace Veir.Puddle.Scoped

/-- Compile structural matching, deferred checks and creation once per rule. -/
public def Pattern.compile (r : Pattern Γ Δ) : CompiledPattern OpCode :=
  {run := (Direct.compile r).run}

/-- Keep the compiled value outside the loop over candidate operations. -/
public def PatternDef.compile (p : PatternDef) : CompiledPattern OpCode :=
  p.rule.compile

public theorem Pattern.compile_eq (r : Pattern Γ Δ) :
    r.compile.run = RewritePattern.fromLocalRewrite r.lower.interpret := by
  unfold Pattern.compile
  rw [Executable.run_eq, Direct.interpret_eq]

public theorem PatternDef.compile_eq (p : PatternDef) :
    p.compile.run = RewritePattern.fromLocalRewrite p.lower.interpret :=
  p.rule.compile_eq

end Veir.Puddle.Scoped
