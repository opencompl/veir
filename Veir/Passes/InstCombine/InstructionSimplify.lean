module

public import Veir.PatternRewriter.Puddle.Builders
public import Veir.PatternRewriter.Puddle.Execution

/-!
Scalar ports of `llvm-tic/rules/InstCombineSimplifyRules.td` (Apache-2.0 WITH
LLVM-exception), written as Puddle patterns. Rule names follow that file.

Commutative nodes expand into ordered Puddle alternatives, including nested
nodes. A node needs no alternatives when swapping its operands only renames the
pattern's variables, as for the root of `(a ^ c) ^ (b ^ c)`. One-use checks are
profitability guards, not semantic assumptions.
Named uncompiled patterns are exposed for `Puddle.CTree.Pattern.Valid` proofs.

This module and its proofs are not part of the default build: they are the
`VeirInstCombine` library, linked only into `veir-opt-instcombine`, which passes
`rules` to the `instcombine` and `apply-patterns` passes. Build both with
`make instcombine`.
-/

namespace Veir.InstructionSimplify

open Puddle

public section

private def orient (swaps index : Nat) (a b : Handle OpCode .value) :
    Array (Handle OpCode .value) :=
  if swaps.testBit index then #[b, a] else #[a, b]

/-- Compile once, retaining the authored orientation before its alternatives. -/
private def compileVariants (commutativeNodes : Nat) (pattern : Nat → Pattern OpCode) :
    Array (CompiledPattern OpCode) :=
  (Array.range (2 ^ commutativeNodes)).map fun swaps => (pattern swaps).compile

set_option linter.unusedVariables false

-- InstCombineSimplifyRules.td:5448
/-- `(a ^ c) ^ (b ^ c)` to `a ^ b`, when both inner xors have no other uses. -/
def xor_pair_common_operand_cancel_pattern (swaps : Nat) : Pattern OpCode :=
  Pattern.Builder
    (do
      let t0 ← MatchProg.type (Attr := IntegerType) (fun t => t.bitwidth > 0)
      let a3 ← MatchProg.value t0
      let c4 ← MatchProg.value t0
      let op2 ← MatchProg.operation (.llvm .xor) (orient swaps 0 a3 c4) #[t0]
      let b6 ← MatchProg.value t0
      let op5 ← MatchProg.operation (.llvm .xor) (orient swaps 1 b6 c4) #[t0]
      let op1 ← MatchProg.root (.llvm .xor) #[op2.res[0]!, op5.res[0]!] #[t0]
      let () ← MatchProg.inspectOperation (Outputs := Unit) op2.op fun ctx op =>
        guard ((op.getResult 0 : ValuePtr).hasOneUse! ctx)
      let () ← MatchProg.inspectOperation (Outputs := Unit) op5.op fun ctx op =>
        guard ((op.getResult 0 : ValuePtr).hasOneUse! ctx)
      return (t0, a3, c4, b6))
    (fun (t0, a3, c4, b6) => do
      let new7 ← CreateProg.operation (.llvm .xor) #[a3, b6] #[t0]
      return new7.res[0]!)
    (fun result => result)

def xor_pair_common_operand_cancel : Array (CompiledPattern OpCode) :=
  compileVariants 2 xor_pair_common_operand_cancel_pattern

/-- Imported rules by source name, in source order. -/
def namedPatterns : Array (String × Array (CompiledPattern OpCode)) := #[
    ("xor_pair_common_operand_cancel", xor_pair_common_operand_cancel)]

/-- Each rule family as one rewrite pattern, keyed by its name, for `instcombine` and
`apply-patterns`. As a constant, the compiled patterns are built only once. -/
def rules : Array (String × RewritePattern OpCode) :=
  namedPatterns.map fun (name, patterns) =>
    (name, RewritePattern.GreedyRewritePattern (patterns.map (·.run)))

end

end Veir.InstructionSimplify
