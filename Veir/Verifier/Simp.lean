module

import Lean
public import Lean.Meta.Tactic.Simp.SimpTheorems
public import Lean.Meta.Tactic.Simp.Simproc
public meta import Lean.Meta.Tactic.Simp.Attr

public section

/-- Simp set that takes out of a hypothesis `IsFromVerifiedOp opcode operandTypes resultTypes props`
what the verifier of `opcode` says about the types and `props`. -/
register_simp_attr verified
