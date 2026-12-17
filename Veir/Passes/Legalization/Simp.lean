module

import Lean
public import Lean.Meta.Tactic.Simp.SimpTheorems
public import Lean.Meta.Tactic.Simp.Simproc
public meta import Lean.Meta.Tactic.Simp.Attr

public section

/-- Simp set that takes out of a hypothesis `riscv64LegalizerInfo.isLegal op types props = true`
what the legalizer says about `types` and `props`. -/
register_simp_attr legality
