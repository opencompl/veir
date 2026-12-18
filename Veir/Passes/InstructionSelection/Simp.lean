module

import Lean
public import Lean.Meta.Tactic.Simp.SimpTheorems
public import Lean.Meta.Tactic.Simp.Simproc
public meta import Lean.Meta.Tactic.Simp.Attr

public section

/- Simp set unfolding the instruction-selection patterns and the builders they use. -/
register_simp_attr isel_pattern

/-- Simp set reducing a normalized instruction-selection validity goal to a statement on the
matched values. -/
register_simp_attr isel

/-- Simp set stating an opened instruction-selection validity goal in the form the bit-blaster
reads: used by `proveIselValid` only, on top of `isel`. -/
register_simp_attr isel_bv
