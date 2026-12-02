module

import Lean
public import Lean.Meta.Tactic.Simp.SimpTheorems
public import Lean.Meta.Tactic.Simp.Simproc
public meta import Lean.Meta.Tactic.Simp.Attr

public section

/- Simp set converting safe operations to their unsafe (!) counterparts. -/
register_simp_attr eq_bang

/- Simp set for folding away `Dialect`.propertiesOf calls -/
register_simp_attr properties_of

/- Simp sets for reducing operation memory effects and terminator information. -/
register_simp_attr get_effects
register_simp_attr is_terminator

namespace Veir

/-- Specifications may branch on propositions without supplying an executable
allocation test. This fallback is deliberately noncomputable; ordinary decidable
comparisons still use their computable instances. -/
noncomputable scoped instance (priority := 100) proofPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

end Veir
