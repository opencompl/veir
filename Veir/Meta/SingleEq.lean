module

public meta import Lean.Meta.Eqns

/-!
# `single_eq` Attribute

This file defines `single_eq`, an attribute that changes which equations are generated for a given
definition. Instead of generating one equation per toplevel match branch, it generates a single
equation that unfolds the definition to its body.

This attribute is used for performance reasons, as it avoids generating a large number of
equations, and also reduces significantly the size of the generated `.olean` files (currently,
functions with toplevel matches generates code quadratic in the number of branches).
-/

namespace Veir

open Lean Meta

/-- Use `f.eq_def` as the sole equation of `f`. On large matches this avoids generating
a splitter for the individual branches, which currently results in quadratic code generation.
Place `single_eq` before attributes such as `simp` that request the equations when registering
the definition. -/
public meta initialize singleEqAttr : TagAttribute ←
  registerTagAttribute `single_eq "Use the unfolding theorem as the only equation."

meta initialize
  registerGetEqnsFn fun decl => do
    unless singleEqAttr.hasTag (← getEnv) decl do return none
    let some eq ← getUnfoldEqnFor? decl (nonRec := true) | return none
    return some #[eq]

end Veir
