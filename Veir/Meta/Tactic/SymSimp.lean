module

public import Lean
public meta import Lean.Elab.Tactic.Grind.SimprocDSL

/-! ## Extensions of `Sym.simp` for Veir -/

namespace Lean.Parser.Sym.Simp

/--
`forall_one` simplifies under a single dependent `∀` binder.

The builtin traversal of `Sym.simp` enters a whole dependent telescope `∀ x₁ … xₙ, b` at once and
only simplifies `b`, so a quantifier lemma such as `forall_eq_apply_imp_iff` fires only when the
variables it eliminates are the first of the telescope. With `forall_one` in `pre`, every suffix
`∀ xᵢ … xₙ, b` is simplified as well.
-/
syntax (name := forallOne) "forall_one" : sym_simproc

/--
`control_branches` is `control` that also simplifies the branches of an `if` or `match` whose
condition or discriminants are stuck. A branch is still not visited when the term reduces to
another one, so the unfolding of an interpreter on a concrete opcode stays cheap.
-/
syntax (name := controlBranches) "control_branches" : sym_simproc

end Lean.Parser.Sym.Simp

namespace Veir.Meta

open Lean Meta Sym.Simp Elab Tactic Grind

/-- The simproc behind `forall_one`. -/
public meta def simpForallOne : Simproc := fun e => do
  unless e.isForall do return .rfl
  if e.isArrow then return .rfl
  /- Shorter telescopes are covered by the builtin traversal. -/
  unless e.bindingBody!.isForall && e.bindingBody!.bindingBody!.hasLooseBVar 0 do return .rfl
  unless (← isProp e) do return .rfl
  forallBoundedTelescope e (some 1) fun xs b => withFreshTransientCache do
    match (← simp (← Sym.shareCommon b)) with
    | .rfl _ cd => return mkRflResultCD cd
    | .step b' h _ cd =>
      let α ← inferType xs[0]!
      let u ← getLevel α
      let p ← mkLambdaFVars xs b
      let q ← mkLambdaFVars xs b'
      let h ← mkLambdaFVars xs h
      let e' ← Sym.shareCommon (← mkForallFVars xs b')
      return .step e' (mkApp4 (mkConst ``forall_congr [u]) α p q h) (contextDependent := cd)

@[sym_simproc Lean.Parser.Sym.Simp.forallOne]
public meta def elabSimprocForallOne : SymSimprocElab := fun _ => return simpForallOne

/-- The simproc behind `control_branches`. -/
public meta def simpControlBranches : Simproc := fun e => do
  match (← simpControl e) with
  | .rfl _ cd => return mkRflResultCD cd
  | .step e' h _ cd => return .step e' h (contextDependent := cd)

@[sym_simproc Lean.Parser.Sym.Simp.controlBranches]
public meta def elabSimprocControlBranches : SymSimprocElab := fun _ => return simpControlBranches

end Veir.Meta
