module

public import CTree.Defs
public import Veir.Interpreter.CTree
public import CTree.Code

public section

open CTree

namespace Veir

/-- What running a tree gives for its first effect: an error, or undefined behavior. -/
@[expose]
def Tree.onVis {R : Type} : (ErrorEIn ⊕ UBEIn) → Interp R
  | .inl _ => .fail none
  | .inr _ => .ub none

/--
Run a tree with the `UBE`, `ErrorE`, and `FreezeC` effects. The handling for
`FreezeC` is provided by the `freezeHandler` argument.

TODO: Support LLUBI's '-undef-behavior=mode'. We currently choose 'zero' as the default instead of
'undef'.
-/
@[expose]
def Tree.run {R : Type} (t : Tree R)
    (freezeHandler : ∀ c, FreezeC c := fun _ => 0) : Interp R :=
  CTree.run freezeHandler .ok Tree.onVis t

/-- `Tree.run` takes one step at a time. -/
theorem Tree.run_unfold {R : Type} (t : Tree R) (freezeHandler : ∀ c, FreezeC c) :
    Tree.run t freezeHandler =
      match t.unfold with
      | .ret r => .ok r
      | .tau (.inl .c1) k => run (k PUnit.unit) freezeHandler
      | .tau (.inr c) k => run (k (freezeHandler c)) freezeHandler
      | .vis (.inl _) _ => .fail none
      | .vis (.inr _) _ => .ub none := by
  rw [Tree.run, CTree.run]
  rcases t.unfold with r | ⟨⟨⟨⟩⟩ | c, k⟩ | ⟨i | i, k⟩ <;> rfl

/--
A run that returns a value takes one path through the tree, so that value is one the tree
`MayReturn`s: the choices the handler `freezeHandler` makes, and the step the run takes at each
node, are among those `CTree.MayReturn` quantifies over.

The induction is over the `partial_fixpoint` that defines `CTree.run`. A run that never terminates
takes the least element of `Interp`'s flat order, `ub none`, which is not `ok v`, so
`Interp.admissible_of_ub` discharges admissibility.
-/
theorem Tree.run_mayReturn {R : Type} (t : Tree R) (freezeHandler : ∀ c, FreezeC c) (v : R) :
    Tree.run t freezeHandler = .ok v → CTree.MayReturn t v := by
  rw [Tree.run]
  refine (CTree.run.fixpoint_induct freezeHandler .ok Tree.onVis)
    (fun f => ∀ (t : Tree R) (v : R), f t = .ok v → CTree.MayReturn t v) ?adm ?step t v
  case adm =>
    exact Lean.Order.admissible_pi_apply
      (fun (t : Tree R) (y : Interp R) => ∀ v, y = .ok v → CTree.MayReturn t v)
      (fun _ => Interp.admissible_of_ub _ (by intro v h; simp at h))
  case step =>
    intro f ih t v h
    dsimp only at h
    cases t using CTree.cases with
    | ret r => simp only [unfold_pure] at h; simp_all
    | tau c k =>
      rcases c with ⟨⟨⟩⟩ | c
      · simp only [unfold_tauG] at h
        exact .tau _ k PUnit.unit (ih _ _ h)
      · simp only [unfold_tauG] at h
        exact .tau _ k (freezeHandler c) (ih _ _ h)
    | vis e k => rcases e with e | e <;> simp [unfold_vis, Tree.onVis] at h

/--
Run a program with the `UBE` and `ErrorE` effects and the `FreezeC` choice: `Tree.run` of what it
denotes (`Tree.runCode_eq`), computed by the machine that `Code.run` compiles to.
-/
@[expose]
def Tree.runCode {R : Type} (c : Code FreezeC (ErrorE ⊕ₑ UBE) R)
    (freezeHandler : ∀ c, FreezeC c := fun _ => 0) : Interp R :=
  c.run freezeHandler .ok Tree.onVis

theorem Tree.runCode_eq {R : Type} (c : Code FreezeC (ErrorE ⊕ₑ UBE) R)
    (freezeHandler : ∀ c, FreezeC c) :
    Tree.runCode c freezeHandler = Tree.run c.den freezeHandler :=
  rfl

end Veir
