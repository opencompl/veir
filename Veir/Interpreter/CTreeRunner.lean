module

public import CTree.Defs
public import Veir.Interpreter.CTree
public import CTree.Code

public section

open CTree

namespace Veir

/-- What a run gives when the tree raises an event: an error, or undefined behavior. -/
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
Run a program with the `UBE` and `ErrorE` effects and the `FreezeC` choice, on the `Code` machine.
This is what `veir-interpret --ctree` executes.
-/
@[expose]
def Tree.runCode {R : Type} (c : Code FreezeC (ErrorE ⊕ₑ UBE) R)
    (freezeHandler : ∀ c, FreezeC c := fun _ => 0) : Interp R :=
  c.run freezeHandler .ok Tree.onVis

/-- Running a program is running the tree it denotes. -/
theorem Tree.runCode_eq {R : Type} (c : Code FreezeC (ErrorE ⊕ₑ UBE) R)
    (freezeHandler : ∀ c, FreezeC c) :
    Tree.runCode c freezeHandler = Tree.run c.den freezeHandler :=
  Code.run_den freezeHandler (.ok : R → Interp R) Tree.onVis c

/-- A program whose run returns a value denotes a tree that `MayReturn`s it. -/
theorem Tree.runCode_mayReturn {R : Type} (c : Code FreezeC (ErrorE ⊕ₑ UBE) R)
    (freezeHandler : ∀ c, FreezeC c) (v : R) :
    Tree.runCode c freezeHandler = .ok v → CTree.MayReturn c.den v := by
  rw [Tree.runCode_eq]
  exact Tree.run_mayReturn c.den freezeHandler v

end Veir
