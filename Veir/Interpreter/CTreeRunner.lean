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
