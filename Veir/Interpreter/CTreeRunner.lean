module

public import CTree.Defs
public import Veir.Interpreter.CTree

public section

open CTree

namespace Veir

/--
The default resolution of every choice: `freeze` yields zero, and an allocation uses the
bump allocator (`MemoryState.bumpBase?`), as in the `Interp` interpreter.
-/
def defaultChoice : ∀ c, ChoiceC c
  | .inl _ => (0 : BitVec _)
  | .inr ⟨mem, size⟩ => ⟨mem.bumpBase? size, MemoryState.bumpBase?_eq_none⟩

/--
Run a tree with the `UBE` and `ErrorE` effects and the `ChoiceC` choices. The choices are
resolved by the `choiceHandler` argument.

TODO: Support LLUBI's '-undef-behavior=mode'. We currently choose 'zero' as the default instead of
'undef'.
-/
partial def Tree.run {R : Type} (t : Tree R)
    (choiceHandler : ∀ c, ChoiceC c := defaultChoice) : Interp R :=
  match t.unfold with
  | .ret r => .ok r
  | .tau (.inl .c1) k => run (k PUnit.unit) choiceHandler
  | .tau (.inr c) k => run (k (choiceHandler c)) choiceHandler
  | .vis (.inl _) _ => .fail none
  | .vis (.inr _) _ => .ub none

end Veir
