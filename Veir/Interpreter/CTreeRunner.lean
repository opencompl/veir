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
def defaultChoice : ∀ c, FreezeC c
  | .mk _ => 0
  | .alloc mem size => ⟨mem.bumpBase? size, MemoryState.bumpBase?_eq_none⟩

/--
Run a tree with the `UBE`, `ErrorE`, and `FreezeC` effects. The handling for
`FreezeC` is provided by the `freezeHandler` argument.

TODO: Support LLUBI's '-undef-behavior=mode'. We currently choose 'zero' as the default instead of
'undef'.
-/
partial def Tree.run {R : Type} (t : Tree R)
    (freezeHandler : ∀ c, FreezeC c := defaultChoice) : Interp R :=
  match t.unfold with
  | .ret r => .ok r
  | .tau (.inl .c1) k => run (k PUnit.unit) freezeHandler
  | .tau (.inr c) k => run (k (freezeHandler c)) freezeHandler
  | .vis (.inl _) _ => .fail none
  | .vis (.inr _) _ => .ub none

end Veir
