module

public import CTree.Defs
public import Veir.Interpreter.CTree

public section

open CTree

namespace Veir

/--
Run a tree with the `VolatileE`, `UBE`, and `ErrorE` effects and the `FreezeC` choice. The handling
for `FreezeC` is provided by `freezeHandler`. The volatile handlers answer loads and may update
the addressed memory. By default, loads answer zero and neither handler adds a memory update;
the interpreter still performs ordinary stores to allocated memory.

TODO: Support LLUBI's '-undef-behavior=mode'. We currently choose 'zero' as the default instead of
'undef'.
-/
partial def Tree.run {R : Type} (t : Tree R)
    (freezeHandler : ∀ c, FreezeC c := fun _ => 0)
    (volatileLoadHandler : ∀ e, VolatileLoadE e := fun _ => (0, none))
    (volatileStoreHandler : ∀ e, VolatileStoreE e := fun _ => none) : Interp R :=
  match t.unfold with
  | .ret r => .ok r
  | .tau (.inl .c1) k => run (k PUnit.unit) freezeHandler volatileLoadHandler volatileStoreHandler
  | .tau (.inr c) k => run (k (freezeHandler c)) freezeHandler volatileLoadHandler volatileStoreHandler
  | .vis (.inl (.inl e)) k =>
      run (k (volatileLoadHandler e)) freezeHandler volatileLoadHandler volatileStoreHandler
  | .vis (.inl (.inr e)) k =>
      run (k (volatileStoreHandler e)) freezeHandler volatileLoadHandler volatileStoreHandler
  | .vis (.inr (.inl _)) _ => .fail none
  | .vis (.inr (.inr _)) _ => .ub none

end Veir
