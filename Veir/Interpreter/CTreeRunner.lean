module

public import CTree.Defs
public import Veir.Interpreter.CTree

public section

open CTree

namespace Veir

/--
Run a tree with the `VolatileE`, `UBE`, and `ErrorE` effects and the `FreezeC` choice. The handling
for `FreezeC` is provided by the `freezeHandler` argument, and the answer to each volatile load by
the `volatileLoadHandler` argument. Volatile stores are dropped.

TODO: Support LLUBI's '-undef-behavior=mode'. We currently choose 'zero' as the default instead of
'undef'.
-/
partial def Tree.run {R : Type} (t : Tree R)
    (freezeHandler : ∀ c, FreezeC c := fun _ => 0)
    (volatileLoadHandler : ∀ e, VolatileLoadE e := fun _ => 0) : Interp R :=
  match t.unfold with
  | .ret r => .ok r
  | .tau (.inl .c1) k => run (k PUnit.unit) freezeHandler volatileLoadHandler
  | .tau (.inr c) k => run (k (freezeHandler c)) freezeHandler volatileLoadHandler
  | .vis (.inl (.inl e)) k => run (k (volatileLoadHandler e)) freezeHandler volatileLoadHandler
  | .vis (.inl (.inr _)) k => run (k ()) freezeHandler volatileLoadHandler
  | .vis (.inr (.inl _)) _ => .fail none
  | .vis (.inr (.inr _)) _ => .ub none

end Veir
