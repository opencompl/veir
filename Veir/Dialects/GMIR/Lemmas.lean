module

public import Veir.Dialects.GMIR.Interpreter
import all Veir.Dialects.GMIR.OpInfo
import all Veir.Dialects.GMIR.Interpreter
import Veir.Interpreter.Memory.Lemmas

/-!
# gMIR interpreter lemmas

The behavior of `g_load`. When the size of its memory operand is the width of the loaded type, a
`g_load` extends nothing: it checks the alignment and reads the memory as `llvm.load` does.
-/

public section

open CTree

namespace Veir

/-- `g_load` from a poison address is undefined behavior. -/
theorem GMIR.interpretOp'_g_load_poison (props : propertiesOf .g_load)
    (type : TypeAttr) (successors : Array BlockPtr) (mem : MemoryState) :
    GMIR.interpretOp' .g_load props #[type] #[.addr .poison] successors mem = .ub none := by
  rfl

/--
  `g_load` from a defined address, of as many bits as the loaded integer type has, checks its
  alignment, then reads the memory as `llvm.load` does.
-/
theorem GMIR.interpretOp'_g_load_val_of_size_eq (props : propertiesOf .g_load)
    (type : TypeAttr) (p : Data.Pointer) (successors : Array BlockPtr) (mem : MemoryState)
    (hsize : ∀ w s, type.val = .integerType ⟨w, s⟩ → props.size.toNat = w) :
    GMIR.interpretOp' .g_load props #[type] #[.addr (.val p)] successors mem = (do
      p.checkAlignment props.alignment.toNat
      let v ← mem.llvmLoad p type
      return (#[v], mem, none)) := by
  simp only [GMIR.interpretOp']
  split
  next w s ht =>
    obtain rfl := hsize w s ht
    rw [mem.llvmLoad_integerType p type _ s ht]
    simp
  next => rfl

/--
  `g_load` of as many bits as the loaded integer type has leaves no bit unspecified: its CTree is
  the lift of `GMIR.interpretOp'`.
-/
theorem GMIR.interpretOpCTree_g_load_of_size_eq (props : propertiesOf .g_load)
    (type : TypeAttr) (a : Data.LLVM.Ptr) (successors : Array BlockPtr) (mem : MemoryState)
    (hsize : ∀ w s, type.val = .integerType ⟨w, s⟩ → props.size.toNat = w) :
    (GMIR.interpretOpCTree .g_load props #[type] #[.addr a] successors mem : FunctionTree _) =
      monadLift (GMIR.interpretOp' .g_load props #[type] #[.addr a] successors mem) := by
  simp only [GMIR.interpretOpCTree]
  cases hr : GMIR.interpretOp' .g_load props #[type] #[.addr a] successors mem
  case ok r =>
    cases a
    case poison => simp [GMIR.interpretOp'_g_load_poison] at hr
    case val p =>
      rw [GMIR.interpretOp'_g_load_val_of_size_eq _ _ _ _ _ hsize] at hr
      simp only [Interp.bind_eq_ok_iff, Interp.pure_eq, Interp.ok.injEq] at hr
      obtain ⟨-, -, v, hl, rfl⟩ := hr
      simp only [Sim.monadLift_ok, pure_bind]
      split
      next w x heq =>
        obtain rfl : v = .int w x := by simpa using heq
        obtain ⟨s, ht⟩ := MemoryState.llvmLoad_eq_ok_int hl
        simp [hsize w s ht]
      next => rfl
  all_goals simp [Bind.bind, bind_ub, bind_fail]

end Veir
