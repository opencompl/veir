module

public import Veir.Data.RISCV.Reg.Basic
public import Veir.Data.LLVM.Int.Basic
public import Veir.Data.LLVM.Ptr.Basic
public import Veir.Data.Casting
public import Veir.Data.GMIR.Basic

meta import Std.Tactic.BVDecide
meta import Std.Tactic.BVDecide.Reflect
meta import Veir.Meta.Tactic.PBVDecide

import Veir.ForLean
import all Veir.Data.RISCV.Reg.Basic
import all Veir.Data.RISCV.Reg.Lemmas
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Int.Lemmas
import all Veir.Data.LLVM.Int.Bitblast
import all Veir.Data.GMIR.Basic
import all Veir.Data.Casting

public section

/-!
  Register-level refinements of the cast lowerings, used by the validity proofs of the cast
  patterns in `Veir.Passes.InstructionSelection.Proofs.RISCV64.Casts`. Every other pattern is
  proven directly against the interpreter in `Veir.Passes.InstructionSelection.Proofs.RISCV64`.
-/

namespace Veir.Data.RISCV

/--
  Prove the correctness of the `trunc` lowering pattern at every pair of widths `w₂ < w₁ ≤ 64`:
  the operand is zero-extended into a register and the low `w₂` bits are read back. The
  `nsw`/`nuw` flags only add poison cases, which any register value refines.
-/
theorem trunc_refinement_le64 {w₁ w₂ : Nat} (hw : w₁ ≤ 64) {x : LLVM.Int w₁} {nsw nuw : Bool}
    {h : w₁ > w₂} :
    (Data.LLVM.Int.trunc x w₂ nsw nuw h) ⊒ (RISCV.Reg.toInt (LLVM.Int.toReg x) w₂) := by
  veir_bv_normalize
  pbv_decide 64

/--
  Prove the correctness of the `gmirAnyextOfReg` lowering pattern, at every width: the high bits of
  `g_anyext` may be chosen as those of the register, so it is refined by a single cast from it.
-/
theorem anyext_of_reg_refinement (n m : Nat) (h : n < m) (r : Reg) :
    ∃ ext : BitVec (m - n),
      LLVM.Int.ext (RISCV.Reg.toInt r n) m ext h ⊒ RISCV.Reg.toInt r m :=
  ⟨(r.val.zeroExtend m).extractLsb' n (m - n), by
    veir_bv_normalize
    simp [BitVec.eq_of_getElem_eq_iff, BitVec.getElem_append]
    grind⟩

end Veir.Data.RISCV
