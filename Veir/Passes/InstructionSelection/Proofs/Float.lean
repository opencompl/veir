module

public import Veir.Data.RISCV.Reg.Float
public import Veir.Data.LLVM.Float.Basic
public import Veir.Data.Casting

import all Veir.Data.RISCV.Reg.Basic
import all Veir.Data.RISCV.Reg.Float
import all Veir.Data.LLVM.Float.Basic
import all Veir.Data.LLVM.FloatPred
import all Veir.Data.Casting
meta import Std.Tactic.BVDecide

public section

/-!
  The correctness of the lowering patterns of the floating-point instruction selection.
-/

namespace Veir.Data.RISCV

open Veir.Data.Float

/-- Prove the correctness of the `gmirFconstant` lowering pattern. -/
theorem fconstant_refinement {v : FloatValue .f64} :
    LLVM.Float.val v ⊒ RISCV.Reg.toFloat (fmvdx (li (v.toBits.signExtend 64))) := by
  have h : v.toBits.signExtend 64 = v.toBits := BitVec.signExtend_eq _
  rw [h]
  exact LLVM.Float.isRefinedBy_refl _

/-- Prove the correctness of the `gmirFconstant` lowering pattern for `f32`. -/
theorem fconstant_refinement_single {v : FloatValue .f32} :
    LLVM.Float.val v ⊒ RISCV.Reg.toFloatSingle (fmvwx (li (v.toBits.signExtend 64))) := by
  have h (b : BitVec 32) : (b.signExtend 64).setWidth 32 = b := by bv_decide
  have hv : fmvwx (li (v.toBits.signExtend 64)) = boxSingle v :=
    congrArg (fun b : BitVec 32 => boxSingle (.ofBits b)) (h v.toBits)
  rw [hv, toFloatSingle_boxSingle]
  exact LLVM.Float.isRefinedBy_refl _

/-- Prove the correctness of the `gmirSitofp` lowering pattern. -/
theorem sitofp_refinement {x : LLVM.Int 64} :
    LLVM.Float.sitofp FloatFormat.isIEEE_f64 x ⊒ RISCV.Reg.toFloat (fcvtdl (LLVM.Int.toReg x)) := by
  cases x with
  | poison => exact LLVM.Float.poison_isRefinedBy _
  | val x => simp [LLVM.Float.sitofp, Id.run, RISCV.Reg.toFloat, fcvtdl, LLVM.Int.toReg]

/-- Prove the correctness of the `gmirSitofp` lowering pattern for `f32`. -/
theorem sitofp_refinement_single {x : LLVM.Int 64} :
    LLVM.Float.sitofp FloatFormat.isIEEE_f32 x ⊒
      RISCV.Reg.toFloatSingle (fcvtsl (LLVM.Int.toReg x)) := by
  cases x with
  | poison => exact LLVM.Float.poison_isRefinedBy _
  | val x => simp [LLVM.Float.sitofp, Id.run, fcvtsl, LLVM.Int.toReg]

/--
  `fcmp p x y` is refined by a register holding `p` on the comparison of `x` and `y`, whatever
  its flags, since the flags only add poison.
-/
theorem fcmp_isRefinedBy {format : FloatFormat} {h : format.IsIEEE} {p : LLVM.FloatPred}
    {x y : LLVM.Float format} {nnan ninf : Bool} {r : Reg}
    (hr : ∀ a b, x = .val a → y = .val b →
      r = ⟨(BitVec.ofBool (p.eval (a.compare h b))).setWidth 64⟩) :
    LLVM.Float.fcmp h p x y nnan ninf ⊒ RISCV.Reg.toInt r 1 := by
  cases x with
  | poison => exact LLVM.Int.poison_isRefinedBy _
  | val a =>
    cases y with
    | poison => exact LLVM.Int.poison_isRefinedBy _
    | val b =>
      rw [hr a b rfl rfl]
      dsimp only [LLVM.Float.fcmp, Id.run]
      split
      · exact LLVM.Int.poison_isRefinedBy _
      · simp [RISCV.Reg.toInt]

/-- Prove the correctness of the `gmirFcmp` lowering pattern with `olt`. -/
theorem fcmp_refinement_olt {x y : LLVM.Float .f64} {nnan ninf : Bool} :
    LLVM.Float.fcmp FloatFormat.isIEEE_f64 .olt x y nnan ninf ⊒
      RISCV.Reg.toInt (fltd (LLVM.Float.toReg y) (LLVM.Float.toReg x)) 1 :=
  fcmp_isRefinedBy fun _ _ hx hy => by
    simp [hx, hy, fltd, toDouble, LLVM.Float.toReg, LLVM.FloatPred.eval]

/-- Prove the correctness of the `gmirFcmp` lowering pattern with `ogt`: `flt.d` with the operands
swapped. -/
theorem fcmp_refinement_ogt {x y : LLVM.Float .f64} {nnan ninf : Bool} :
    LLVM.Float.fcmp FloatFormat.isIEEE_f64 .ogt x y nnan ninf ⊒
      RISCV.Reg.toInt (fltd (LLVM.Float.toReg x) (LLVM.Float.toReg y)) 1 :=
  fcmp_isRefinedBy fun a b hx hy => by
    rcases h : a.compare FloatFormat.isIEEE_f64 b with _ | (_ | _ | _) <;>
      simp [hx, hy, h, fltd, toDouble, LLVM.Float.toReg, LLVM.FloatPred.eval,
        FloatValue.compare_swap _ a b]

/-- Prove the correctness of the `gmirFcmp` lowering pattern with `oge`: `fle.d` with the operands
swapped. -/
theorem fcmp_refinement_oge {x y : LLVM.Float .f64} {nnan ninf : Bool} :
    LLVM.Float.fcmp FloatFormat.isIEEE_f64 .oge x y nnan ninf ⊒
      RISCV.Reg.toInt (fled (LLVM.Float.toReg x) (LLVM.Float.toReg y)) 1 :=
  fcmp_isRefinedBy fun a b hx hy => by
    rcases h : a.compare FloatFormat.isIEEE_f64 b with _ | (_ | _ | _) <;>
      simp [hx, hy, h, fled, toDouble, LLVM.Float.toReg, LLVM.FloatPred.eval,
        FloatValue.compare_swap _ a b]

/-- Prove the correctness of the `gmirFcmp` lowering pattern with `olt` for `f32`. -/
theorem fcmp_refinement_olt_single {x y : LLVM.Float .f32} {nnan ninf : Bool} :
    LLVM.Float.fcmp FloatFormat.isIEEE_f32 .olt x y nnan ninf ⊒
      RISCV.Reg.toInt (flts (LLVM.Float.toRegSingle y) (LLVM.Float.toRegSingle x)) 1 :=
  fcmp_isRefinedBy fun _ _ hx hy => by
    simp [hx, hy, flts, LLVM.Float.toRegSingle, LLVM.FloatPred.eval]

/-- Prove the correctness of the `gmirFcmp` lowering pattern with `ogt` for `f32`. -/
theorem fcmp_refinement_ogt_single {x y : LLVM.Float .f32} {nnan ninf : Bool} :
    LLVM.Float.fcmp FloatFormat.isIEEE_f32 .ogt x y nnan ninf ⊒
      RISCV.Reg.toInt (flts (LLVM.Float.toRegSingle x) (LLVM.Float.toRegSingle y)) 1 :=
  fcmp_isRefinedBy fun a b hx hy => by
    rcases h : a.compare FloatFormat.isIEEE_f32 b with _ | (_ | _ | _) <;>
      simp [hx, hy, h, flts, LLVM.Float.toRegSingle, LLVM.FloatPred.eval,
        FloatValue.compare_swap _ a b]

/-- Prove the correctness of the `gmirFcmp` lowering pattern with `oge` for `f32`. -/
theorem fcmp_refinement_oge_single {x y : LLVM.Float .f32} {nnan ninf : Bool} :
    LLVM.Float.fcmp FloatFormat.isIEEE_f32 .oge x y nnan ninf ⊒
      RISCV.Reg.toInt (fles (LLVM.Float.toRegSingle x) (LLVM.Float.toRegSingle y)) 1 :=
  fcmp_isRefinedBy fun a b hx hy => by
    rcases h : a.compare FloatFormat.isIEEE_f32 b with _ | (_ | _ | _) <;>
      simp [hx, hy, h, fles, LLVM.Float.toRegSingle, LLVM.FloatPred.eval,
        FloatValue.compare_swap _ a b]

end Veir.Data.RISCV
