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

/-- The register computed by the instructions of `fcmpEmit` for `p` on the registers `a` and `b`. -/
def fcmpReg (feq flt fle : Reg → Reg → Reg) (p : LLVM.FloatPred) (a b : Reg) : Reg :=
  let not := xori 1#12
  let one := or (flt a b) (flt b a)
  let ord := and (feq b b) (feq a a)
  match p with
  | ._false => li 0
  | .oeq => feq b a
  | .ogt => flt a b
  | .oge => fle a b
  | .olt => flt b a
  | .ole => fle b a
  | .one => one
  | .ord => ord
  | .ueq => not one
  | .ugt => not (fle b a)
  | .uge => not (flt b a)
  | .ult => not (fle a b)
  | .ule => not (flt a b)
  | .une => not (feq b a)
  | .uno => not ord
  | ._true => li 1

/-- `fcmpReg` computes `p` on the values that the instructions `feq`, `flt` and `fle` compare. -/
theorem fcmpReg_eq {format : FloatFormat} (h : format.IsIEEE) {feq flt fle : Reg → Reg → Reg}
    {value : Reg → FloatValue format} {p : LLVM.FloatPred} {a b : Reg}
    (hfeq : ∀ a b, feq b a =
      ⟨(BitVec.ofBool (LLVM.FloatPred.oeq.eval ((value a).compare h (value b)))).setWidth 64⟩)
    (hflt : ∀ a b, flt b a =
      ⟨(BitVec.ofBool (LLVM.FloatPred.olt.eval ((value a).compare h (value b)))).setWidth 64⟩)
    (hfle : ∀ a b, fle b a =
      ⟨(BitVec.ofBool (LLVM.FloatPred.ole.eval ((value a).compare h (value b)))).setWidth 64⟩) :
    fcmpReg feq flt fle p a b =
      ⟨(BitVec.ofBool (p.eval ((value a).compare h (value b)))).setWidth 64⟩ := by
  have hswap := FloatValue.compare_swap h (value a) (value b)
  have hord := FloatValue.isSome_compare h (value a) (value b)
  simp only [fcmpReg, hfeq, hflt, hfle, hswap, LLVM.FloatPred.eval]
  generalize (value a).compare h (value b) = ord at *
  generalize ((value a).compare h (value a) == some .eq) = aa at *
  generalize ((value b).compare h (value b) == some .eq) = bb at *
  rcases ord with _ | (_ | _ | _) <;> cases aa <;> cases bb <;> cases p <;>
    first | rfl | exact absurd hord (by decide)

/-- Prove the correctness of the `gmirFcmp` lowering pattern. -/
theorem fcmp_refinement {p : LLVM.FloatPred} {x y : LLVM.Float .f64} {nnan ninf : Bool} :
    LLVM.Float.fcmp FloatFormat.isIEEE_f64 p x y nnan ninf ⊒
      RISCV.Reg.toInt (fcmpReg feqd fltd fled p (LLVM.Float.toReg x) (LLVM.Float.toReg y)) 1 :=
  fcmp_isRefinedBy fun a b hx hy => by
    rw [hx, hy, fcmpReg_eq (feq := feqd) (flt := fltd) (fle := fled) FloatFormat.isIEEE_f64
      (value := toDouble) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]
    rfl

/-- Prove the correctness of the `gmirFcmp` lowering pattern for `f32`. -/
theorem fcmp_refinement_single {p : LLVM.FloatPred} {x y : LLVM.Float .f32} {nnan ninf : Bool} :
    LLVM.Float.fcmp FloatFormat.isIEEE_f32 p x y nnan ninf ⊒
      RISCV.Reg.toInt
        (fcmpReg feqs flts fles p (LLVM.Float.toRegSingle x) (LLVM.Float.toRegSingle y)) 1 :=
  fcmp_isRefinedBy fun a b hx hy => by
    rw [hx, hy, fcmpReg_eq (feq := feqs) (flt := flts) (fle := fles) FloatFormat.isIEEE_f32
      (value := toSingle) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [LLVM.Float.toRegSingle]

end Veir.Data.RISCV
