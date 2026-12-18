module

public import Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Int.Basic
public import Veir.Data.GMIR.Basic
import all Veir.Data.GMIR.Basic
import Veir.ForLean

open Veir.Data.LLVM
open Veir.Data.GMIR (shiftAmount funnelShiftAmount resizeCount)

public section

namespace Veir.Data.LLVM.Int

/- # add -/

@[simp, grind =]
theorem poison_add {w : Nat} (x : Int w) : add poison x = poison := by
  simp only [add, Id.run]

@[simp, grind =]
theorem add_poison {w : Nat} (x : Int w) : add x poison = poison := by
  simp only [add, Id.run]
  grind

@[grind =]
theorem add_assoc {w : Nat} (x y z : Int w) :
    add (add x y) z = add x (add y z) := by
  simp only [add, Id.run]
  cases x <;> cases y <;> cases z <;> simp [BitVec.add_assoc]

@[grind =]
theorem add_comm {w : Nat} (x y : Int w) : add x y = add y x := by
  simp only [add]
  cases x <;> cases y <;> simp [BitVec.add_comm]

/- # mul -/

@[simp, grind =]
theorem poison_mul {w : Nat} (x : Int w) : mul poison x = poison := by
  simp only [mul, Id.run]

@[simp, grind =]
theorem mul_poison {w : Nat} (x : Int w) : mul x poison = poison := by
  simp only [mul, Id.run]
  grind

@[grind =]
theorem mul_assoc {w : Nat} (x y z : Int w) :
    mul x (mul y z) = mul (mul x y) z := by
  simp only [HMul.hMul, Mul.mul, mul, Id.run]
  cases x <;> cases y <;> cases z <;> simp [BitVec.mul_assoc]

@[grind =]
theorem mul_comm {w : Nat} {nsw nuw : Bool} (x y : Int w) :
    mul x y nsw nuw = mul y x nsw nuw := by
  simp only [Id.run, Veir.Data.LLVM.Int.mul]
  cases x <;> cases y <;>
  simp [BitVec.mul_comm, BitVec.smulOverflow_comm, BitVec.umulOverflow_comm]

/- # fold-table lemmas -/

@[simp, grind =]
theorem add_zero {w : Nat} (x : Int w) (nsw nuw : Bool) :
    add x (.val (0#w)) nsw nuw = x := by
  cases x <;> simp [add, Id.run, BitVec.saddOverflow_eq, BitVec.uaddOverflow, BitVec.isLt]

/-- Adding zero never overflows, so the carry may be refined to concrete false. -/
@[simp, grind .]
theorem uaddOverflowFlag_zero {w : Nat} (x : Int w) :
    uaddOverflowFlag x (.val (0#w)) ⊒ .val (0#1) := by
  cases x <;> simp [uaddOverflowFlag, Id.run, BitVec.uaddOverflow_eq, isRefinedBy_eq,
    BitVec.msb_eq_getLsbD_last]

theorem IntPred.eq_cases (p : IntPred) :
    p = .eq ∨ p = .ne ∨ p = .ugt ∨ p = .uge ∨ p = .ult ∨ p = .ule ∨
      p = .sgt ∨ p = .sge ∨ p = .slt ∨ p = .sle := by
  cases p <;> simp

@[simp]
theorem poison_ext {w₁ w₂ : Nat} {msb : BitVec (w₂-w₁)} {h : w₁ < w₂} :
    (poison : Int w₁).ext w₂ msb h = poison := by
  rfl

@[simp, grind =]
theorem IntPred.eval_eq {w : Nat} (x y : BitVec w) :
    IntPred.eq.eval x y = (x == y) := by
  simp only [IntPred.eval]

@[simp, grind =]
theorem IntPred.eval_ne {w : Nat} (x y : BitVec w) :
    IntPred.ne.eval x y = (x != y) := by
  simp only [IntPred.eval]

@[simp, grind =]
theorem IntPred.eval_ugt {w : Nat} (x y : BitVec w) :
    IntPred.ugt.eval x y = (y.ult x) := by
  simp only [IntPred.eval]

@[simp, grind =]
theorem IntPred.eval_uge {w : Nat} (x y : BitVec w) :
    IntPred.uge.eval x y = (y.ule x) := by
  simp only [IntPred.eval]

@[simp, grind =]
theorem IntPred.eval_ult {w : Nat} (x y : BitVec w) :
    IntPred.ult.eval x y = (x.ult y) := by
  simp only [IntPred.eval]

@[simp, grind =]
theorem IntPred.eval_ule {w : Nat} (x y : BitVec w) :
    IntPred.ule.eval x y = (x.ule y) := by
  simp only [IntPred.eval]

@[simp, grind =]
theorem IntPred.eval_sgt {w : Nat} (x y : BitVec w) :
    IntPred.sgt.eval x y = (y.slt x) := by
  simp only [IntPred.eval]

@[simp, grind =]
theorem IntPred.eval_sge {w : Nat} (x y : BitVec w) :
    IntPred.sge.eval x y = (y.sle x) := by
  simp only [IntPred.eval]

@[simp, grind =]
theorem IntPred.eval_slt {w : Nat} (x y : BitVec w) :
    IntPred.slt.eval x y = (x.slt y) := by
  simp only [IntPred.eval]

@[simp, grind =]
theorem IntPred.eval_sle {w : Nat} (x y : BitVec w) :
    IntPred.sle.eval x y = (x.sle y) := by
  simp only [IntPred.eval]

/- # icmp -/

@[simp, grind =]
theorem icmp_val {w : Nat} (x y : BitVec w) (p : IntPred) :
    icmp (val x) (val y) p = val (BitVec.ofBool (p.eval x y)) := by
  simp only [icmp, Id.run]

@[simp, grind =]
theorem poison_icmp {w : Nat} (y : Int w) (p : IntPred) : icmp poison y p = poison := by
  simp only [icmp, Id.run]

@[simp, grind =]
theorem icmp_poison {w : Nat} (x : Int w) (p : IntPred) : icmp x poison p = poison := by
  cases x <;> simp only [icmp, Id.run]

/- # zext -/

@[simp, grind =]
theorem zext_val {w₁ w₂ : Nat} (v : BitVec w₁) (h : w₁ < w₂) :
    zext (val v) w₂ false h = val (v.zeroExtend w₂) := by
  simp only [zext, Id.run]
  simp

@[simp, grind =]
theorem poison_zext {w₁ w₂ : Nat} {nneg : Bool} (h : w₁ < w₂) :
    zext (poison : Int w₁) w₂ nneg h = poison := by
  simp only [zext, Id.run]

/- # abs -/

/-- `is_int_min_poison` can only add poison to `abs`, at best refining the operation -/
@[simp, grind .]
theorem abs_isRefinedBy_abs_false {w : Nat} (x : Data.LLVM.Int w) (is_int_min_poison : Bool) :
    x.abs is_int_min_poison ⊒ x.abs false := by
  grind

/-! ## Refinement by the gMIR operations

Cases where, after the lowering from LLVM to gMIR, gMIR does not run the same `Data.LLVM.Int` operation
as LLVM. In particular, for shift operations, we need to convert the shifting value to a suitably-wide
integer, if possible, or create a poison value, which anyways maintains the refinement. -/

@[simp, grind .]
theorem shl_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w)
    (n u : Bool) : x.shl (y.cast h) n u ⊒ x.shl (shiftAmount w y) n u := by
  subst h
  simp [Data.LLVM.Int.cast_self, Int.shl, shiftAmount]
  cases x <;> cases y <;> grind

@[simp, grind .]
theorem lshr_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w)
    (e : Bool) : x.lshr (y.cast h) e ⊒ x.lshr (shiftAmount w y) e := by
  subst h
  simp [Data.LLVM.Int.cast_self, Int.lshr, shiftAmount]
  cases x <;> cases y <;> grind

@[simp, grind .]
theorem ashr_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w)
    (e : Bool) : x.ashr (y.cast h) e ⊒ x.ashr (shiftAmount w y) e := by
  subst h
  simp [Data.LLVM.Int.cast_self, Int.ashr, shiftAmount]
  cases x <;> cases y <;> grind

@[simp, grind .]
theorem sshlSat_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w) :
    x.sshlSat (y.cast h) ⊒ x.sshlSat (shiftAmount w y) := by
  subst h
  simp [Data.LLVM.Int.cast_self, Int.sshlSat, shiftAmount]
  cases x <;> cases y <;> grind

@[simp, grind .]
theorem ushlSat_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w) :
    x.ushlSat (y.cast h) ⊒ x.ushlSat (shiftAmount w y) := by
  subst h
  simp [Data.LLVM.Int.cast_self, Int.ushlSat, shiftAmount]
  cases x <;> cases y <;> grind

/-- gMIR reduces the funnel shift amount modulo the width, as the funnel shift itself does. -/
@[simp, grind .]
theorem fshl_funnelShiftAmount {w : Nat} (a b c : Data.LLVM.Int w) :
    a.fshl b c ⊒ a.fshl b (Data.GMIR.funnelShiftAmount w c) := by
  simp only [Int.fshl, Id.run, funnelShiftAmount]
  by_cases hw0 : 0 < w
  · rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
    · have : c.toNat % w < w := by exact Nat.mod_lt c.toNat hw0
      have : w < 2 ^ w := by exact Nat.lt_two_pow_self
      have : c.toNat % w < 2 ^ w := by omega
      simp [Nat.mod_eq_of_lt (b := 2 ^ w) (by omega),
        Nat.mod_eq_of_lt (a := c.toNat % w ) (b := w) (by omega)]
    all_goals grind
  · grind [show w = 0 by omega]

@[simp, grind .]
theorem fshr_funnelShiftAmount {w : Nat} (a b c : Data.LLVM.Int w) :
    a.fshr b c ⊒ a.fshr b (Data.GMIR.funnelShiftAmount w c) := by
  simp only [Int.fshr, Id.run, funnelShiftAmount]
  by_cases hw0 : 0 < w
  · rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
    · have : c.toNat % w < w := by exact Nat.mod_lt c.toNat hw0
      have : w < 2 ^ w := by exact Nat.lt_two_pow_self
      have : c.toNat % w < 2 ^ w := by omega
      simp [Nat.mod_eq_of_lt (b := 2 ^ w) (by omega),
        Nat.mod_eq_of_lt (a := c.toNat % w ) (b := w) (by omega)]
    all_goals grind
  · grind [show w = 0 by omega]

@[simp, grind =]
theorem resizeCount_eq {w : Nat} (c : Data.LLVM.Int w) :
    resizeCount w c = c := by
  simp only [resizeCount, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  split <;> rfl

/-- A count is refined by itself, resized to the width it has. -/
@[grind .]
theorem isRefinedBy_resizeCount {w : Nat} (c : Data.LLVM.Int w) :
    c ⊒ resizeCount w c := by
  grind

end Int
