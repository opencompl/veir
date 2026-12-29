module
/-! # `Nat` and `BitVec` lemmas used by the parametric-bitvector translation.

These mention nothing specific to `PBV`.
-/

public section

namespace Nat

/-- Reduction mod `x^o` is absorbed by the later reduction mod the smaller `x^w`. -/
theorem mod_mod_pow_of_le {x w o : Nat} (h : w ≤ o) (n : Nat) :
    n % x ^ o % x ^ w = n % x ^ w :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow x h)

/-- A power of `x` modulo a smaller power of `x` is zero. -/
theorem pow_mod_pow_of_le {x w o : Nat} (h : w ≤ o) :
    x ^ o % x ^ w = 0 := by
  cases h
  · rw [mod_self]
  · grind [Nat.mod_eq_zero_of_dvd, Nat.pow_dvd_pow]

/-- Modulo `2 ^ w`, subtracting `n` from a larger power of two `2 ^ o` is the
same as subtracting it from `2 ^ w`. -/
theorem two_pow_sub_mod_of_le {w o n : Nat} (h : w ≤ o) (hn : n ≤ 2 ^ w) :
    (2 ^ o - n) % 2 ^ w = (2 ^ w - n) % 2 ^ w := by
  have h0 : (2 ^ o - 2 ^ w) % 2 ^ w = 0 :=
    Nat.sub_mod_eq_zero_of_mod_eq (by rw [pow_mod_pow_of_le h, Nat.mod_self])
  have : (2 ^ o - n) = (2 ^ w - n + 2 ^ o - 2^w) := by grind[Nat.mul_sub_one]
  simp only [this, Nat.add_sub_assoc (by apply Nat.pow_le_pow_right (n := 2) (by grind) h),
    add_mod, h0, Nat.add_zero, Nat.dvd_refl, mod_mod_of_dvd]

end Nat

namespace BitVec

/-- Widening is injective --/
theorem setWidth_inj {w o : Nat} (h : w ≤ o) {a b : BitVec w}
    (hab : a.setWidth o = b.setWidth o) : a = b := by
  simpa [h] using congrArg (BitVec.setWidth w) hab

/-- Shifting right by one can only decrease a bitvector. -/
theorem ushiftRight_one_le {o : Nat} (m : BitVec o) : m >>> 1 ≤ m := by
  rw [le_def, toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_self _ _

/-- A power of two that is in bounds of the width is a non-zero bitvector. -/
theorem twoPow_ne_zero {o k : Nat} (h : k < o) : twoPow o k ≠ 0#o := by
  intro hcontra
  have hn := congrArg BitVec.toNat hcontra
  rw [toNat_twoPow, toNat_zero,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by lia) h)] at hn
  exact absurd hn (Nat.ne_of_gt (Nat.two_pow_pos k))

theorem setWidth_allOnes_of_lt {w v : Nat} (h : v < w) :
  (BitVec.allOnes w).setWidth v = BitVec.allOnes v := by grind

/-! ### Leading and trailing zeros -/

/-- Zero-extending a nonzero bitvector keeps it nonzero. -/
theorem setWidth_ne_zero_of_le {a : BitVec w} (h : w ≤ o) (ha : a ≠ 0#w) :
    a.setWidth o ≠ 0#o :=
  fun hz => ha (setWidth_inj h (by rw [hz, setWidth_zero]))

/-- Zero-extending by `o - w` bits adds `o - w` leading zeros. -/
theorem toNat_clz_setWidth {o w : Nat} (a : BitVec w) (h : w ≤ o) :
    (a.setWidth o).clz.toNat = a.clz.toNat + (o - w) := by
  by_cases ha : a = 0#w
  · subst ha
    simp [toNat_clz]
    omega
  · have := (Nat.log2_lt (by simpa [toNat_eq] using ha)).2 a.isLt
    simp [toNat_clz, ha, setWidth_ne_zero_of_le h ha, toNat_setWidth_of_le h]
    omega

/-- `ofInt` of a difference, as `BitVec.ofInt_add` for a sum. -/
theorem ofInt_sub' {n : Nat} (x y : _root_.Int) :
    BitVec.ofInt n (x - y) = BitVec.ofInt n x - BitVec.ofInt n y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

/-- The signed minimum of two bit-vectors, folded through their integer values. -/
theorem ofInt_min_toInt {w : Nat} (x y : BitVec w) :
    BitVec.ofInt w (min x.toInt y.toInt) = if x.sle y then x else y := by
  by_cases h : x.sle y
  · rw [ite_eq_left h, Int.min_eq_left (BitVec.sle_iff_toInt_le.1 h), BitVec.ofInt_toInt]
  · have h' : ¬x.toInt ≤ y.toInt := fun hh => h (BitVec.sle_iff_toInt_le.2 hh)
    rw [ite_eq_right h, Int.min_eq_right (by omega), BitVec.ofInt_toInt]

/-- The signed maximum of two bit-vectors, folded through their integer values. -/
theorem ofInt_max_toInt {w : Nat} (x y : BitVec w) :
    BitVec.ofInt w (max x.toInt y.toInt) = if x.sle y then y else x := by
  by_cases h : x.sle y
  · rw [ite_eq_left h, Int.max_eq_right (BitVec.sle_iff_toInt_le.1 h), BitVec.ofInt_toInt]
  · have h' : ¬x.toInt ≤ y.toInt := fun hh => h (BitVec.sle_iff_toInt_le.2 hh)
    rw [ite_eq_right h, Int.max_eq_left (by omega), BitVec.ofInt_toInt]

end BitVec
