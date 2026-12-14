module

public import Veir.Data.PBV.Lemmas

/-! # Masks as bitvector variables constrained by `m &&& (m + 1) = 0`.

A width `w` is represented by the mask `2^w - 1` of the blast width, and it is
encoded as a bitvector constraint `m &&& (m + 1) = 0` which the bitblaster
can reason about. Relations between bitwidths are encoded as bitvector
inequalities and equalities in `Veir.Data.PBV.Push`.
-/

namespace Veir.Data.PBV

public section

/-- `maskOfWidth o w : BitVec o` has its low `w` bits set. -/
@[expose] def maskOfWidth (o w : Nat) : BitVec o := BitVec.ofNat o (2 ^ w - 1)

theorem toNat_maskOfWidth {o w : Nat} (h : w ≤ o) :
    (maskOfWidth o w).toNat = 2 ^ w - 1 := by
  rw [maskOfWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 : 2 ^ w ≤ 2 ^ o := Nat.pow_le_pow_right (by lia) h
  have h2 : 0 < 2 ^ w := Nat.two_pow_pos w
  lia

/-- A mask is non-zero exactly when its width is. -/
theorem maskOfWidth_ne_zero_iff {o w : Nat} (h : w ≤ o) : maskOfWidth o w ≠ 0#o ↔ 0 < w := by
  rw [ne_eq, ← BitVec.toNat_inj, toNat_maskOfWidth h, BitVec.toNat_ofNat, Nat.zero_mod]
  have := Nat.one_le_two_pow (n := w)
  constructor
  · intro h0; rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp at h0
    · exact hw
  · intro hw; have := Nat.one_lt_two_pow (n := w) (by omega); omega

/-- The mask constraint: the only fact about `m` surviving abstraction. This
encodes `m = 2^k - 1` for some `k : Nat` in terms of bitvector operations
removing the dependency on `k` and allowing it to be bitblasted. -/
theorem and_add_one_eq_zero_of_maskOfWidth {o w : Nat} {m : BitVec o}
    (hm : m = maskOfWidth o w) : m &&& (m + 1#o) = 0#o := by
  subst hm
  simp [maskOfWidth, BitVec.ofNat_add_ofNat, ← BitVec.ofNat_and,
    Nat.sub_add_cancel Nat.one_le_two_pow, Nat.and_comm (2 ^ w - 1),
    Nat.and_two_pow_sub_one_eq_mod]

/--
Lemma 5.1 from Bhat et al. (https://dl.acm.org/doi/10.1145/3839511)
A `BitVec` m equals 2^k - 1 iff m & (m + 1) = 0
-/
theorem twoPow_iff_and_add_one_eq_zero {o : Nat} (m : BitVec o) :
    (∃ w ≤ o, m = maskOfWidth o w) ↔ m &&& (m + 1) = 0 := by
  constructor
  case mp =>
    intro h
    obtain ⟨w, hw⟩ := h
    apply and_add_one_eq_zero_of_maskOfWidth (by apply And.right hw)
  case mpr =>
    intro h
    unfold maskOfWidth
    induction m with
    | nil => exact ⟨0, by simp⟩
    | @cons o' msb lsbs ih =>
      have ih' : lsbs &&& lsbs + 1 = 0 := by
        have h' := by apply congrArg (·.setWidth o') h
        rw [BitVec.setWidth_and, BitVec.setWidth_cons, BitVec.setWidth_add, BitVec.setWidth_cons,
            BitVec.ofNat_eq_ofNat, BitVec.ofNat_eq_ofNat, BitVec.setWidth_ofNat_of_le, BitVec.setWidth_ofNat_of_le] at h'
        exact h'
        all_goals lia
      obtain ⟨w', hwle', hlsb⟩ := ih ih'
      have twopow_w'_le : 2^w' - 1 < 2^o' := by
        apply Nat.lt_of_lt_of_le (by apply Nat.sub_one_lt (by grind)) (by apply Nat.pow_le_pow_right (by decide : 2 > 0) hwle')
      cases msb
      · have : BitVec.cons false lsbs = lsbs.setWidth (o' + 1) := by grind
        refine ⟨w', ?_, ?_⟩
        · apply Nat.le_trans hwle' (by apply Nat.le_add_right)
        rw [this, hlsb, BitVec.setWidth_ofNat_of_le_of_lt (h' := twopow_w'_le)]
        apply Nat.le_add_right
      · refine ⟨w' + 1, ?_, ?_⟩
        · apply Nat.add_le_add_right hwle'
        rw [hlsb]
        apply BitVec.eq_of_toNat_eq
        simp [Nat.shiftLeft_eq]
        -- force w' = o' from h
        have w'_eq_o' : w' = o' := by
          false_or_by_contra
          rename_i not_eq
          have contra : w' < o' := by lia
          have hlsb' := hlsb
          rw [← BitVec.setWidth_ofNat_of_le_of_lt hwle' (by apply Nat.sub_one_lt (by grind)), ← BitVec.toNat_allOnes,
              BitVec.ofNat_toNat, BitVec.setWidth_eq] at hlsb'
          rw [hlsb'] at h
          have := by apply BitVec.carry_of_and_eq_zero h (i := o' + 1)
          simp only [BitVec.carry, BitVec.toNat_cons, BitVec.toNat_setWidth, BitVec.toNat_allOnes, BitVec.toNat_add,
            Nat.or_mod_two_pow, Nat.mod_mod, Bool.toNat_false, Nat.add_zero, Bool.toNat_true, Nat.shiftLeft_eq,
            Nat.one_mul, Nat.mod_eq_of_lt twopow_w'_le, Nat.mod_eq_of_lt (by grind : 2^o' < 2^(o'+1)), BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt, Nat.or_comm, Nat.or_two_pow_eq_add_of_lt twopow_w'_le, Nat.mod_eq_of_lt (a := 1), Nat.mod_eq_of_lt] at this
          lia
          · rw [Nat.add_comm, ← Nat.add_assoc, Nat.add_comm (n := 1), Nat.sub_one_add_one, Nat.pow_add, Nat.mul_two]
            apply Nat.add_lt_add_right
            exact Nat.pow_lt_pow_right (by decide : 1 < 2) contra
            grind
          · lia
          lia
        rw [Nat.mod_eq_of_lt twopow_w'_le, Nat.or_comm, Nat.or_two_pow_eq_add_of_lt twopow_w'_le, Nat.add_comm, w'_eq_o',
            Nat.mod_eq_of_lt (by apply Nat.sub_one_lt (by grind)), Nat.pow_add, Nat.pow_one, Nat.self_add_sub_one, Nat.mul_comm]


/-- ANDing with `maskOfWidth o w` keeps exactly the low `w` bits. -/
theorem toNat_and_maskOfWidth {o w : Nat} (h : w ≤ o) (x : BitVec o) :
    (x &&& maskOfWidth o w).toNat = x.toNat % 2 ^ w := by
  rw [BitVec.toNat_and, toNat_maskOfWidth h, Nat.and_two_pow_sub_one_eq_mod]

/-- Introduction rule for every push lemma: it suffices that `b = a` mod `2^w`. -/
theorem setWidth_eq_and_maskOfWidth {o w : Nat} {a : BitVec w} {b : BitVec o}
    (h : w ≤ o) (hab : b.toNat % 2 ^ w = a.toNat) :
    a.setWidth o = b &&& maskOfWidth o w := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_and_maskOfWidth h, BitVec.toNat_setWidth_of_le h, hab]

/-- Adding one to a mask makes it a `BitVec.twoPow`. -/
theorem maskOfWidth_add_one_eq_twoPow {o w : Nat} (h : w ≤ o) :
    maskOfWidth o w + 1#o = BitVec.twoPow o w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_maskOfWidth h, BitVec.toNat_twoPow]
  cases o
  · have w_zero : w = 0 := by grind
    simp [w_zero]
  · congr
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    grind

/-- A mask is `BitVec.twoPow` minus one. -/
theorem maskOfWidth_eq_twoPow_sub_one {o w : Nat} (h : w ≤ o) :
    maskOfWidth o w = BitVec.twoPow o w - 1#o := by
  apply BitVec.eq_of_toNat_eq
  grind [maskOfWidth_add_one_eq_twoPow]

/-- A mask is an `allOnes` zero-extended to `o`. -/
theorem maskOfWidth_eq_allOnes {o w : Nat} (h : w ≤ o) : maskOfWidth o w = BitVec.zeroExtend o (BitVec.allOnes w)
  := by
  apply BitVec.eq_of_toNat_eq
  simp only [toNat_maskOfWidth h, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_allOnes]
  rw [Nat.mod_eq_of_lt (by grind [Nat.pow_le_pow_right (n := 2) (by lia) h])]

/-- The popcount of a mask is the value of the mask width. -/
theorem toNat_cpop_maskOfWidth_eq_width {o w : Nat} (h : w ≤ o) : (BitVec.cpop (maskOfWidth o w)).toNat = w
  := by
  simp only [maskOfWidth_eq_allOnes h, BitVec.truncate_eq_setWidth, BitVec.toNat_cpop_setWidth_eq_of_le h,
    BitVec.cpop_allOnes, BitVec.toNat_ofNat, Nat.mod_two_pow_self]

/-- Push a variable `Nat` which corresponds to a mask into a `cpop` of the mask. -/
theorem cpop_eq_width_of_maskOfWidth {o w : Nat} {m : BitVec o} (h : w ≤ o) (hm : m = maskOfWidth o w) : m.cpop = BitVec.ofNat o w := by
  apply BitVec.eq_of_toNat_eq
  simp only [hm, toNat_cpop_maskOfWidth_eq_width h, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by grind [Nat.lt_pow_self])]

/-- `o - w`, written with definitions the bitblaster can see. -/
theorem toNat_ofNat_sub_cpop_maskOfWidth {o w : Nat} (h : w ≤ o) :
    (BitVec.ofNat o o - (maskOfWidth o w).cpop).toNat = o - w := by
  have ho : o < 2 ^ o := Nat.lt_two_pow_self
  rw [cpop_eq_width_of_maskOfWidth h rfl, BitVec.toNat_sub_of_le, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt (by omega)]
  exact h

/-- Every mask of blast width `0` is the empty bitvector. -/
@[simp] theorem maskOfWidth_zero_eq_zero {w : Nat} : maskOfWidth 0 w = 0#0 := by
  apply BitVec.eq_of_toNat_eq
  simp [maskOfWidth, Nat.mod_one]

/-- The `i`th bit of `maskOfWidth o w` is enabled iff
the index `i` is inbounds of `o` and `w`. -/
@[simp] theorem getLsbD_maskOfWidth {o w : Nat} (i : Nat) :
    (maskOfWidth o w).getLsbD i = (decide (i < w) && decide (i < o)) := by
  rw [maskOfWidth, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  grind only

/-- The `i`th bit of `maskOfWidth o w` is enabled iff
the index `i` is inbounds of `w`. -/
@[simp] theorem getElem_maskOfWidth {o w : Nat} (i : Nat) (hi : i < o) :
    (maskOfWidth o w)[i] = decide (i < w) := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_maskOfWidth]
  grind only

/-- Mask of width 0 is the zero bitvector. -/
@[simp] theorem maskOfWidth_zero (o : Nat) : maskOfWidth o 0 = 0#o := by
  simp [maskOfWidth]

/-! ## Translating `Nat` width relations and arithmetic into mask operations -/

/-- Equality on the widths translates to equality on the masks.
    (Redundant hypotheses needed to match the shape of other width-to-bv theorems.) -/
theorem eq_of_eq_of_eq_maskOfWidth {o w₁ w₂ : Nat} {m₁ m₂ : BitVec o} (_h₁ : w₁ ≤ o) (_h₂ : w₂ ≤ o)
    (hm₁ : m₁ = maskOfWidth o w₁) (hm₂ : m₂ = maskOfWidth o w₂)
    (hw₁w₂ : w₁ = w₂) : (m₁ = m₂) := by
  subst m₁ m₂
  congr

/-- LT on the widths translates to LT on the masks. -/
theorem lt_of_lt_of_eq_maskOfWidth {o w₁ w₂ : Nat} {m₁ m₂ : BitVec o} (h₁ : w₁ ≤ o) (h₂ : w₂ ≤ o)
    (hm₁ : m₁ = maskOfWidth o w₁) (hm₂ : m₂ = maskOfWidth o w₂)
    (hw₁w₂ : w₁ < w₂) : (m₁ < m₂) := by
  subst m₁ m₂
  rw [BitVec.lt_def, toNat_maskOfWidth h₁, toNat_maskOfWidth h₂,
      Nat.sub_lt_sub_iff_right (by grind), Nat.pow_lt_pow_iff_right (by grind)]
  exact hw₁w₂

/-- LE on the widths translates to LE on the masks. -/
theorem le_of_le_of_eq_maskOfWidth {o w₁ w₂ : Nat} {m₁ m₂ : BitVec o} (h₁ : w₁ ≤ o) (h₂ : w₂ ≤ o)
    (hm₁ : m₁ = maskOfWidth o w₁) (hm₂ : m₂ = maskOfWidth o w₂)
    (hw₁w₂ : w₁ ≤ w₂) : (m₁ ≤ m₂) := by
  subst m₁ m₂
  rw [BitVec.le_def, toNat_maskOfWidth h₁, toNat_maskOfWidth h₂,
      Nat.sub_le_sub_iff_right (by grind), Nat.pow_le_pow_iff_right (by grind)]
  exact hw₁w₂

/-- Adding widths becomes shfiting left of the sum of the masks popcount. -/
theorem add_eq_shiftLeft_of_maskOfWidth {o w₁ w₂ : Nat} {m₁ m₂ m₃ : BitVec o}
    (h₁ : w₁ ≤ o) (h₂ : w₂ ≤ o) (h₁₂ : w₁ + w₂ ≤ o)
    (hm₁ : m₁ = maskOfWidth o w₁) (hm₂ : m₂ = maskOfWidth o w₂)
    (hm₃ : m₃ = maskOfWidth o (w₁ + w₂)) :
    m₃ = (1#o <<< (BitVec.cpop m₁ + BitVec.cpop m₂)) - 1#o := by
  subst m₃
  rw [cpop_eq_width_of_maskOfWidth h₁ hm₁, cpop_eq_width_of_maskOfWidth h₂ hm₂,
      BitVec.ofNat_add_ofNat, BitVec.shiftLeft_ofNat_eq, BitVec.shiftLeft_eq_mul_twoPow,
      BitVec.one_mul, Nat.mod_eq_of_lt (by grind[Nat.lt_pow_self]), maskOfWidth_eq_twoPow_sub_one h₁₂]

/-- Subtracting widths becomes shifting right of the subtrahends popcount. -/
theorem sub_eq_shiftRight_of_maskOfWidth {o w₁ w₂ : Nat} {m₁ m₂ m₃ : BitVec o}
    (h₁ : w₁ ≤ o) (h₂ : w₂ ≤ o)
    (hm₁ : m₁ = maskOfWidth o w₁) (hm₂ : m₂ = maskOfWidth o w₂)
    (hm₃ : m₃ = maskOfWidth o (w₁ - w₂)) :
    m₃ = m₁ >>> BitVec.cpop m₂ := by
  subst m₃
  by_cases h₁₂zero : w₂ ≤ w₁
  · apply BitVec.eq_of_toNat_eq
    rw [cpop_eq_width_of_maskOfWidth h₂ hm₂, toNat_maskOfWidth, BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
        BitVec.toNat_ushiftRight, hm₁, toNat_maskOfWidth, Nat.mod_eq_of_lt (a := w₂) (by grind[Nat.lt_two_pow_self]),
        Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt_le]
    all_goals grind [Nat.mul_sub_right_distrib, Nat.pow_sub_mul_pow 2 h₁₂zero]
  · rw [cpop_eq_width_of_maskOfWidth h₂ hm₂, BitVec.ushiftRight_eq', BitVec.toNat_ofNat, Nat.mod_eq_of_lt, Nat.sub_eq_zero_of_le (by grind), maskOfWidth_zero]
    apply BitVec.eq_of_toNat_eq
    rw [hm₁, BitVec.toNat_ushiftRight, toNat_maskOfWidth h₁, Nat.shiftRight_eq_zero, BitVec.toNat_zero]
    have : w₁ < w₂ := by grind
    grind[Nat.pow_lt_pow_right (a := 2) (by decide) this]
    grind[Nat.lt_two_pow_self]

/-! ## The sign bit helpers -/

/-- `signBitOfMask m` keeps only the top bit of the mask `m`.
This is used to extract the sign bit of a width `o` bitvector. -/
def signBitOfMask {o : Nat} (m : BitVec o) := m - (m >>> 1)

theorem signBitOfMask_eq {o : Nat} (m : BitVec o) :
    signBitOfMask m = m - (m >>> 1) := by
  unfold signBitOfMask
  rfl

/-- The zero bitvector, which is the mask of width `0`, has no sign bit. -/
@[simp] theorem signBitOfMask_zero {o : Nat} : signBitOfMask (0#o) = 0#o := by
  simp [signBitOfMask]

/-- The `Nat` denotation of `signBitOfMask` of a mask of width `w`
is given by `2^w` minus `2^(w - 1)`. -/
theorem toNat_signBitOfMask_maskOfWidth {o w : Nat} (h : w ≤ o) :
    (signBitOfMask (maskOfWidth o w)).toNat = 2 ^ w - 2 ^ (w - 1) := by
  rw [signBitOfMask, BitVec.toNat_sub_of_le (BitVec.ushiftRight_one_le _),
    BitVec.toNat_ushiftRight,
    toNat_maskOfWidth h, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by lia⟩
      lia
    have h3 : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
    lia

/-- The sign bit of a mask of non-zero width `w` is the bitvector `2^(w - 1)`. -/
@[simp] theorem signBitOfMask_maskOfWidth_eq_twoPow_of_pos {o w : Nat} (h : w ≤ o) (hw : 0 < w) :
    signBitOfMask (maskOfWidth o w) = BitVec.twoPow o (w - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_signBitOfMask_maskOfWidth h, BitVec.toNat_twoPow,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by lia) (by lia : w - 1 < o))]
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by lia⟩
    lia
  lia
