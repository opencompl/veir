module

public meta import Veir.Meta.Tactic.BVDecide
public import Veir.Data.LLVM.Int.Bitblast
public import Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Int.Bitblast

open Veir.Data.LLVM

namespace Veir.Data.GMIR

public section

/--
 Like `LLVM.Int.select`, for a condition of any width, which is true when it is nonzero. This is the
 meaning gMIR's `G_SELECT` has on a target whose booleans are zero or one, such as RISC-V: LLVM
 leaves the meaning of a condition wider than `i1` to the target. For an `i1` condition, it is
 `select` (see `selectNonzero_one`).
-/
def selectNonzero {wc w : Nat} (c : Int wc) (x y : Int w) : Int w := Id.run do
  let .val c' := c | .poison
  if c' != 0#wc then x else y

@[veir_bv_normalize, grind =]
theorem isPoison_selectNonzero {wc w : Nat} (x y : Int w) (c : Int wc) :
    (selectNonzero c x y).isPoison =
      if h : c.isPoison = true then true
      else if c.getValue ≠ 0#wc then x.isPoison else y.isPoison := by
  cases c with
  | poison => simp [selectNonzero, Id.run, Int.isPoison]
  | val c' => by_cases hc : c' = 0#wc <;> simp [selectNonzero, Id.run, hc, Int.isPoison]

@[veir_bv_normalize, grind =]
theorem getValue_selectNonzero {wc w : Nat} (x y : Int w) (c : Int wc)
    (h : (selectNonzero c x y).isPoison = false) :
    (selectNonzero c x y).getValue h =
      if _ : c.getValue ≠ 0#wc then x.getValue else y.getValue := by
  cases c with
  | poison => simp [selectNonzero, Id.run, Int.isPoison] at h
  | val c' => by_cases hc : c' = 0#wc <;> simp [selectNonzero, Id.run, hc]

/--
 `p` plus `offset` bytes, as gMIR's `G_PTR_ADD` without flags: the address wraps around.
-/
def ptrAdd (p : Ptr) (offset : Int 64) : Ptr :=
  match p, offset with
  | .val p, .val offset => .val (p.addBytes offset.toNat)
  | _, _ => .poison

/--
 The amount `z` of a `w`-bit funnel shift or rotate, reduced modulo `w`. In gMIR, the amount (type
 group 1) may be wider or narrower than the shifted values (type group 0), and is read as an
 unsigned integer, as in LLVM's `G_FSHL`, `G_FSHR`, `G_ROTL` and `G_ROTR`.
-/
def funnelShiftAmount {w' : Nat} (w : Nat) : Int w' → Int w
  | .val z => .val (BitVec.ofNat w (z.toNat % w))
  | .poison => .poison

/-- gMIR's `G_ROTL`: the funnel shift left of `x` with itself by `z`. -/
def rotl {w w' : Nat} (x : Int w) (z : Int w') : Int w :=
  Int.fshl x x (funnelShiftAmount w z)

/-- gMIR's `G_ROTR`: the funnel shift right of `x` with itself by `z`. -/
def rotr {w w' : Nat} (x : Int w) (z : Int w') : Int w :=
  Int.fshr x x (funnelShiftAmount w z)

/-- For an `i1` condition, `selectNonzero` is `select`. -/
theorem selectNonzero_one {w : Nat} (c : Int 1) (x y : Int w) :
    selectNonzero c x y = Int.select c x y := by
  cases c with
  | poison => simp [selectNonzero, Int.select, Id.run]
  | val c' =>
    rcases BitVec.eq_zero_or_eq_one c' with rfl | rfl <;>
      simp [selectNonzero, Int.select, Id.run]

/--
Converts a shift amount (type group 1) to the width `w` of the shifted value (type group 0).
An amount that does not fit in `w` bits is out of range, so it is replaced by the all-ones value,
which is also out of range and hence yields the same (poison) result.
-/
def shiftAmount {w' : Nat} (w : Nat) : Data.LLVM.Int w' → Data.LLVM.Int w
  | .val v => .val (if v.toNat < w then BitVec.ofNat w v.toNat else BitVec.allOnes w)
  | .poison => .poison

/-- Converts a bit count to the width `w` of the result (type group 0) of `g_ctlz`/`g_cttz`/`g_ctpop`. -/
def resizeCount {w' : Nat} (w : Nat) : Data.LLVM.Int w' → Data.LLVM.Int w
  | .val v => .val (BitVec.ofNat w v.toNat)
  | .poison => .poison

/--
The `2 * w`-bit value whose low half is `lo` and whose high half is `hi`, as produced by gMIR's
`g_merge_values`. If either half is poison, the result is poison.
-/
-- TODO: A poison half should not make the other half poison, so that a half padded with
-- `g_implicit_def` (as LLVM does when narrowing `g_anyext`) keeps the defined half.
def mergeValues {w : Nat} (lo hi : Data.LLVM.Int w) : Data.LLVM.Int (w + w) :=
  match lo, hi with
  | .val lo, .val hi => .val (hi ++ lo)
  | _, _ => .poison

/--
The low and the high half of the `2 * w`-bit `x`, as produced by gMIR's `g_unmerge_values`.
If `x` is poison, both halves are poison.
-/
def unmergeValues {w : Nat} (x : Data.LLVM.Int (w + w)) :
    Data.LLVM.Int w × Data.LLVM.Int w :=
  match x with
  | .val x => (.val (x.truncate w), .val (x.extractLsb' w w))
  | .poison => (.poison, .poison)

/--
The sum of `x`, `y` and the carry `c`, and the carry out, as produced by gMIR's `g_uadde`. The sum
is taken modulo `2^w`, and the carry out is `1` if it does not fit in `w` bits. If any operand is
poison, both results are poison.
-/
def uaddWithCarry {w : Nat} (x y : Data.LLVM.Int w) (c : Data.LLVM.Int 1) :
    Data.LLVM.Int w × Data.LLVM.Int 1 :=
  match x, y, c with
  | .val x, .val y, .val c =>
    let sum := x + y + c.zeroExtend w
    -- `BitVec.carry w` is the carry out of a `w`-bit add, i.e. whether `x + y + c ≥ 2^w`.
    (.val sum, .val (BitVec.ofBool (BitVec.carry w x y (c.getLsbD 0))))
  | _, _, _ => (.poison, .poison)

/--
The difference of `x`, `y` and the borrow `b`, and the borrow out, as produced by gMIR's `g_usube`.
The difference is taken modulo `2^w`, and the borrow out is `1` if `x < y + b` as unsigned integers.
If any operand is poison, both results are poison.
-/
def usubWithBorrow {w : Nat} (x y : Data.LLVM.Int w) (b : Data.LLVM.Int 1) :
    Data.LLVM.Int w × Data.LLVM.Int 1 :=
  match x, y, b with
  | .val x, .val y, .val b =>
    -- `y + b` is at most `2^w`, so it fits in `w + 1` bits.
    let borrow := (x.zeroExtend (w + 1)).ult (y.zeroExtend (w + 1) + b.zeroExtend (w + 1))
    (.val (x - y - b.zeroExtend w), .val (BitVec.ofBool borrow))
  | _, _, _ => (.poison, .poison)

/--
Reverses the bits within each byte of `x`, as RISC-V's `brev8` (LLVM's `RISCV::G_BREV8`).
Reversing all bits also reverses the byte order, which `bswap` undoes. The verifier only accepts
widths of 8, 16, 32 and 64 bits.
-/
def brev8 {w : Nat} (x : Data.LLVM.Int w) : Data.LLVM.Int w :=
  if w = 8 then Data.LLVM.Int.bitreverse x else Data.LLVM.Int.bitreverse (Data.LLVM.Int.bswap x)

/-! ## Refinement of the LLVM operations

Where gMIR does not run the `Data.LLVM.Int` operation that LLVM does. The shift lemmas are stated
with the cast by which LLVM brings the amount to the width of the shifted value. -/

/-- A same-width shift amount: gMIR's `shiftAmount` keeps it in range and makes it all ones out of
range, which every shift then treats as the out-of-range amount it was. -/
private theorem shiftAmount_val {w : Nat} (y : BitVec w) :
    shiftAmount w (.val y) = if y.toNat < w then .val y else .val (BitVec.allOnes w) := by
  simp only [shiftAmount]
  split <;> simp [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem allOnes_ge {w : Nat} : BitVec.ofNat w w ≤ BitVec.allOnes w := by
  have := Nat.lt_two_pow_self (n := w)
  simp [BitVec.le_def, BitVec.toNat_allOnes, Nat.mod_eq_of_lt this]
  omega

private theorem ge_of_not_lt {w : Nat} {y : BitVec w} (h : ¬ y.toNat < w) : BitVec.ofNat w w ≤ y := by
  have := Nat.lt_two_pow_self (n := w)
  simp [BitVec.le_def, Nat.mod_eq_of_lt this]
  omega

theorem shl_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w)
    (n u : Bool) : x.shl (y.cast h) n u ⊒ x.shl (shiftAmount w y) n u := by
  subst h
  simp [Data.LLVM.Int.cast_self, Int.shl, shiftAmount]
  cases x <;> cases y <;> grind

theorem lshr_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w)
    (e : Bool) : x.lshr (y.cast h) e ⊒ x.lshr (shiftAmount w y) e := by
  subst h
  simp [Data.LLVM.Int.cast_self, Int.lshr, shiftAmount]
  cases x <;> cases y <;> grind

theorem ashr_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w)
    (e : Bool) : x.ashr (y.cast h) e ⊒ x.ashr (shiftAmount w y) e := by
  subst h
  simp [Data.LLVM.Int.cast_self, Int.ashr, shiftAmount]
  cases x <;> cases y <;> grind

theorem sshlSat_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w) :
    x.sshlSat (y.cast h) ⊒ x.sshlSat (shiftAmount w y) := by
  subst h
  simp [Data.LLVM.Int.cast_self, Int.sshlSat, shiftAmount]
  cases x <;> cases y <;> grind

theorem ushlSat_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w) :
    x.ushlSat (y.cast h) ⊒ x.ushlSat (shiftAmount w y) := by
  subst h
  simp [Data.LLVM.Int.cast_self, Int.ushlSat, shiftAmount]
  cases x <;> cases y <;> grind

/-- gMIR reduces the funnel shift amount modulo the width, as the funnel shift itself does. -/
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

/-- A count is refined by itself resized to the width it has. -/
theorem isRefinedBy_resizeCount {w : Nat} (c : Data.LLVM.Int w) : c ⊒ resizeCount w c := by
  have : resizeCount w c = c := by
    simp only [resizeCount, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    split <;> rfl
  rw [this]
  exact Data.LLVM.Int.isRefinedBy_refl _

end

end Veir.Data.GMIR
