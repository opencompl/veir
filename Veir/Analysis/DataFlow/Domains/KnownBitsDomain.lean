module

public import Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Int.Basic

public section

namespace Veir

/-- Two masks recording which bits of an integer are known to be zero or one. -/
structure KnownBits where
  bitwidth : Nat
  zero : BitVec bitwidth
  one : BitVec bitwidth
  disjoint : zero &&& one = 0

namespace KnownBits

/-- A bitvector matches if the bits marked by `zero` are clear and those marked by `one` are set. -/
@[expose] def Matches (bits : KnownBits) (value : BitVec bits.bitwidth) : Prop :=
  value &&& bits.zero = 0 ∧ value &&& bits.one = bits.one

/-- Compute the known bits of a bitwise OR, returning `none` if the operand widths differ. -/
def bitwiseOr? (lhs rhs : KnownBits) : Option KnownBits :=
  if h : rhs.bitwidth = lhs.bitwidth then
    let rhsZero := rhs.zero.cast h
    let rhsOne := rhs.one.cast h
    let zero := lhs.zero &&& rhsZero
    let one := lhs.one ||| rhsOne
    have disjoint : zero &&& one = 0 := by
      ext i hi
      have hLhs := congrArg (fun v : BitVec lhs.bitwidth => v[i]) lhs.disjoint
      have hRhs := congrArg (fun v : BitVec rhs.bitwidth => (v.cast h)[i]) rhs.disjoint
      simp [zero, one, rhsZero, rhsOne] at hLhs hRhs ⊢
      exact fun hl hr => ⟨hLhs hl, hRhs hr⟩
    some { bitwidth := lhs.bitwidth, zero, one, disjoint }
  else none

/-- If `x` and `y` match their masks, `x ||| y` matches the masks returned by `bitwiseOr?`. -/
private theorem bitwiseOr?_matches {lhs rhs result : KnownBits}
    {x : BitVec lhs.bitwidth} {y : BitVec rhs.bitwidth}
    (h : lhs.bitwiseOr? rhs = some result)
    (hx : lhs.Matches x) (hy : rhs.Matches y) :
    result.Matches (x.setWidth result.bitwidth ||| y.setWidth result.bitwidth) := by
  rcases rhs with ⟨rhsWidth, rhsZero, rhsOne, hDisjoint⟩
  simp only [bitwiseOr?] at h
  split at h
  · subst rhsWidth
    cases h
    simp [Matches, BitVec.eq_of_getElem_eq_iff] at hx hy ⊢
    grind
  · cases h

/-- An LLVM integer matches if it has the same width as the masks and is either poison or
a concrete value satisfying the masks. -/
@[expose] def MatchesInt (bits : KnownBits) {w : Nat} (value : Data.LLVM.Int w) : Prop :=
  ∃ hw : w = bits.bitwidth,
    match value with
    | .val v => bits.Matches (v.cast hw)
    | .poison => True

/-- If the operands match their masks, the result of `llvm.or` matches the masks returned by
`bitwiseOr?`, with or without the `disjoint` flag. -/
theorem bitwiseOr?_sound {w : Nat} {lhs rhs result : KnownBits}
    {x y : Data.LLVM.Int w} (disjoint : Bool)
    (h : lhs.bitwiseOr? rhs = some result)
    (hx : lhs.MatchesInt x) (hy : rhs.MatchesInt y) :
    result.MatchesInt (x.or y disjoint) := by
  obtain ⟨hxWidth, hx⟩ := hx
  obtain ⟨hyWidth, hy⟩ := hy
  have hResultWidth : w = result.bitwidth := by grind only [bitwiseOr?]
  refine ⟨hResultWidth, ?_⟩
  cases x <;> cases y <;> simp [Data.LLVM.Int.or, Id.run]
  case val.val a b =>
    subst hResultWidth
    by_cases hPoison : disjoint ∧ (a &&& b) ≠ 0#_
    · simp [hPoison, pure]
    · simpa [hPoison] using bitwiseOr?_matches h hx hy

end KnownBits

end Veir
