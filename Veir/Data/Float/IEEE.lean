module

public import Veir.Data.Float.Basic

namespace Veir.Data.Float.FloatFormat

public section

/--
A format with the IEEE 754 encoding: the leading bit of the significand is implied, there are
infinities, NaNs and a negative zero, and the exponent has the IEEE bias.
-/
class IsIEEE (format : FloatFormat) : Prop where
  /-- A NaN needs a nonzero trailing significand. -/
  mantissa_pos : 0 < format.mantissa := by decide
  /-- Normal numbers need a biased exponent that is neither zero nor all ones. -/
  two_le_exponent : 2 ≤ format.exponent := by decide
  explicitLeadingBit_eq_false : format.explicitLeadingBit = false := by decide
  hasInf_eq_true : format.hasInf = true := by decide
  hasNaN_eq_true : format.hasNaN = true := by decide
  hasNegZero_eq_true : format.hasNegZero = true := by decide
  bias_eq : format.bias = 2 ^ (format.exponent - 1) - 1 := by decide

instance (format : FloatFormat) : Decidable format.IsIEEE :=
  if h₁ : 0 < format.mantissa then
  if h₂ : 2 ≤ format.exponent then
  if h₃ : format.explicitLeadingBit = false then
  if h₄ : format.hasInf = true then
  if h₅ : format.hasNaN = true then
  if h₆ : format.hasNegZero = true then
  if h₇ : format.bias = 2 ^ (format.exponent - 1) - 1 then
    isTrue ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  else isFalse (h₇ ·.bias_eq)
  else isFalse (h₆ ·.hasNegZero_eq_true)
  else isFalse (h₅ ·.hasNaN_eq_true)
  else isFalse (h₄ ·.hasInf_eq_true)
  else isFalse (h₃ ·.explicitLeadingBit_eq_false)
  else isFalse (h₂ ·.two_le_exponent)
  else isFalse (h₁ ·.mantissa_pos)

instance : FloatFormat.f16.IsIEEE := {}
instance : FloatFormat.bf16.IsIEEE := {}
instance : FloatFormat.f32.IsIEEE := {}
instance : FloatFormat.f64.IsIEEE := {}
instance : FloatFormat.f128.IsIEEE := {}
instance : FloatFormat.f8E5M2.IsIEEE := {}

end

end Veir.Data.Float.FloatFormat

namespace Veir.Data.Float.IEEE

public section

/-!
In the docstrings below, `e` is the exponent width (`format.exponent`), `s` is the mantissa
width (`format.mantissa`) and `bias` is the exponent bias (`format.bias`).
-/

/--
The largest biased exponent representing a finite normal number: `2^e - 2`.

Recall that the all-ones bitpattern of `2^e - 1` is reserved for `±∞` / NaN.
Hence the largest finite biased exponent is `(2^e - 1) - 1 = 2^e - 2`.
-/
def maxBiasedExponent (format : FloatFormat) [format.IsIEEE] : Nat := 2 ^ format.exponent - 2

/--
The smallest biased exponent representing a normal number: `1`.

Recall that the biased exponent `0` is reserved for `±0` and subnormals.
The next pattern, `1`, is therefore the smallest exponent used by a normal,
as well as the exponent value for subnormals.
The minimum is independent of the format width.
-/
def minBiasedExponent : Nat := 1

/--
The mathematical (unbiased) base-2 exponent of `n* 2^(-k)`

This gives us the exponent of `n * 2^(-k) = s * 2^unbiasedExp`,
where `s ∈ [1, 2)` is the significand after normalizing `n`.
-/
def unbiasedExp (n : Int) (k : Int) : Int :=
  (n.natAbs.log2 : Int) - k
/--
The IEEE-754 biased exponent, corresponding to a given unbiased exponent.
Obtained by adding the bias to the unbiased exponent.
-/
def biasedExp (format : FloatFormat) [format.IsIEEE] (n : Int) (k : Int) : Int :=
  (format.bias : Int) + unbiasedExp n k

/--
Left shift required to `n` such that when interpreted as an `s`-bit bitvector,
the leading `1` is in the `msb` position.

Suppose `n = 3 ~ 00011#5 (i.e. s = 5)`
Then `n.natAbs.log2 = 1`, and `normalSigShift format n = 5 - 1 = 4`.
This is because:

     n       <<< normalSigShift format n
  = 00011#5  <<< 4
  = 11000#5` [the leading `1` is at the `msb`]
-/
def normalSigShift (format : FloatFormat) [format.IsIEEE] (n : Int) : Nat :=
  format.mantissa - n.natAbs.log2

/--
Left shift required to align a subnormal number `n * 2^(-k)` to the `s`-bits.
Nonnegative iff `k ≤ bias + s - 1` (subnormal representability).

Solving for `sig`:
  sig * 2^(-bias - s + 1) = n * 2^(-k)
  sig = n * 2^(bias + s - 1 - k)
  sig = n <<< (bias + s - 1 - k)
               subnormal sig shift
-/
def subnormalSigShift (format : FloatFormat) [format.IsIEEE] (k : Int) : Int :=
  (format.bias : Int) + (format.mantissa : Int) - 1 - k

/--
Bitmask of the low `s` bits: `2^s - 1`.

Used to drop the hidden bit from a fully-aligned significand
`alignedSig ∈ [2^s, 2^(s+1))`. Since bit `s` is set and all higher bits
are clear in that range,
  `alignedSig &&& (2^s - 1) = alignedSig - 2^s`,
which is exactly the stored `s`-bit trailing significand.
-/
def trailingSigMask (format : FloatFormat) [format.IsIEEE] : Nat := 2 ^ format.mantissa - 1

end

end Veir.Data.Float.IEEE
