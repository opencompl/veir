module

public import Veir.Data.Float.Encoding
public import Veir.Data.Float.EDyadic.Basic
public import Veir.Data.Float.IEEE

namespace Veir.Data.Float.FloatValue

public section

open IEEE (biasedExp normalSigShift subnormalSigShift trailingSigMask
  minBiasedExponent maxBiasedExponent)

variable {format : FloatFormat}

/-- Pack a nonzero dyadic `(-1)^sign * |n| * 2^(-k)` (with `n` odd) into a `FloatValue`. -/
def packOfOdd [format.IsIEEE] (n k : Int) : FloatValue format :=
  let e := format.exponent
  let s := format.mantissa
  -- Sign extracted from the integer numerator.
  let sign : Bool := decide (n < 0)
  -- Biased exponent of the value in the target format.
  let biasedEx : Int := biasedExp format n k
  -- Boundary between normal and overflow regimes.
  let maxEx : Int := (maxBiasedExponent format : Int)
  if (minBiasedExponent : Int) ≤ biasedEx ∧ biasedEx ≤ maxEx then
    -- Normal range. Align `|n|` so its leading bit lands at position `s`,
    -- giving the full significand (with hidden bit) in `[2^s, 2^(s+1))`.
    let alignedSig : Nat := n.natAbs <<< normalSigShift format n
    -- Mask out the implicit hidden bit to obtain the stored trailing
    -- significand (equivalent to `alignedSig - 2^s` since bit `s` is set).
    let trailingSig : Nat := alignedSig &&& trailingSigMask format
    FloatValue.ofFields sign (BitVec.ofInt e biasedEx) (BitVec.ofNat s trailingSig)
  else if biasedEx ≤ 0 then
    -- Subnormal range. Stored exponent is zero; shift `|n|` into the
    -- subnormal grid so its value matches `|n| * 2^(-k)` at the scale
    -- `2^(-bias - s + 1)`.
    let subnormalSig : Nat := n.natAbs <<< (subnormalSigShift format k).toNat
    FloatValue.ofFields sign 0#e (BitVec.ofNat s subnormalSig)
  else
    -- Overflow: biased exponent exceeds `maxBiasedExponent`; saturate.
    FloatValue.infinity format sign

/--
Pack an `EDyadic` value into a `FloatValue`;
`∀ (x : FloatValue format), ofEDyadic (toEDyadic x) = x` for every `x` that is not a NaN.
The value must be representable in `format`, as the result of `EDyadic.round` is.
-/
def ofEDyadic [format.IsIEEE] : EDyadic → FloatValue format
  | .nan => FloatValue.nan format
  | .infinity sign => FloatValue.infinity format sign
  | .zero sign => FloatValue.zero format sign
  | .nonzeroFinite (.ofOdd n k _) _ => packOfOdd n k

end

end Veir.Data.Float.FloatValue
