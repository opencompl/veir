module

public import Veir.Data.Float.ExtRat.Basic
public import Veir.Data.Float.Encoding
public import Veir.Data.Float.Sign
public import Veir.ForLean

namespace Veir.Data.Float.FloatValue

public section

variable {format : FloatFormat}

/--
The fractional contribution of the trailing significand: `sig.toNat / 2^s`.
For a normal float this lies in `[0, 1)` and is added to the implicit leading
`1`; for a subnormal float this is multiplied by the minimum exponent directly.
-/
def sigFrac {s : Nat} (sig : BitVec s) : Rat :=
  (sig.toNat : Rat) / ((2 ^ s : Nat) : Rat)

/--
Convert a `FloatValue` to its precise mathematical value as an `ExtRat`,
following the IEEE-754 interpretation (Section 3.4 of the IEEE-754 standard,
https://standards.ieee.org/ieee/754/6210/):
- biased exponent `allOnes` with non-zero significand → `NaN`
- biased exponent `allOnes` with zero significand → signed `Infinity`
- biased exponent `0` with zero significand → `Number 0` (sign discarded)
- biased exponent `0` with non-zero significand → subnormal:
  `(-1)^sign * 2^(-bias + 1) * (sig / 2^s)`
- otherwise normal:
  `(-1)^sign * 2^(ex - bias) * (1 + sig / 2^s)`
-/
def toExtRat [format.IsIEEE] (value : FloatValue format) : ExtRat :=
  if value.exponent = BitVec.allOnes _ then
    if value.mantissa = 0#_ then .infinity value.sign
    else .nan
  else if value.exponent = 0#_ then
    if value.mantissa = 0#_ then .number 0
    else
      .number (signToInt value.sign * Rat.twoPow (-(format.bias : Int) + 1) *
        sigFrac value.mantissa)
  else
    .number (signToInt value.sign *
      Rat.twoPow ((value.exponent.toNat : Int) - (format.bias : Int)) *
        (1 + sigFrac value.mantissa))

end

end Veir.Data.Float.FloatValue
