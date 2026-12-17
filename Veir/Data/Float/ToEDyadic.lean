module

public import Veir.Data.Float.Encoding
public import Veir.Data.FP.EDyadic.Basic
import Veir.Data.FP.Sign

namespace Veir.Data.Float.FloatValue

public section

open Veir.Data.FP (EDyadic signToInt)

variable {format : FloatFormat}

/--
Convert a `FloatValue` to its precise mathematical value as an `EDyadic`,
following the IEEE-754 interpretation:
- biased exponent `allOnes` with non-zero significand → `nan`
- biased exponent `allOnes` with zero significand → signed `infinity`
- biased exponent `0` with zero significand → signed `zero`
- biased exponent `0` with non-zero significand → subnormal:
  `sig.toNat * 2^(1 - bias - s)` (with sign on the integer)
- otherwise normal:
  `(2^s + sig.toNat) * 2^(ex.toNat - bias - s)` (with sign on the integer)

Unlike `toExtRat`, this preserves the sign of `±0`.
-/
def toEDyadic (h : format.IsIEEE) (value : FloatValue format) : EDyadic :=
  if value.state h = .nan then .nan
  else if value.state h = .infinite then .infinity value.sign
  else if value.state h = .zero then .zero value.sign
  else
    -- normal, subnormal.
    EDyadic.ofDyadic value.sign
      (Dyadic.ofIntWithPrec (signToInt value.sign * sig) prec)
  where
    sig := value.mantissa.toNat + 2 ^ format.mantissa * (decide (value.state h = .normal)).toNat
    prec := (format.bias : Int) + (format.mantissa : Int) - (Nat.max value.exponent.toNat 1)

end

end Veir.Data.Float.FloatValue
