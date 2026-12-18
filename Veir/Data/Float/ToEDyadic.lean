module

import Veir.Data.Float.Encoding
public import Veir.Data.Float.ToExtRat
public import Veir.Data.Float.EDyadic.Basic

namespace Veir.Data.Float.PackedFloat

public section

open IEEE (bias)

/--
Convert a `PackedFloat e s` to its precise mathematical value as an `EDyadic`,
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
def toEDyadic {e s : Nat} (pf : PackedFloat e s) : EDyadic :=
  if pf.state = .nan then .nan
  else if pf.state = .infinite then .infinity pf.sign
  else if pf.state = .zero then .zero pf.sign
  else
    -- normal, subnormal.
    EDyadic.ofDyadic pf.sign
      (Dyadic.ofIntWithPrec (signToInt pf.sign * sig) prec)
  where
    sig := pf.sig.toNat  + 2 ^ s * (decide (pf.state = .normal)).toNat
    prec := (bias e : Int) + (s : Int) - (Nat.max pf.ex.toNat 1)


end

end Veir.Data.Float.PackedFloat
