module

import Veir.Data.Float.EDyadic.Round
import Veir.Data.Float.OfEDyadic
import Veir.Data.Float.ToEDyadic

meta import Veir.Data.Float.EDyadic.Round
meta import Veir.Data.Float.OfEDyadic
meta import Veir.Data.Float.OfFloat
meta import Veir.Data.Float.ToEDyadic

namespace UnitTest.Float.EDyadic.Round

open Veir.Data.Float
open Veir.Data.Float.FloatValue (ofEDyadic ofFloat)

/- `Dyadic.round` discharges its nonzero precondition with `native_decide` when `decide` cannot,
as for the values of `asDyadic` below. -/
set_option trustEvalAsAxioms true

/-! ## Identity on representable values

A nonzero `Dyadic` whose precision already fits in the target format
rounds to itself. (Zero is excluded by `Dyadic.round`'s precondition.) -/

#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec 1 0) .f64 =
  EDyadic.ofDyadic false (Dyadic.ofIntWithPrec 1 0)
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec 3 1) .f64 =
  EDyadic.ofDyadic false (Dyadic.ofIntWithPrec 3 1)
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec (-3) 1) .f64 =
  EDyadic.ofDyadic false (Dyadic.ofIntWithPrec (-3) 1)

/-! ## Tie-break to even (RNE)

In `f8E5M2`, the only representable finite values in `[4, 8)` are the
integers. Tie cases (`x.5`) round to the even integer. -/

-- 4.5 → 4 (between 4 and 5; pick even = 4)
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec 9 1) .f8E5M2 = EDyadic.ofDyadic false 4
-- 5.5 → 6 (between 5 and 6; pick even = 6)
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec 11 1) .f8E5M2 = EDyadic.ofDyadic false 6
-- 6.5 → 6 (between 6 and 7; pick even = 6)
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec 13 1) .f8E5M2 = EDyadic.ofDyadic false 6
-- −4.5 → −4
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec (-9) 1) .f8E5M2 = EDyadic.ofDyadic false (-4)
-- −5.5 → −6
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec (-11) 1) .f8E5M2 = EDyadic.ofDyadic false (-6)

/-! ## Strict closer-of-two (non-tie)

Values strictly closer to one of `lower` / `upper` round there. -/

-- 4.25 → 4 (closer to 4 than 5)
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec 17 2) .f8E5M2 = EDyadic.ofDyadic false 4
-- 4.75 → 5 (closer to 5 than 4)
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec 19 2) .f8E5M2 = EDyadic.ofDyadic false 5
-- −4.75 → −5
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec (-19) 2) .f8E5M2 = EDyadic.ofDyadic false (-5)

/-! ## `RTN` / `RTP` pick `lower` / `upper` -/

-- RTN(4.5) = 4, RTP(4.5) = 5 in the integers of `[4, 8)`
#guard Dyadic.round .RTN (Dyadic.ofIntWithPrec 9 1) .f8E5M2 = EDyadic.ofDyadic false 4
#guard Dyadic.round .RTP (Dyadic.ofIntWithPrec 9 1) .f8E5M2 = EDyadic.ofDyadic false 5

-- RTN/RTP of an exactly representable value collapse to the value.
#guard Dyadic.round .RTN (Dyadic.ofIntWithPrec 6 0) .f8E5M2 = EDyadic.ofDyadic false 6
#guard Dyadic.round .RTP (Dyadic.ofIntWithPrec 6 0) .f8E5M2 = EDyadic.ofDyadic false 6

-- RTN/RTP for negative: RTN(-4.5) = -5, RTP(-4.5) = -4.
#guard Dyadic.round .RTN (Dyadic.ofIntWithPrec (-9) 1) .f8E5M2 = EDyadic.ofDyadic false (-5)
#guard Dyadic.round .RTP (Dyadic.ofIntWithPrec (-9) 1) .f8E5M2 = EDyadic.ofDyadic false (-4)

/-! ## Overflow / infinity

Values beyond `maxFinite + half_ulp` (RNE boundary) round to ±∞.
For `f8E5M2`: bias = 15, maxFinite = (2^3 − 1) · 2^13 = 57344.
Half-ulp = 2^12 = 4096. RNE boundary = 61440. -/

-- 65536 = 2^16 is past the boundary → +∞.
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec 1 (-16 : Int)) .f8E5M2 = .infinity false
-- −65536 → −∞.
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec (-1) (-16 : Int)) .f8E5M2 = .infinity true

-- RTN(65536) = +maxFinite = 57344 in `f8E5M2`; RTP(65536) = +∞.
#guard Dyadic.round .RTN (Dyadic.ofIntWithPrec 1 (-16 : Int)) .f8E5M2 =
  EDyadic.ofDyadic false 57344
#guard Dyadic.round .RTP (Dyadic.ofIntWithPrec 1 (-16 : Int)) .f8E5M2 = .infinity false

-- RTN(-65536) = -∞; RTP(-65536) = -maxFinite = -57344.
#guard Dyadic.round .RTN (Dyadic.ofIntWithPrec (-1) (-16 : Int)) .f8E5M2 = .infinity true
#guard Dyadic.round .RTP (Dyadic.ofIntWithPrec (-1) (-16 : Int)) .f8E5M2 =
  EDyadic.ofDyadic false (-57344)

/-! ## Subnormals

Format `f8E5M2`: bias = 15, smallest subnormal = `2^(1 − 15 − 2) = 2^(-16)`.
A value smaller than half-min-subnormal rounds to `+0`. -/

-- 2^(-16): the smallest representable positive value, rounds to itself.
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec 1 16) .f8E5M2 =
  EDyadic.ofDyadic false (Dyadic.ofIntWithPrec 1 16)

-- 2^(-17) is half the smallest subnormal: tie between 0 and 2^(-16).
-- Tie to even: 0 is even, so round to +0.
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec 1 17) .f8E5M2 = .zero false

-- 3 · 2^(-18) = 2^(-16) · 3/4: closer to 2^(-16) than to 0, rounds up.
#guard Dyadic.round .RNE (Dyadic.ofIntWithPrec 3 18) .f8E5M2 =
  EDyadic.ofDyadic false (Dyadic.ofIntWithPrec 1 16)

/-! ## Round-trip via `pack ∘ round` against IEEE-754 doubles.

For doubles already representable in the format, `round` is the identity
on the dyadic value, and `pack` recovers the original bit pattern.
-/

def asDyadic (x : FloatValue .f64) : Dyadic :=
  match x.toEDyadic with
  | .nonzeroFinite d _ => d
  | _ => 0

#guard ofEDyadic (Dyadic.round .RNE (asDyadic (ofFloat 1.0)) .f64) =
  ofFloat 1.0
#guard ofEDyadic (Dyadic.round .RNE (asDyadic (ofFloat 1.5)) .f64) =
  ofFloat 1.5
#guard ofEDyadic (Dyadic.round .RNE (asDyadic (ofFloat (-1.5))) .f64) =
  ofFloat (-1.5)
#guard ofEDyadic (Dyadic.round .RNE (asDyadic (ofFloat 0.5)) .f64) =
  ofFloat 0.5
#guard ofEDyadic (Dyadic.round .RNE (asDyadic (ofFloat 1024.0)) .f64) =
  ofFloat 1024.0

end UnitTest.Float.EDyadic.Round
