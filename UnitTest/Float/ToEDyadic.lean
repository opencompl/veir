module

import Veir.Data.Float.ToEDyadic
import Veir.Data.Float.ToExtRat

meta import Veir.Data.Float.OfFloat
meta import Veir.Data.Float.ToEDyadic
meta import Veir.Data.Float.ToExtRat
meta import Veir.Data.FP.EDyadic.ToExtRat

namespace UnitTest.Float.ToEDyadic

open Veir.Data.FP
open Veir.Data.Float
open Veir.Data.Float.FloatValue (ofFloat)

/-- `FloatValue.toEDyadic` on doubles. -/
private def toEDyadic (x : FloatValue .f64) : EDyadic :=
  x.toEDyadic FloatFormat.isIEEE_f64

/-- `FloatValue.toExtRat` on doubles. -/
private def toExtRat (x : FloatValue .f64) : ExtRat :=
  x.toExtRat FloatFormat.isIEEE_f64

/-! ## Tests for `FloatValue.toEDyadic` against Lean's native `Float`.

The conversion preserves the sign of `±0` (unlike `toExtRat`), and otherwise
agrees with `toExtRat` after passing through `EDyadic.toExtRat`. -/

#guard toEDyadic (ofFloat 0.0) = .zero false
#guard toEDyadic (ofFloat (-0.0)) = .zero true

#guard (toEDyadic (ofFloat 0.0)).toExtRat = .number 0
#guard (toEDyadic (ofFloat (-0.0))).toExtRat = .number 0

#guard (toEDyadic (ofFloat 1.0)).toExtRat = .number 1
#guard (toEDyadic (ofFloat (-1.0))).toExtRat = .number (-1)
#guard (toEDyadic (ofFloat 2.0)).toExtRat = .number 2
#guard (toEDyadic (ofFloat 0.5)).toExtRat = .number (1 / 2)
#guard (toEDyadic (ofFloat 1.5)).toExtRat = .number (3 / 2)
#guard (toEDyadic (ofFloat (-1.5))).toExtRat = .number (-3 / 2)
#guard (toEDyadic (ofFloat 1024.0)).toExtRat = .number 1024

#guard toEDyadic (ofFloat (1.0 / 0.0)) = .infinity false
#guard toEDyadic (ofFloat (-1.0 / 0.0)) = .infinity true
#guard toEDyadic (ofFloat (0.0 / 0.0)) = .nan

/-! ## Agreement with `FloatValue.toExtRat`

For every finite, non-`±0` value, `(toEDyadic x).toExtRat = toExtRat x`.
For `±0` the EDyadic preserves the sign while `toExtRat` collapses to `number 0`. -/

#guard (toEDyadic (ofFloat 1.0)).toExtRat = toExtRat (ofFloat 1.0)
#guard (toEDyadic (ofFloat (-1.0))).toExtRat = toExtRat (ofFloat (-1.0))
#guard (toEDyadic (ofFloat 0.5)).toExtRat = toExtRat (ofFloat 0.5)
#guard (toEDyadic (ofFloat 1.5)).toExtRat = toExtRat (ofFloat 1.5)
#guard (toEDyadic (ofFloat 1024.0)).toExtRat = toExtRat (ofFloat 1024.0)
#guard (toEDyadic (ofFloat (1.0 / 0.0))).toExtRat = toExtRat (ofFloat (1.0 / 0.0))

/-! ## Subnormals

The smallest representable positive double is the subnormal `2^(-1074)`. -/

def smallestPositiveSubnormal : FloatValue .f64 :=
  FloatValue.ofFields (sign := false) (exponent := 0#11) (mantissa := 1#52)

#guard (toEDyadic smallestPositiveSubnormal).toExtRat =
  .number (1 / ((2 ^ 1074 : Nat) : Rat))

/-- The negative counterpart: `-2^(-1074)`. -/
def smallestNegativeSubnormal : FloatValue .f64 :=
  FloatValue.ofFields (sign := true) (exponent := 0#11) (mantissa := 1#52)

#guard (toEDyadic smallestNegativeSubnormal).toExtRat =
  .number (-1 / ((2 ^ 1074 : Nat) : Rat))

end UnitTest.Float.ToEDyadic
