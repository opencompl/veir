module

public import Veir.Data.Float.Encoding
public import Veir.Data.FP.EDyadic.Round
import Veir.Data.Float.OfEDyadic
import Veir.Data.Float.ToEDyadic

namespace Veir.Data.Float.FloatValue

public section

open Veir.Data.FP

/--
Round a value of `format` into the target format `format'`
using the given IEEE-754 rounding mode.

The implementation is the composition
`FloatValue → EDyadic → (rounded) EDyadic → FloatValue`:
* `FloatValue.toEDyadic` converts the input to its precise dyadic value
  (preserving NaN, ±∞, and ±0).
* `Dyadic.round mode` rounds finite nonzero values to a representable
  value of `format'` per the given rounding mode.
* `FloatValue.ofEDyadic` re-encodes the result in the target format.

NaN, ±∞, and ±0 are propagated through; only the exponent and significand
widths change.
-/
def round {format format' : FloatFormat} (h : format.IsIEEE) (h' : format'.IsIEEE)
    (mode : RoundingMode) (value : FloatValue format) : FloatValue format' :=
  let edRounded : EDyadic :=
    match value.toEDyadic h with
    | .nonzeroFinite d hne => Dyadic.round mode d format'.exponent format'.mantissa hne
    | special => special
  ofEDyadic h' edRounded

end

end Veir.Data.Float.FloatValue
