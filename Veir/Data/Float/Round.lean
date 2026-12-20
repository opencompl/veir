module

public import Veir.Data.Float.Encoding
public import Veir.Data.Float.EDyadic.Round
public import Veir.Data.Float.OfEDyadic
public import Veir.Data.Float.ToEDyadic

namespace Veir.Data.Float.FloatValue

public section

/--
Round a value of `format` into the target format `format'`
using the given IEEE-754 rounding mode.

The implementation is the composition
`FloatValue → EDyadic → (rounded) EDyadic → FloatValue`:
* `FloatValue.toEDyadic` converts the input to its precise dyadic value
  (preserving NaN, ±∞, and ±0).
* `EDyadic.round mode` rounds finite nonzero values to a representable
  value of `format'` per the given rounding mode.
* `FloatValue.ofEDyadic` re-encodes the result in the target format.

NaN, ±∞, and ±0 are propagated through; only the exponent and significand
widths change.
-/
def round {format format' : FloatFormat} [format.IsIEEE] [format'.IsIEEE]
    (mode : RoundingMode) (value : FloatValue format) : FloatValue format' :=
  ofEDyadic (value.toEDyadic.round mode format'.exponent format'.mantissa)

end

end Veir.Data.Float.FloatValue
