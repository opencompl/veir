module

public import Veir.Data.Float.Encoding
import Veir.Data.Float.ToEDyadic
import Veir.Data.FP.EDyadic.Compare
import Veir.Data.FP.EDyadic.Pack
import Veir.Data.FP.EDyadic.Round

/-!
# IEEE floating point operations

IEEE 754 operations, rounding to nearest with ties to even, on the formats that `IsIEEE` describes.
-/

namespace Veir.Data.Float

public section

open Veir.Data.FP (EDyadic)

namespace FloatValue

variable {format : FloatFormat}

/-- The value of `format` nearest to `x`, ties to even. -/
private def ofEDyadic (h : format.IsIEEE) (x : EDyadic) : FloatValue format :=
  EDyadic.pack h (EDyadic.round .RNE format.exponent format.mantissa x)

/-- Whether the value is a NaN. -/
def isNaN (h : format.IsIEEE) (value : FloatValue format) : Bool :=
  value.toEDyadic h matches .nan

/-- Whether the value is positive or negative infinity. -/
def isInfinite (h : format.IsIEEE) (value : FloatValue format) : Bool :=
  value.toEDyadic h matches .infinity _

/-- The integer `n`, rounded to the nearest value of `format`, ties to even. -/
def ofInt (h : format.IsIEEE) (n : Int) : FloatValue format :=
  ofEDyadic h (.ofDyadic false n)

/--
The IEEE order of `a` and `b`, or `none` if either is a NaN. Negative and positive zero are equal.
-/
def compare (h : format.IsIEEE) (a b : FloatValue format) : Option Ordering :=
  (a.toEDyadic h).compare (b.toEDyadic h)

/-- Swapping the arguments swaps the order. -/
theorem compare_swap (h : format.IsIEEE) (a b : FloatValue format) :
    b.compare h a = (a.compare h b).map Ordering.swap :=
  EDyadic.compare_swap _ _

/-- Two values are ordered exactly when each is equal to itself, which a NaN is not. -/
theorem isSome_compare (h : format.IsIEEE) (a b : FloatValue format) :
    (a.compare h b).isSome = (a.compare h a == some .eq && b.compare h b == some .eq) :=
  EDyadic.isSome_compare _ _

end FloatValue

end

end Veir.Data.Float
