module

public import Veir.Data.Float.Encoding
import Veir.Data.Float.EDyadic.Compare
import Veir.Data.Float.EDyadicFloat
import Veir.Data.Float.ToEDyadic

/-!
# IEEE floating point operations

IEEE 754 operations, rounding to nearest with ties to even, on the formats that `IsIEEE` describes.
-/

namespace Veir.Data.Float

public section

namespace FloatValue

variable {format : FloatFormat}

/-- Whether the value is a NaN. -/
def isNaN (h : format.IsIEEE) (value : FloatValue format) : Bool :=
  value.toEDyadic h matches .nan

/-- Whether the value is positive or negative infinity. -/
def isInfinite (h : format.IsIEEE) (value : FloatValue format) : Bool :=
  value.toEDyadic h matches .infinity _

/-- The integer `n`, rounded to the nearest value of `format`, ties to even. -/
def ofInt (h : format.IsIEEE) (n : Int) : FloatValue format :=
  (EDyadicFloat.ofEDyadic (.ofDyadic false n) : EDyadicFloat format .RNE).toFloatValue h

/--
The IEEE order of `a` and `b`, or `none` if either is a NaN. Negative and positive zero are equal.
-/
def compare (h : format.IsIEEE) (a b : FloatValue format) : Option Ordering :=
  (a.toEDyadic h).compare (b.toEDyadic h)

/-- Swapping the arguments swaps the order. -/
theorem compare_swap (h : format.IsIEEE) (a b : FloatValue format) :
    b.compare h a = (a.compare h b).map Ordering.swap :=
  EDyadic.compare_swap _ _

end FloatValue

end

end Veir.Data.Float
