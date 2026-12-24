module

public import Veir.Data.Float.EDyadic.Compare
public import Veir.Data.Float.ToEDyadic

namespace Veir.Data.Float.FloatValue

public section

variable {format : FloatFormat} [format.IsIEEE]

/--
The IEEE 754 order of two values, or `none` if either is a NaN. Negative and positive zero are
equal.
-/
def compare (a b : FloatValue format) : Option Ordering :=
  a.toEDyadic.compare b.toEDyadic

end

end Veir.Data.Float.FloatValue
