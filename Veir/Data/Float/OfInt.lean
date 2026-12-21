module

public import Veir.Data.Float.EDyadic.Round
public import Veir.Data.Float.OfEDyadic

namespace Veir.Data.Float.FloatValue

public section

variable {format : FloatFormat} [format.IsIEEE]

/-- The integer `n`, rounded to `format` per `mode`. Zero becomes positive zero. -/
def ofInt (mode : RoundingMode) (n : Int) : FloatValue format :=
  ofEDyadic ((EDyadic.ofDyadic false n).round mode format)

end

end Veir.Data.Float.FloatValue
