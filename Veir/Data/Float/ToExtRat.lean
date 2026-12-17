module

public import Veir.Data.Float.Encoding
public import Veir.Data.Float.EDyadic.ExtRat
import Veir.Data.Float.ToEDyadic
import Veir.Data.Float.EDyadic.ToExtRat

namespace Veir.Data.Float.FloatValue

public section

/--
Convert a `FloatValue` to its precise mathematical value as an `ExtRat`.
Unlike `toEDyadic`, this discards the sign of `±0`.
-/
def toExtRat {format : FloatFormat} (h : format.IsIEEE) (value : FloatValue format) : ExtRat :=
  (value.toEDyadic h).toExtRat

end

end Veir.Data.Float.FloatValue
