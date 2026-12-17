module

public import Veir.Data.Float.Encoding
public import Veir.Data.FP.ExtRat.Basic
import Veir.Data.Float.ToEDyadic
import Veir.Data.FP.EDyadic.ToExtRat

namespace Veir.Data.Float.FloatValue

public section

open Veir.Data.FP (ExtRat)

/--
Convert a `FloatValue` to its precise mathematical value as an `ExtRat`.
Unlike `toEDyadic`, this discards the sign of `±0`.
-/
def toExtRat {format : FloatFormat} (h : format.IsIEEE) (value : FloatValue format) : ExtRat :=
  (value.toEDyadic h).toExtRat

end

end Veir.Data.Float.FloatValue
