module

public import UnitTest.Float.EDyadic
public import UnitTest.Float.FastFloat
public import UnitTest.Float.FastFloatSmoke
public import UnitTest.Float.OfEDyadic
public import UnitTest.Float.ToEDyadic
public import UnitTest.Float.ToExtRat
import Veir.Data.Float.Encoding

meta import Veir.Data.Float.Encoding

namespace UnitTest.Float

open Veir.Data.Float

/-! ## IEEE formats -/

#guard !decide FloatFormat.f80.IsIEEE
#guard !decide FloatFormat.f8E4M3FN.IsIEEE
#guard !decide FloatFormat.f8E4M3FNUZ.IsIEEE

/-- The IEEE operations on `FloatValue` reject a format that is not IEEE. -/
example : True := by
  fail_if_success have := FloatValue.nan .f8E4M3FN
  trivial

end UnitTest.Float
