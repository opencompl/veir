module

public import UnitTest.Float.Compare
public import UnitTest.Float.EDyadic
public import UnitTest.Float.Encoding
public import UnitTest.Float.FastFloat
public import UnitTest.Float.FastFloatSmoke
public import UnitTest.Float.IEEE
public import UnitTest.Float.OfEDyadic
public import UnitTest.Float.OfInt
public import UnitTest.Float.ToEDyadic
public import UnitTest.Float.ToExtRat
import Veir.Data.Float.Encoding

meta import Veir.Data.Float.Encoding

namespace UnitTest.Float

open Veir.Data.Float

/-! ## IEEE formats -/

/-- `f80` stores the leading bit of the significand explicitly. -/
example : ¬ FloatFormat.f80.IsIEEE := by
  intro h
  simpa [FloatFormat.f80] using h.explicitLeadingBit_eq_false

/-- `f8E4M3FN` has no infinities. -/
example : ¬ FloatFormat.f8E4M3FN.IsIEEE := by
  intro h
  simpa [FloatFormat.f8E4M3FN] using h.hasInf_eq_true

/-- `f8E4M3FNUZ` has no negative zero. -/
example : ¬ FloatFormat.f8E4M3FNUZ.IsIEEE := by
  intro h
  simpa [FloatFormat.f8E4M3FNUZ] using h.hasNegZero_eq_true

/-- The IEEE operations on `FloatValue` reject a format that is not IEEE. -/
example : True := by
  fail_if_success have := FloatValue.nan .f8E4M3FN
  trivial

end UnitTest.Float
