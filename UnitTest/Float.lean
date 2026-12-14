module

public import UnitTest.Float.EDyadic.Compare
public import UnitTest.Float.EDyadic.Position
public import UnitTest.Float.EDyadic.Round
public import UnitTest.Float.EDyadicFloat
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

#guard decide FloatFormat.f16.IsIEEE
#guard decide FloatFormat.f32.IsIEEE
#guard decide FloatFormat.f64.IsIEEE
#guard decide FloatFormat.bf16.IsIEEE
#guard decide FloatFormat.f128.IsIEEE
#guard !decide FloatFormat.f80.IsIEEE
#guard !decide FloatFormat.f8E4M3FN.IsIEEE
#guard !decide FloatFormat.f8E4M3FNUZ.IsIEEE

end UnitTest.Float
