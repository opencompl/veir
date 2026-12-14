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
import Veir.Data.Float.IEEE

meta import Veir.Data.Float.IEEE
meta import Veir.Data.Float.OfFloat

namespace UnitTest.Float

open Veir.Data.Float
open Veir.Data.Float.FloatValue (ofFloat ofFloat32)

/-! ## IEEE formats -/

#guard decide FloatFormat.f16.IsIEEE
#guard decide FloatFormat.f32.IsIEEE
#guard decide FloatFormat.f64.IsIEEE
#guard decide FloatFormat.bf16.IsIEEE
#guard decide FloatFormat.f128.IsIEEE
#guard !decide FloatFormat.f80.IsIEEE
#guard !decide FloatFormat.f8E4M3FN.IsIEEE
#guard !decide FloatFormat.f8E4M3FNUZ.IsIEEE

/-! ## Agreement with Lean's native `Float` and `Float32` -/

-- `2^53 + 1` is a tie and rounds to even, `2^53`; the largest `i64` rounds up to `2^63`.
#guard [0, 1, -1, 2, 2 ^ 53 + 1, 2 ^ 63 - 1, -2 ^ 63].all fun n =>
  FloatValue.ofInt FloatFormat.isIEEE_f64 n == ofFloat (Float.ofInt n)

#guard [0, 1, -1, 2, 2 ^ 24 + 1, 2 ^ 31 - 1, -2 ^ 31].all fun n =>
  FloatValue.ofInt FloatFormat.isIEEE_f32 n == ofFloat32 (Float32.ofInt n)

/-- The order that Lean's native comparisons give, `none` if the values are unordered. -/
private def nativeCompare (x y : Float) : Option Ordering :=
  if x < y then some .lt else if x == y then some .eq else if y < x then some .gt else none

-- Zeros of both signs, a subnormal, infinities and a NaN.
private def values : List Float :=
  [0.0, -0.0, 1.0, -1.0, 2.0, 5e-324, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0]

#guard values.all fun x => values.all fun y =>
  FloatValue.compare FloatFormat.isIEEE_f64 (ofFloat x) (ofFloat y) == nativeCompare x y

#guard values.all fun x =>
  FloatValue.isNaN FloatFormat.isIEEE_f64 (ofFloat x) == x.isNaN &&
    FloatValue.isInfinite FloatFormat.isIEEE_f64 (ofFloat x) == x.isInf

end UnitTest.Float
