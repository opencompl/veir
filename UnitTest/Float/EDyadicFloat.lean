module

import Veir.Data.Float.EDyadicFloat
import Veir.Data.Float.OfFloat

meta import Veir.Data.Float.EDyadicFloat
meta import Veir.Data.Float.OfFloat

namespace UnitTest.Float.EDyadicFloat

open Veir.Data.Float
open Veir.Data.Float.FloatValue (ofFloat ofFloat32)

/-! ## `toFloatValue ∘ ofFloatValue = id` on representable values

`ofFloatValue` interprets the bits exactly, and `toFloatValue` re-encodes
them, so the round trip is the identity on finite/zero/infinite inputs. -/

/-- Round-trip a double through `EDyadicFloat .f64 .RNE`. -/
def rt64 (x : FloatValue .f64) : FloatValue .f64 :=
  EDyadicFloat.toFloatValue FloatFormat.isIEEE_f64
    (EDyadicFloat.ofFloatValue (mode := .RNE) FloatFormat.isIEEE_f64 x)

#guard rt64 (ofFloat 1.0) = ofFloat 1.0
#guard rt64 (ofFloat 1.5) = ofFloat 1.5
#guard rt64 (ofFloat (-2.0)) = ofFloat (-2.0)
#guard rt64 (ofFloat 0.0) = ofFloat 0.0
#guard rt64 (ofFloat (-0.0)) = ofFloat (-0.0)
#guard rt64 (ofFloat 1024.0) = ofFloat 1024.0
#guard rt64 (ofFloat (1.0 / 0.0)) = ofFloat (1.0 / 0.0)
#guard rt64 (ofFloat 3.140625) = ofFloat 3.140625

/-- Round-trip a single through `EDyadicFloat .f32 .RNE`. -/
def rt32 (x : FloatValue .f32) : FloatValue .f32 :=
  EDyadicFloat.toFloatValue FloatFormat.isIEEE_f32
    (EDyadicFloat.ofFloatValue (mode := .RNE) FloatFormat.isIEEE_f32 x)

#guard rt32 (ofFloat32 1.0) = ofFloat32 1.0
#guard rt32 (ofFloat32 (-1.5)) = ofFloat32 (-1.5)
#guard rt32 (ofFloat32 0.0) = ofFloat32 0.0

/-! ## `ofEDyadic` rounds to the format

At the integer-grade format `(4, 0)`, `ofEDyadic` rounds `1.5` to the even
integer `2` under RNE, exercising the `EDyadic.round` wrapper. -/

/-- The integer-grade format `(4, 0)`. -/
def e4m0 : FloatFormat := { mantissa := 0, exponent := 4, bias := 7, canonicalName := "e4m0" }

#guard (EDyadicFloat.ofEDyadic (format := e4m0) (mode := .RNE)
  (EDyadic.ofDyadic false (Dyadic.ofIntWithPrec 3 1))).value = EDyadic.ofDyadic false 2
-- already representable: identity
#guard (EDyadicFloat.ofEDyadic (format := .f64) (mode := .RNE)
  (EDyadic.ofDyadic false 3)).value = EDyadic.ofDyadic false 3

/-! ## Specials pass through the rounding wrapper -/

#guard (EDyadicFloat.ofEDyadic (format := .f64) (mode := .RNE) EDyadic.nan).value =
  EDyadic.nan
#guard (EDyadicFloat.ofEDyadic (format := .f64) (mode := .RNE)
  (EDyadic.infinity true)).value = EDyadic.infinity true
#guard (EDyadicFloat.ofEDyadic (format := .f64) (mode := .RNE)
  (EDyadic.zero true)).value = EDyadic.zero true

end UnitTest.Float.EDyadicFloat
