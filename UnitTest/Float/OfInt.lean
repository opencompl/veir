module

import Veir.Data.Float.OfInt

meta import Veir.Data.Float.OfFloat
meta import Veir.Data.Float.OfInt

namespace UnitTest.Float.OfInt

open Veir.Data.Float
open Veir.Data.Float.FloatValue (ofFloat ofFloat32 ofInt)

#guard ofInt (format := .f64) .RNE 0 = ofFloat (Float.ofInt 0)
#guard ofInt (format := .f64) .RNE 1 = ofFloat (Float.ofInt 1)
#guard ofInt (format := .f64) .RNE (-1) = ofFloat (Float.ofInt (-1))
-- `2^53 + 1` is a tie and rounds to even, `2^53`.
#guard ofInt (format := .f64) .RNE (2 ^ 53 + 1) = ofFloat (Float.ofInt (2 ^ 53 + 1))
-- The largest `i64` rounds up to `2^63`.
#guard ofInt (format := .f64) .RNE (2 ^ 63 - 1) = ofFloat (Float.ofInt (2 ^ 63 - 1))
#guard ofInt (format := .f64) .RNE (-2 ^ 63) = ofFloat (Float.ofInt (-2 ^ 63))
-- Rounding up instead, `2^53 + 1` becomes `2^53 + 2`.
#guard ofInt (format := .f64) .RTP (2 ^ 53 + 1) = ofFloat (Float.ofInt (2 ^ 53 + 2))

#guard ofInt (format := .f32) .RNE 0 = ofFloat32 (Float32.ofInt 0)
#guard ofInt (format := .f32) .RNE 1 = ofFloat32 (Float32.ofInt 1)
#guard ofInt (format := .f32) .RNE (-1) = ofFloat32 (Float32.ofInt (-1))
-- `2^24 + 1` is a tie and rounds to even, `2^24`.
#guard ofInt (format := .f32) .RNE (2 ^ 24 + 1) = ofFloat32 (Float32.ofInt (2 ^ 24 + 1))
-- The largest `i32` rounds up to `2^31`.
#guard ofInt (format := .f32) .RNE (2 ^ 31 - 1) = ofFloat32 (Float32.ofInt (2 ^ 31 - 1))

end UnitTest.Float.OfInt
