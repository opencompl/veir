module

import Veir.Data.FP.EDyadic.Pack
import Veir.Data.Float.ToEDyadic

meta import Veir.Data.FP.EDyadic.Pack
meta import Veir.Data.Float.OfFloat
meta import Veir.Data.Float.ToEDyadic

namespace UnitTest.Fp.EDyadic.Pack

open Veir.Data.FP
open Veir.Data.Float
open Veir.Data.Float.FloatValue (ofFloat)

/-- `FloatValue.toEDyadic`, for the IEEE formats used in these tests. -/
private def toEDyadic {format : FloatFormat} (x : FloatValue format)
    (h : format.IsIEEE := by decide) : EDyadic :=
  x.toEDyadic h

#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic (ofFloat 0.0)) = ofFloat 0.0
#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic (ofFloat (-0.0))) = ofFloat (-0.0)

#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic (ofFloat 1.0)) = ofFloat 1.0
#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic (ofFloat (-1.0))) = ofFloat (-1.0)
#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic (ofFloat 2.0)) = ofFloat 2.0
#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic (ofFloat 0.5)) = ofFloat 0.5
#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic (ofFloat 1.5)) = ofFloat 1.5
#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic (ofFloat (-1.5))) = ofFloat (-1.5)
#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic (ofFloat 1024.0)) = ofFloat 1024.0

#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic (ofFloat (1.0 / 0.0))) = ofFloat (1.0 / 0.0)
#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic (ofFloat (-1.0 / 0.0))) = ofFloat (-1.0 / 0.0)

#guard (EDyadic.pack (format := .f64) (by decide) .nan).state (by decide) = .nan
#guard EDyadic.pack (format := .f64) (by decide) .nan = .ofBits 0x7ff8000000000000#_

#guard EDyadic.pack (format := .f64) (by decide) (.zero false) =
  FloatValue.ofFields (sign := false) (exponent := 0#11) (mantissa := 0#52)
#guard EDyadic.pack (format := .f64) (by decide) (.zero true) =
  FloatValue.ofFields (sign := true) (exponent := 0#11) (mantissa := 0#52)
#guard EDyadic.pack (format := .f64) (by decide) (.infinity false) =
  FloatValue.ofFields (sign := false) (exponent := BitVec.allOnes 11) (mantissa := 0#52)
#guard EDyadic.pack (format := .f64) (by decide) (.infinity true) =
  FloatValue.ofFields (sign := true) (exponent := BitVec.allOnes 11) (mantissa := 0#52)

/-- Smallest positive representable double (subnormal `2^(-1074)`). -/
def smallestPositiveSubnormal : FloatValue .f64 :=
  FloatValue.ofFields (sign := false) (exponent := 0#11) (mantissa := 1#52)

#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic smallestPositiveSubnormal) =
  smallestPositiveSubnormal

/-- The negative counterpart: `-2^(-1074)`. -/
def smallestNegativeSubnormal : FloatValue .f64 :=
  FloatValue.ofFields (sign := true) (exponent := 0#11) (mantissa := 1#52)

#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic smallestNegativeSubnormal) =
  smallestNegativeSubnormal

/-- A larger subnormal with several bits set in the significand. -/
def someSubnormal : FloatValue .f64 :=
  FloatValue.ofFields (sign := false) (exponent := 0#11) (mantissa := 7#52)

#guard EDyadic.pack (format := .f64) (by decide) (toEDyadic someSubnormal) = someSubnormal

/-- The packed value `1.0` in `(e, s) = (5, 10)`: bias `15`, biased exponent `15`. -/
def oneHalfPrec : FloatValue .f16 :=
  FloatValue.ofFields (sign := false) (exponent := 15#5) (mantissa := 0#10)

#guard EDyadic.pack (format := .f16) (by decide) (toEDyadic oneHalfPrec) = oneHalfPrec

/-- Smallest positive subnormal in `(5, 10)`: `2^(-24)`. -/
def smallestPositiveSubnormalHalf : FloatValue .f16 :=
  FloatValue.ofFields (sign := false) (exponent := 0#5) (mantissa := 1#10)

#guard EDyadic.pack (format := .f16) (by decide) (toEDyadic smallestPositiveSubnormalHalf) =
  smallestPositiveSubnormalHalf

/-- Largest finite normal in `(5, 10)`: biased exponent `30`, all significand bits set. -/
def largestNormalHalf : FloatValue .f16 :=
  FloatValue.ofFields (sign := false) (exponent := 30#5) (mantissa := BitVec.allOnes 10)

#guard EDyadic.pack (format := .f16) (by decide) (toEDyadic largestNormalHalf) = largestNormalHalf

end UnitTest.Fp.EDyadic.Pack
