module

import Veir.Data.Float.OfEDyadic
import Veir.Data.Float.ToEDyadic

meta import Veir.Data.Float.OfEDyadic
meta import Veir.Data.Float.OfFloat
meta import Veir.Data.Float.ToEDyadic

namespace UnitTest.Float.OfEDyadic

open Veir.Data.Float
open Veir.Data.Float.FloatValue (ofEDyadic ofFloat toEDyadic)

#guard ofEDyadic (format := .f64) (toEDyadic (ofFloat 0.0)) = ofFloat 0.0
#guard ofEDyadic (format := .f64) (toEDyadic (ofFloat (-0.0))) = ofFloat (-0.0)

#guard ofEDyadic (format := .f64) (toEDyadic (ofFloat 1.0)) = ofFloat 1.0
#guard ofEDyadic (format := .f64) (toEDyadic (ofFloat (-1.0))) = ofFloat (-1.0)
#guard ofEDyadic (format := .f64) (toEDyadic (ofFloat 2.0)) = ofFloat 2.0
#guard ofEDyadic (format := .f64) (toEDyadic (ofFloat 0.5)) = ofFloat 0.5
#guard ofEDyadic (format := .f64) (toEDyadic (ofFloat 1.5)) = ofFloat 1.5
#guard ofEDyadic (format := .f64) (toEDyadic (ofFloat (-1.5))) = ofFloat (-1.5)
#guard ofEDyadic (format := .f64) (toEDyadic (ofFloat 1024.0)) = ofFloat 1024.0

#guard ofEDyadic (format := .f64) (toEDyadic (ofFloat (1.0 / 0.0))) = ofFloat (1.0 / 0.0)
#guard ofEDyadic (format := .f64) (toEDyadic (ofFloat (-1.0 / 0.0))) = ofFloat (-1.0 / 0.0)

#guard (ofEDyadic (format := .f64) .nan).state = .nan

#guard ofEDyadic (format := .f64) .nan = .ofBits 0x7ff8000000000000#_

#guard ofEDyadic (format := .f64) (.zero false) =
  FloatValue.ofFields (sign := false) (exponent := 0#11) (mantissa := 0#52)
#guard ofEDyadic (format := .f64) (.zero true) =
  FloatValue.ofFields (sign := true) (exponent := 0#11) (mantissa := 0#52)
#guard ofEDyadic (format := .f64) (.infinity false) =
  FloatValue.ofFields (sign := false) (exponent := BitVec.allOnes 11) (mantissa := 0#52)
#guard ofEDyadic (format := .f64) (.infinity true) =
  FloatValue.ofFields (sign := true) (exponent := BitVec.allOnes 11) (mantissa := 0#52)

/-- Smallest positive representable double (subnormal `2^(-1074)`). -/
def smallestPositiveSubnormal : FloatValue .f64 :=
  FloatValue.ofFields (sign := false) (exponent := 0#11) (mantissa := 1#52)

#guard ofEDyadic (format := .f64) (toEDyadic smallestPositiveSubnormal) =
  smallestPositiveSubnormal

/-- The negative counterpart: `-2^(-1074)`. -/
def smallestNegativeSubnormal : FloatValue .f64 :=
  FloatValue.ofFields (sign := true) (exponent := 0#11) (mantissa := 1#52)

#guard ofEDyadic (format := .f64) (toEDyadic smallestNegativeSubnormal) =
  smallestNegativeSubnormal

/-- A larger subnormal with several bits set in the significand. -/
def someSubnormal : FloatValue .f64 :=
  FloatValue.ofFields (sign := false) (exponent := 0#11) (mantissa := 7#52)

#guard ofEDyadic (format := .f64) (toEDyadic someSubnormal) = someSubnormal

/-- The packed value `1.0` in `f16`: bias `15`, biased exponent `15`. -/
def oneHalfPrec : FloatValue .f16 :=
  FloatValue.ofFields (sign := false) (exponent := 15#5) (mantissa := 0#10)

#guard ofEDyadic (format := .f16) (toEDyadic oneHalfPrec) = oneHalfPrec

/-- Smallest positive subnormal in `f16`: `2^(-24)`. -/
def smallestPositiveSubnormalHalf : FloatValue .f16 :=
  FloatValue.ofFields (sign := false) (exponent := 0#5) (mantissa := 1#10)

#guard ofEDyadic (format := .f16) (toEDyadic smallestPositiveSubnormalHalf) =
  smallestPositiveSubnormalHalf

/-- Largest finite normal in `f16`: biased exponent `30`, all significand bits set. -/
def largestNormalHalf : FloatValue .f16 :=
  FloatValue.ofFields (sign := false) (exponent := 30#5) (mantissa := BitVec.allOnes 10)

#guard ofEDyadic (format := .f16) (toEDyadic largestNormalHalf) = largestNormalHalf

end UnitTest.Float.OfEDyadic
