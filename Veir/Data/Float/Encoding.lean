module

public import Veir.Data.Float.Basic
public import Veir.Data.Float.IEEE
public import Veir.Data.Float.State

/-!
# The IEEE 754 encoding

The formats of radix 2 that follow IEEE 754 [1], and the meaning of their fields.
This file implements Section 3.4, Figure 3.1 of the IEEE-754 standard [1].
We recommend [2] for a comprehensive introduction.
[1] IEEE 754-2019, https://standards.ieee.org/ieee/754/6210/
[2] Muller, Jean-Michel, et al. Handbook of floating-point arithmetic.
    Vol. 1. Basel, Switzerland:: Birkhäuser, 2018.
-/

namespace Veir.Data.Float

public section

namespace FloatValue

variable {format : FloatFormat}

/--
A canonical NaN.
Recall that a NaN pattern is given by a maximum exponent (all-ones)
and a nonzero significand.
The IEEE-754 standard does not specify a unique NaN bit pattern,
so this constructor returns the same quiet NaN as Lean core's float model.
-/
def nan (format : FloatFormat) [format.IsIEEE] : FloatValue format :=
  ofFields false (BitVec.allOnes _) (1#_ <<< (format.mantissa - 1))

/--
A signed infinity: biased exponent all-ones with a zero
trailing significand.
-/
def infinity (format : FloatFormat) [format.IsIEEE] (sign : Bool) : FloatValue format :=
  ofFields sign (BitVec.allOnes _) 0#_

/--
A signed zero: biased exponent and trailing significand both zero.
-/
def zero (format : FloatFormat) [format.IsIEEE] (sign : Bool) : FloatValue format :=
  ofFields sign 0#_ 0#_

/--
The state of the value, as defined by the exponent and significand bits,
following the IEEE-754 interpretation (Section 3.4 of the IEEE-754 standard,
https://standards.ieee.org/ieee/754/6210/):
- biased exponent `allOnes` with non-zero significand → `.nan`
- biased exponent `allOnes` with zero significand → `.infinite`
- biased exponent `0` with zero significand → `.zero`
- biased exponent `0` with non-zero significand → `.subnormal`
- biased exponent between 1 and allOnes - 1 (inclusive) → `.normal`
-/
def state [format.IsIEEE] (value : FloatValue format) : State :=
  if value.exponent = BitVec.allOnes _ then
    if value.mantissa = 0#_ then .infinite
    else .nan
  else if value.exponent = 0#_ then
    if value.mantissa = 0#_ then .zero
    else .subnormal
  else .normal

/-- Whether the value is a NaN. -/
def isNaN [format.IsIEEE] (value : FloatValue format) : Bool :=
  value.state matches .nan

/-- Whether the value is positive or negative infinity. -/
def isInfinite [format.IsIEEE] (value : FloatValue format) : Bool :=
  value.state matches .infinite

end FloatValue

end

end Veir.Data.Float
