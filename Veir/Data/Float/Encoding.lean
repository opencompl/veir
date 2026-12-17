module

public import Veir.Data.Float.Basic
public import Veir.Data.FP.State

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

open Veir.Data.FP (State)

/--
A format with the IEEE 754 encoding: the leading bit of the significand is implied, there are
infinities, NaNs and a negative zero, and the exponent has the IEEE bias.
-/
@[expose]
def FloatFormat.IsIEEE (format : FloatFormat) : Prop :=
  0 < format.mantissa ∧ 2 ≤ format.exponent ∧ format.explicitLeadingBit = false ∧
    format.hasInf = true ∧ format.hasNaN = true ∧ format.hasNegZero = true ∧
    format.bias = 2 ^ (format.exponent - 1) - 1

instance (format : FloatFormat) : Decidable format.IsIEEE := by
  unfold FloatFormat.IsIEEE
  infer_instance

namespace FloatFormat

theorem isIEEE_f32 : FloatFormat.f32.IsIEEE := by decide

theorem isIEEE_f64 : FloatFormat.f64.IsIEEE := by decide

end FloatFormat

namespace FloatValue

variable {format : FloatFormat}

/-- The value with the given sign bit, biased exponent and mantissa. -/
def ofFields (sign : Bool) (exponent : BitVec format.exponent)
    (mantissa : BitVec format.mantissa) : FloatValue format :=
  .ofBits (BitVec.ofBool sign ++ exponent ++ mantissa)

/--
A canonical NaN.
Recall that a NaN pattern is given by a maximum exponent (all-ones)
and a nonzero significand.
The IEEE-754 standard does not specify a unique NaN bit pattern,
so this constructor returns the quiet NaN that RISC-V instructions produce.
-/
def mkNaN (_h : format.IsIEEE) : FloatValue format :=
  ofFields false (BitVec.allOnes _) (1#_ <<< (format.mantissa - 1))

/--
A signed infinity: biased exponent all-ones with a zero
trailing significand.
-/
def mkInfinity (_h : format.IsIEEE) (sign : Bool) : FloatValue format :=
  ofFields sign (BitVec.allOnes _) 0#_

/--
A signed zero: biased exponent and trailing significand both zero.
-/
def mkZero (_h : format.IsIEEE) (sign : Bool) : FloatValue format :=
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
def state (_h : format.IsIEEE) (value : FloatValue format) : State :=
  if value.exponent = BitVec.allOnes _ then
    if value.mantissa = 0#_ then .infinite
    else .nan
  else if value.exponent = 0#_ then
    if value.mantissa = 0#_ then .zero
    else .subnormal
  else .normal

end FloatValue

end

end Veir.Data.Float
