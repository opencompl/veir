module

public meta import Veir.Meta.Tactic.BVDecide
public import Veir.Data.Float.Encoding
import all Veir.Data.Float.Basic
import all Veir.Data.Float.Encoding

/-!
# Bitblasting floating point values

Lemmas that let `veir_bv_decide` reason about the bits of `f32` and `f64` values.
-/

namespace Veir.Data.Float

public section

/-! ## The widths of `f32` and `f64` as literals, which is what `bv_decide` needs -/

namespace FloatFormat

@[veir_bv_normalize] theorem bitwidth_f32 : f32.bitwidth = 32 := rfl
@[veir_bv_normalize] theorem exponent_f32 : f32.exponent = 8 := rfl
@[veir_bv_normalize] theorem mantissa_f32 : f32.mantissa = 23 := rfl

@[veir_bv_normalize] theorem bitwidth_f64 : f64.bitwidth = 64 := rfl
@[veir_bv_normalize] theorem exponent_f64 : f64.exponent = 11 := rfl
@[veir_bv_normalize] theorem mantissa_f64 : f64.mantissa = 52 := rfl

end FloatFormat

namespace FloatValue

variable {format : FloatFormat}

/-- `toBits` at the width `bv_decide` needs. -/
def toBits32 (value : FloatValue .f32) : BitVec 32 := value.toBits

/-- `toBits` at the width `bv_decide` needs. -/
def toBits64 (value : FloatValue .f64) : BitVec 64 := value.toBits

@[veir_bv_normalize]
theorem toBits_eq_toBits32 (value : FloatValue .f32) : value.toBits = value.toBits32 := by rfl

@[veir_bv_normalize]
theorem toBits_eq_toBits64 (value : FloatValue .f64) : value.toBits = value.toBits64 := by rfl

@[veir_bv_normalize]
theorem toBits32_ofBits (bits : BitVec 32) : toBits32 (.ofBits bits) = bits := by rfl

@[veir_bv_normalize]
theorem toBits64_ofBits (bits : BitVec 64) : toBits64 (.ofBits bits) = bits := by rfl

@[veir_bv_normalize]
theorem toBits32_ofFields (sign : Bool) (exponent : BitVec 8) (mantissa : BitVec 23) :
    toBits32 (ofFields sign exponent mantissa) = BitVec.ofBool sign ++ exponent ++ mantissa := by
  rfl

@[veir_bv_normalize]
theorem toBits64_ofFields (sign : Bool) (exponent : BitVec 11) (mantissa : BitVec 52) :
    toBits64 (ofFields sign exponent mantissa) = BitVec.ofBool sign ++ exponent ++ mantissa := by
  rfl

/-! ## The fields as operations on the bits -/

@[veir_bv_normalize]
theorem eq_iff_toBits_eq {x y : FloatValue format} : x = y ↔ x.toBits = y.toBits := by
  cases x; cases y; simp

@[veir_bv_normalize]
theorem sign_eq (value : FloatValue format) :
    value.sign = value.toBits.getLsbD (format.exponent + format.mantissa) := by rfl

@[veir_bv_normalize]
theorem exponent_eq (value : FloatValue format) :
    value.exponent = (value.toBits >>> format.mantissa).setWidth format.exponent := by rfl

@[veir_bv_normalize]
theorem mantissa_eq (value : FloatValue format) :
    value.mantissa = value.toBits.setWidth format.mantissa := by rfl

@[veir_bv_normalize]
theorem state_eq (h : format.IsIEEE) (value : FloatValue format) :
    value.state h =
      if value.exponent = BitVec.allOnes _ then
        if value.mantissa = 0#_ then .infinite else .nan
      else if value.exponent = 0#_ then
        if value.mantissa = 0#_ then .zero else .subnormal
      else .normal := by rfl

end FloatValue

end

end Veir.Data.Float
