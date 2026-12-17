import Veir.Data.Float.Bitblast

open Veir.Data.Float

/-! # Bitblasting `f32` and `f64` values with `veir_bv_decide` -/

/-! ## A value is determined by its fields -/

example (x y : FloatValue .f32) :
    x.sign = y.sign → x.exponent = y.exponent → x.mantissa = y.mantissa → x = y := by
  veir_bv_decide

example (x y : FloatValue .f64) :
    x.sign = y.sign → x.exponent = y.exponent → x.mantissa = y.mantissa → x = y := by
  veir_bv_decide

example (x : FloatValue .f32) : .ofFields x.sign x.exponent x.mantissa = x := by
  veir_bv_decide

example (x : FloatValue .f64) : .ofFields x.sign x.exponent x.mantissa = x := by
  veir_bv_decide

/-! ## Flipping the top bit changes only the sign -/

example (x y : FloatValue .f32) : y = .ofBits (x.toBits ^^^ 0x80000000#_) →
    y.sign = !x.sign ∧ y.exponent = x.exponent ∧ y.mantissa = x.mantissa := by
  veir_bv_decide

example (x y : FloatValue .f64) : y = .ofBits (x.toBits ^^^ 0x8000000000000000#_) →
    y.sign = !x.sign ∧ y.exponent = x.exponent ∧ y.mantissa = x.mantissa := by
  veir_bv_decide

/-! ## The state of a value -/

example (x : FloatValue .f32) :
    x.state FloatFormat.isIEEE_f32 = .zero ↔ x = .ofBits 0#_ ∨ x = .ofBits 0x80000000#_ := by
  veir_bv_decide

example (x : FloatValue .f64) :
    x.state FloatFormat.isIEEE_f64 = .nan ↔ x.exponent = 0x7ff#_ ∧ x.mantissa ≠ 0#_ := by
  veir_bv_decide
