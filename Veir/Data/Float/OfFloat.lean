module

public import Veir.Data.Float.Basic

namespace Veir.Data.Float.FloatValue

public section

/-- Convert a Lean double (`Float`) to a `FloatValue` with the same bits. -/
def ofFloat (f : Float) : FloatValue .f64 :=
  .ofBits f.toBits.toBitVec

/-- Convert a `FloatValue` back to a Lean double (`Float`). -/
def toFloat (value : FloatValue .f64) : Float :=
  Float.ofBits (UInt64.ofBitVec value.toBits)

/-- Convert a Lean single-precision float (`Float32`) to a `FloatValue` with the same bits. -/
def ofFloat32 (f : Float32) : FloatValue .f32 :=
  .ofBits f.toBits.toBitVec

/-- Convert a `FloatValue` back to a Lean single-precision float (`Float32`). -/
def toFloat32 (value : FloatValue .f32) : Float32 :=
  Float32.ofBits (UInt32.ofBitVec value.toBits)

end -- public section
end Veir.Data.Float.FloatValue
