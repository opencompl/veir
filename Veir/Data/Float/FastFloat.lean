module

public import Veir.Data.Float.EDyadic.Round
public import Veir.Data.Float.OfEDyadic
public import Veir.Data.Float.OfFloat
public import Veir.Data.Float.ToEDyadic

namespace Veir.Data.Float

public section

/--
A `FastFloat format mode` is a Lean `Float` (IEEE-754 double) whose value
has been rounded to the precision of `format`
under the given IEEE-754 rounding `mode`.

The rounding mode is encoded at the type level so that arithmetic
operations can use it without requiring it as an extra runtime argument:
`add`, `sub`, `mul`, `div` all delegate to native `Float` arithmetic
and then re-round the result to the precision of `format` via
`Dyadic.round` under `mode`.

To switch the rounding mode of an existing value, use
`FastFloat.setRoundingMode`.
-/
@[ext]
structure FastFloat (format : FloatFormat) [format.IsIEEE] (mode : RoundingMode) where
  /-- The underlying double, normalized to the precision of `format` under `mode`. -/
  value : Float
deriving Inhabited

namespace FastFloat

/--
Round a Lean `Float` to the precision of `format` and back to `Float`,
using rounding `mode`.
The trip is `Float → EDyadic → (rounded) EDyadic → Float`,
applying `EDyadic.round mode` for each format change.
-/
def roundFloat (mode : RoundingMode) (format : FloatFormat) [format.IsIEEE] (f : Float) : Float :=
  let value : EDyadic := (FloatValue.ofFloat f).toEDyadic
  let target : EDyadic := value.round mode format
  let back : EDyadic := target.round mode .f64
  FloatValue.toFloat (FloatValue.ofEDyadic back)

variable {format : FloatFormat} [format.IsIEEE] {mode : RoundingMode}

/-- Lift a `Float` to a `FastFloat format mode`, rounding to target precision. -/
def ofFloat (f : Float) : FastFloat format mode :=
  ⟨roundFloat mode format f⟩

/--
Lift a `Float32` to a `FastFloat format mode`. The single-precision value
is widened to a `Float` and then rounded to the precision of `format`.
-/
def ofFloat32 (f : Float32) : FastFloat format mode :=
  ⟨roundFloat mode format f.toFloat⟩

/-- Extract the underlying `Float`. -/
def toFloat (x : FastFloat format mode) : Float :=
  x.value

/--
Re-tag a `FastFloat` with a different rounding mode. The underlying
`Float` value is unchanged; subsequent arithmetic on the result will use
the new mode when re-rounding.
-/
def setRoundingMode (newMode : RoundingMode) (x : FastFloat format mode) :
    FastFloat format newMode :=
  ⟨x.value⟩

/-- Add two `FastFloat format mode` values, rounding the result to `format` under `mode`. -/
def add (a b : FastFloat format mode) : FastFloat format mode :=
  ⟨roundFloat mode format (a.value + b.value)⟩

/-- Subtract two `FastFloat format mode` values, rounding the result to `format` under `mode`. -/
def sub (a b : FastFloat format mode) : FastFloat format mode :=
  ⟨roundFloat mode format (a.value - b.value)⟩

/-- Multiply two `FastFloat format mode` values, rounding the result to `format` under `mode`. -/
def mul (a b : FastFloat format mode) : FastFloat format mode :=
  ⟨roundFloat mode format (a.value * b.value)⟩

/-- Divide two `FastFloat format mode` values, rounding the result to `format` under `mode`. -/
def div (a b : FastFloat format mode) : FastFloat format mode :=
  ⟨roundFloat mode format (a.value / b.value)⟩

instance : Add (FastFloat format mode) := ⟨add⟩
instance : Sub (FastFloat format mode) := ⟨sub⟩
instance : Mul (FastFloat format mode) := ⟨mul⟩
instance : Div (FastFloat format mode) := ⟨div⟩

end FastFloat

end

end Veir.Data.Float
