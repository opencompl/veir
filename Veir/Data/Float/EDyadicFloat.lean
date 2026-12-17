module

public import Veir.Data.Float.EDyadic.Round
public import Veir.Data.Float.OfEDyadic
public import Veir.Data.Float.ToEDyadic

namespace Veir.Data.Float

public section

/--
An `EDyadicFloat format mode` is an arbitrary-precision `EDyadic` value that is
representable in `format` — i.e. the result of
rounding under `mode`. It is the *high-precision* analogue of `FastFloat`:
where `FastFloat` re-rounds a native `Float` (and is therefore capped at double
precision internally), `EDyadicFloat` carries the **exact** dyadic value and
rounds once, so every operation is correctly rounded in any format.

The rounding mode is encoded at the type level, so binary operations need no
extra runtime argument. The pipeline is
`FloatValue → EDyadic (exact math) → round → EDyadic → FloatValue`.
-/
@[ext]
structure EDyadicFloat (format : FloatFormat) (mode : RoundingMode) where
  /-- The underlying value, guaranteed representable in `format` under `mode`. -/
  value : EDyadic
deriving DecidableEq, Inhabited

namespace EDyadicFloat

/-- Round an arbitrary `EDyadic` into an `EDyadicFloat format mode`. -/
def ofEDyadic {format : FloatFormat} {mode : RoundingMode} (x : EDyadic) :
    EDyadicFloat format mode :=
  ⟨EDyadic.round mode format.exponent format.mantissa x⟩

/-- Interpret a `FloatValue format` as an `EDyadicFloat format mode`. The value
is already representable, so no rounding is needed. -/
def ofFloatValue {format : FloatFormat} {mode : RoundingMode} (h : format.IsIEEE)
    (x : FloatValue format) : EDyadicFloat format mode :=
  ⟨x.toEDyadic h⟩

/-- Encode an `EDyadicFloat format mode` as a `FloatValue format`. -/
def toFloatValue {format : FloatFormat} {mode : RoundingMode} (h : format.IsIEEE)
    (x : EDyadicFloat format mode) : FloatValue format :=
  .ofEDyadic h x.value

end EDyadicFloat

end -- public section

end Veir.Data.Float
