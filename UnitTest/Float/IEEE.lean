module

import Veir.Data.Float.IEEE

meta import Veir.Data.Float.IEEE

namespace UnitTest.Float.IEEE

open Veir.Data.Float
open Veir.Data.Float.IEEE (maxBiasedExponent)

/-! ## `maxBiasedExponent` -/

-- Single precision: `maxBiasedExponent .f32 = 2^8 - 2 = 254`.
#guard maxBiasedExponent .f32 = 254
-- Double precision: `maxBiasedExponent .f64 = 2^11 - 2 = 2046`.
#guard maxBiasedExponent .f64 = 2046

end UnitTest.Float.IEEE
