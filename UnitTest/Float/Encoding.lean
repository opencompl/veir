module

import Veir.Data.Float.Encoding

meta import Veir.Data.Float.Encoding
meta import Veir.Data.Float.OfFloat

namespace UnitTest.Float.Encoding

open Veir.Data.Float
open Veir.Data.Float.FloatValue (ofFloat)

#guard (ofFloat (0.0 / 0.0)).isNaN
#guard !(ofFloat (1.0 / 0.0)).isNaN
#guard (ofFloat (-1.0 / 0.0)).isInfinite
#guard !(ofFloat (0.0 / 0.0)).isInfinite
#guard !(ofFloat 1.0).isInfinite

end UnitTest.Float.Encoding
