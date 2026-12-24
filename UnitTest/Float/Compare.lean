module

import Veir.Data.Float.Compare

meta import Veir.Data.Float.Compare
meta import Veir.Data.Float.OfFloat

namespace UnitTest.Float.Compare

open Veir.Data.Float
open Veir.Data.Float.FloatValue (ofFloat)

#guard (ofFloat 1.0).compare (ofFloat 2.0) = some .lt
#guard (ofFloat 2.0).compare (ofFloat 1.0) = some .gt
#guard (ofFloat (-0.0)).compare (ofFloat 0.0) = some .eq
-- `5e-324` is the smallest subnormal.
#guard (ofFloat 0.0).compare (ofFloat 5e-324) = some .lt
#guard (ofFloat (-1.0 / 0.0)).compare (ofFloat (-1.0)) = some .lt
#guard (ofFloat (1.0 / 0.0)).compare (ofFloat (1.0 / 0.0)) = some .eq
#guard (ofFloat (0.0 / 0.0)).compare (ofFloat 1.0) = none
#guard (ofFloat (0.0 / 0.0)).compare (ofFloat (0.0 / 0.0)) = none

end UnitTest.Float.Compare
