module

import Veir.Data.Float.EDyadic.Compare

meta import Veir.Data.Float.EDyadic.Compare

namespace UnitTest.Float.EDyadic.Compare

open Veir.Data.Float

#guard EDyadic.compare (.ofDyadic false (1 : Int)) (.ofDyadic false (2 : Int)) = some .lt
#guard EDyadic.compare (.ofDyadic false (2 : Int)) (.ofDyadic false (1 : Int)) = some .gt
#guard EDyadic.compare (.ofDyadic false (1 : Int)) (.ofDyadic false (1 : Int)) = some .eq
#guard EDyadic.compare (.ofDyadic false (-1 : Int)) (.zero false) = some .lt
#guard EDyadic.compare (.zero true) (.zero false) = some .eq

#guard EDyadic.compare (.infinity true) (.ofDyadic false (-1 : Int)) = some .lt
#guard EDyadic.compare (.infinity false) (.ofDyadic false (2 : Int)) = some .gt
#guard EDyadic.compare (.infinity true) (.infinity false) = some .lt
#guard EDyadic.compare (.infinity false) (.infinity false) = some .eq

#guard EDyadic.compare .nan (.zero false) = none
#guard EDyadic.compare (.infinity false) .nan = none
#guard EDyadic.compare .nan .nan = none

end UnitTest.Float.EDyadic.Compare
