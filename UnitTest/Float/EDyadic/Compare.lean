module

import Veir.Data.Float.EDyadic.Compare

meta import Veir.Data.Float.EDyadic.Compare

namespace UnitTest.Float.EDyadic.Compare

open Veir.Data.Float

#guard EDyadic.compare (.zero true) (.zero false) = some .eq

/-- Values in increasing order. -/
private def ordered : List EDyadic :=
  [.infinity true, .ofDyadic false (-1 : Int), .zero false, .ofDyadic false (1 : Int),
    .ofDyadic false (2 : Int), .infinity false]

#guard ordered.zipIdx.all fun (a, i) => ordered.zipIdx.all fun (b, j) =>
  EDyadic.compare a b = some (Ord.compare i j)

#guard (EDyadic.nan :: ordered).all fun a =>
  EDyadic.compare a .nan = none && EDyadic.compare .nan a = none

end UnitTest.Float.EDyadic.Compare
