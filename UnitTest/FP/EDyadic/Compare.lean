module

import Veir.Data.FP.EDyadic.Compare

meta import Veir.Data.FP.EDyadic.Compare

namespace UnitTest.Fp.EDyadic.Compare

open Veir.Data.FP

#guard EDyadic.compare (.zero true) (.zero false) = some .eq

/-- Values in increasing order. -/
private def ordered : List EDyadic :=
  [.infinity true, .ofDyadic false (-1 : Int), .zero false, .ofDyadic false (1 : Int),
    .ofDyadic false (2 : Int), .infinity false]

#guard ordered.zipIdx.all fun (a, i) => ordered.zipIdx.all fun (b, j) =>
  EDyadic.compare a b = some (Ord.compare i j)

#guard (EDyadic.nan :: ordered).all fun a =>
  EDyadic.compare a .nan = none && EDyadic.compare .nan a = none

end UnitTest.Fp.EDyadic.Compare
