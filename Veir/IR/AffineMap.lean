module
public import Veir.IR.AffineExpr

namespace Veir

public section

structure AffineMap where
  numDims : Nat
  numSymbols: Nat
  results : Array AffineExpr
deriving Inhabited, Repr, Hashable, DecidableEq

def AffineMap.toString(map: AffineMap) : String :=
  let dims := String.intercalate ", " ((List.range map.numDims).map fun i => s!"d{i}")
  let symbols := String.intercalate ", " ((List.range map.numSymbols).map fun i => s!"s{i}")
  let symbolList := if map.numSymbols == 0 then "" else s!"[{symbols}]"
  let results := String.intercalate ", " (map.results.toList.map fun expr => expr.toString)
  s!"affine_map<({dims}){symbolList} -> ({results})>"
end
