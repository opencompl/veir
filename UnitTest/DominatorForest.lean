import Veir.Analysis.DominatorForest

open Veir.DominanceAnalysis

/-- Exercise initialization, reparenting, closure, and both directions of intersection
across different dense index spaces. -/
private def checkForest (n : Nat) (hn : 3 < n) : Bool := Id.run do
  let forest := DominatorForest.start n (by omega)
  if (forest.initialized? ⟨1, by omega⟩).isSome then return false
  let some root := forest.initialized? ⟨0, by omega⟩ | return false
  let forest := forest.set ⟨1, by omega⟩ root
  let some one := forest.initialized? ⟨1, by omega⟩ | return false
  let forest := forest.set ⟨2, by omega⟩ one
  let some root := forest.initialized? ⟨0, by omega⟩ | return false
  let forest := forest.set ⟨3, by omega⟩ root
  let some one := forest.initialized? ⟨1, by omega⟩ | return false
  let some two := forest.initialized? ⟨2, by omega⟩ | return false
  let some three := forest.initialized? ⟨3, by omega⟩ | return false
  if (forest.intersect one two).val.val != 1 then return false
  if (forest.intersect two one).val.val != 1 then return false
  if (forest.intersect two three).val.val != 0 then return false
  if (forest.intersect three two).val.val != 0 then return false
  if (forest.parent (forest.parent two)).val.val != 0 then return false
  let some root := forest.initialized? ⟨0, by omega⟩ | return false
  let forest := forest.set ⟨2, by omega⟩ root
  let some two := forest.initialized? ⟨2, by omega⟩ | return false
  let some one := forest.initialized? ⟨1, by omega⟩ | return false
  return (forest.intersect two one).val.val == 0

#guard checkForest 4 (by omega)
#guard checkForest 4096 (by omega)
