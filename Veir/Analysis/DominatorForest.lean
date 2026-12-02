module

public import Veir.ForLean

namespace Veir.DominanceAnalysis

public section

/-- Dense CHK parent indices. `n` is the sentinel for an uninitialized node.
The erased closure invariant makes following initialized parents safe. -/
structure DominatorForest (n : Nat) where
  parents : Vector Nat n
  closed : ∀ (i : Fin n) (hi : parents[i.val] < n),
    parents[parents[i.val]]'hi < n

namespace DominatorForest

variable {n : Nat}

/-- A dense node index with an erased certificate that its parent is initialized. -/
abbrev Known (forest : DominatorForest n) := {i : Fin n // forest.parents[i.val] < n}

/-- Initially the entry is its own parent; all other nodes have the sentinel parent. -/
def start (n : Nat) (hn : 0 < n) : DominatorForest n where
  parents := Vector.ofFn fun i => if i.val = 0 then 0 else n
  closed := by
    intro i hi
    simp only [Vector.getElem_ofFn] at hi ⊢
    by_cases h : i.val = 0
    · simp [h, hn]
    · simp [h] at hi

/-- Test the CHK initialization sentinel, returning erased evidence for parent chasing.
This inspects only dense analysis indices, not IR allocation. -/
def initialized? (forest : DominatorForest n) (i : Fin n) : Option forest.Known :=
  if h : forest.parents[i.val] < n then some ⟨i, h⟩ else none

/-- Following an initialized parent remains within the initialized forest. -/
def parent (forest : DominatorForest n) (i : forest.Known) : forest.Known :=
  ⟨⟨forest.parents[i.val.val], i.property⟩, forest.closed i.val i.property⟩

/-- Setting a node's parent to an initialized node preserves closure. -/
def set (forest : DominatorForest n) (node : Fin n) (parent : forest.Known) : DominatorForest n where
  parents := forest.parents.set node.val parent.val.val
  closed := by
    intro i hi
    simp only [Vector.getElem_set] at hi ⊢
    by_cases hnode : node.val = i.val
    · simp only [hnode, ↓reduceIte] at hi ⊢
      split
      · exact parent.val.isLt
      · exact parent.property
    · simp only [hnode, ↓reduceIte] at hi ⊢
      have hp := forest.closed i hi
      split
      · exact parent.val.isLt
      · exact hp

/-- The nearest common initialized ancestor in reverse-postorder numbering. -/
def intersect (forest : DominatorForest n) (first second : forest.Known) : forest.Known := Id.run do
  let mut finger1 := first
  let mut finger2 := second
  while finger1.val != finger2.val do
    while finger1.val > finger2.val do
      finger1 := forest.parent finger1
    while finger2.val > finger1.val do
      finger2 := forest.parent finger2
  return finger1

end DominatorForest
end
end Veir.DominanceAnalysis
