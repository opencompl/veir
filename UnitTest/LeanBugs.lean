import Lean

/-!
Regression tests for upstream Lean bugs.
-/

/-- `cbv` used to generate an ill-typed proof when reducing `if True`. -/
example : (if True then 0 else 1 : Nat) = 0 := by cbv
