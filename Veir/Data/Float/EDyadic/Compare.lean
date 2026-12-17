module

public import Veir.Data.Float.EDyadic.Basic

namespace Veir.Data.Float.EDyadic

public section

/-- The value of a zero or a nonzero finite number. -/
private def finiteValue : EDyadic → Dyadic
  | .nonzeroFinite d _ => d
  | _ => 0

/--
The IEEE 754 order of two values, or `none` if either is a NaN. Negative and positive zero are
equal.
-/
def compare : EDyadic → EDyadic → Option Ordering
  | .nan, _ | _, .nan => none
  | .infinity a, .infinity b => some (if a = b then .eq else if a then .lt else .gt)
  | .infinity a, _ => some (if a then .lt else .gt)
  | _, .infinity b => some (if b then .gt else .lt)
  | a, b => some (compareOfLessAndEq a.finiteValue b.finiteValue)

private theorem compareOfLessAndEq_swap (x y : Dyadic) :
    compareOfLessAndEq y x = (compareOfLessAndEq x y).swap :=
  compareOfLessAndEq_eq_swap Dyadic.le_antisymm Dyadic.le_total Dyadic.not_le

/-- Swapping the arguments swaps the order. -/
theorem compare_swap (a b : EDyadic) : b.compare a = (a.compare b).map Ordering.swap := by
  rcases a with sa | ⟨x, _⟩ | sa | _ <;> rcases b with sb | ⟨y, _⟩ | sb | _ <;>
    (try cases sa) <;> (try cases sb) <;>
    first
    | rfl
    | exact congrArg some (compareOfLessAndEq_swap _ _)

/-- Two values are ordered exactly when each is equal to itself, which a NaN is not. -/
theorem isSome_compare (a b : EDyadic) :
    (a.compare b).isSome = (a.compare a == some .eq && b.compare b == some .eq) := by
  have h (x : Dyadic) : compareOfLessAndEq x x = .eq :=
    (compareOfLessAndEq_eq_eq Dyadic.le_refl Dyadic.not_le).mpr rfl
  cases a <;> cases b <;> simp [compare, h]

end

end Veir.Data.Float.EDyadic
