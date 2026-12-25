module

public import Veir.Data.Float.Basic
public import Veir.Data.Float.Compare
public import Veir.Data.Float.OfInt
public import Veir.Data.LLVM.Int.Basic
public import Veir.Data.LLVM.FloatPred

namespace Veir.Data.LLVM

public section

/--
An LLVM floating point value of format `format`: either a bit pattern or a poison value
indicating delayed undefined behavior.
-/
inductive Float (format : Data.Float.FloatFormat) where
/-- A floating point value, stored as its bit pattern. -/
| val : Data.Float.FloatValue format → Float format
/-- A poison value indicating delayed undefined behavior. -/
| poison : Float format
deriving DecidableEq, Inhabited

namespace Float

variable {format : Data.Float.FloatFormat}

instance : ToString (Float format) where
  toString
    | .val v => toString v
    | .poison => "poison"

/-!
  ## Refinement
-/

/--
`f'` refines `f` if its behaviours are a subset of the behaviours allowed by `f`: any value
refines poison, and a value is refined only by itself.
-/
def isRefinedBy (f f' : Float format) : Prop :=
  match f, f' with
  | .val v, .val v' => v = v'
  | .val _, .poison => False
  | .poison, _ => True

@[inherit_doc] infix:50 " ⊒ " => LLVM.Float.isRefinedBy

@[simp, grind .]
theorem isRefinedBy_refl (f : Float format) : f ⊒ f := by
  grind [isRefinedBy, cases Float]

theorem isRefinedBy_trans {f g k : Float format} (h₁ : f ⊒ g) (h₂ : g ⊒ k) : f ⊒ k := by
  grind [isRefinedBy, cases Float]

/-- Two floats that refine each other are equal. -/
theorem isRefinedBy_antisymm {f g : Float format} (h₁ : f ⊒ g) (h₂ : g ⊒ f) : f = g := by
  grind [isRefinedBy, cases Float]

/-- Poison is refined by any value. -/
@[simp, grind .]
theorem poison_isRefinedBy (f : Float format) : poison ⊒ f := by
  simp [isRefinedBy]

/--
The greatest lower bound of two floats under refinement: the least defined value both refine to,
or `none` if both are values with different bit patterns.
-/
def glb? (f g : Float format) : Option (Float format) :=
  match f, g with
  | .poison, g => some g
  | f, .poison => some f
  | .val a, .val b => if a = b then some (.val a) else none

/-- `glb?` is a lower bound: what it returns refines both floats. -/
theorem glb?_isRefinedBy {f g m : Float format} (h : f.glb? g = some m) : f ⊒ m ∧ g ⊒ m := by
  grind [glb?, cases Float]

/-- `glb?` is the greatest lower bound: every float that refines both refines what it returns. -/
theorem glb?_greatest {f g e : Float format} (hf : f ⊒ e) (hg : g ⊒ e) :
    ∃ m, f.glb? g = some m ∧ m ⊒ e := by
  grind [glb?, isRefinedBy, cases Float]

/-!
  ## Conversions and comparisons
-/

/-- `sitofp`: the signed integer `x`, rounded to the nearest value of `format`, ties to even. -/
def sitofp {w : Nat} [format.IsIEEE] (x : Int w) : Float format := Id.run do
  let .val x := x | .poison
  .val (.ofInt .RNE x.toInt)

/--
`uitofp`: the unsigned integer `x`, rounded to the nearest value of `format`, ties to even. With
`nneg`, a negative `x` is poison.
-/
def uitofp {w : Nat} [format.IsIEEE] (x : Int w) (nneg : Bool) : Float format := Id.run do
  let .val x := x | .poison
  if nneg && x.msb then .poison else .val (.ofInt .RNE x.toNat)

/--
`fcmp`: whether `p` holds for `x` and `y`. With `nnan`, a NaN operand makes the result poison;
with `ninf`, an infinite one does.
-/
def fcmp [format.IsIEEE] (x y : Float format) (p : FloatPred) (nnan ninf : Bool) : Int 1 :=
    Id.run do
  let .val x := x | .poison
  let .val y := y | .poison
  if nnan && (x.isNaN || y.isNaN) || ninf && (x.isInfinite || y.isInfinite) then .poison
  else .val (BitVec.ofBool (p.eval (x.compare y)))

end Float
end
end Veir.Data.LLVM
