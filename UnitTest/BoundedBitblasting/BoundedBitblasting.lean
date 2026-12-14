import Veir.Meta.Tactic.PBVDecide

/-- Commutativity of addition -/
example (w : Nat) (x y : BitVec w) (hw : w ≤ 4) :
    x + y = y + x := by
  pbv_decide 4

/-- Commutativity of addition with definitionally-not-syntactically equal widths -/
example (w : Nat) (x : BitVec (w + 0)) (y : BitVec w) (hw : w ≤ 4) :
    x + y = y + x := by
  pbv_decide 4

/-- Add commutes with unrelated Nat hypothesis -/
example (w : Nat) (x y : BitVec w) (hw : w ≤ 4) (h : x.toNat < 3) :
    x + y = y + x := by
  pbv_decide 4

/-- Commutativity of addition for three variables -/
example (w : Nat) (x y z : BitVec w) (hw : w ≤ 4) :
    x + y + z = y + x + z := by
  pbv_decide 4

/-- Appending and adding -/
example (w : Nat) (a b : BitVec w) (hw : w ≤ 8) :
    (a ++ b) + (b ++ a) = (a ++ a) + (b ++ b) := by
  pbv_decide 8

/-- Extending, adding and truncating is the same as adding -/
example {w t v : Nat} (a b : BitVec w) (exta extb : BitVec v) (hqw : w ≤ t) (hv : t = v + w)
    (bound : t ≤ 32) :
    a + b = ((exta ++ a) + (extb ++ b)).setWidth w := by
  pbv_decide 16

/-- Zero extending a zero extension (≤, <) -/
example (p q r : Nat) (x : BitVec p) (hr : r ≤ 8) (hqr : q < r) (hpq : p ≤ q) :
    (x.zeroExtend q).zeroExtend r = x.zeroExtend r := by
  pbv_decide 8

/-- Zero extending a zero extension (≥, >) -/
example (p q r : Nat) (x : BitVec p) (hr : r ≤ 8) (hqr : r > q) (hpq : q ≥ p) :
    (x.zeroExtend q).zeroExtend r = x.zeroExtend r := by
  pbv_decide 8

/-- Double zero extending with conjunction condition -/
example (p q r : Nat) (x : BitVec p) (hr : r ≤ 8) (h : q < r ∧ p < q) :
    (x.zeroExtend q).zeroExtend r = x.zeroExtend r := by
  pbv_decide 8

/-- Double zero extending with composite width -/
example (p q : Nat) (x : BitVec p) (hq : q ≤ 8) (hqp : q > p) :
    (x.zeroExtend q).zeroExtend (q + q) = x.zeroExtend (q + q) := by
  pbv_decide 8

/-- Sign extending a sign extension -/
example (p q r : Nat) (x : BitVec p) (hr : r ≤ 8) (hqr : q ≤ r) (hpq : p ≤ q) :
    (x.signExtend q).signExtend r = x.signExtend r := by
  pbv_decide 8

/-- Sign extending a zero extension -/
example (p q r : Nat) (x : BitVec p) (hr : r ≤ 8) (hqr : q < r) (hpq : p < q) :
    (x.zeroExtend q).signExtend r = x.zeroExtend r := by
  pbv_decide 8

/-- Resizing preserves the msb iff the width is unchanged -/
example (p w : Nat) (x : BitVec p) (hp : p ≤ 8) (hwp : w = p) :
    (x.setWidth w).msb = x.msb := by
  pbv_decide 8

/-- A goal width defined by a sum only mentioned in a hypothesis (`=`) -/
example (w v t : Nat) (x : BitVec w) (hw : w ≤ 4) (hv : v ≤ 4) (ht : t = w + v) :
    (x.zeroExtend t).setWidth w = x := by
  pbv_decide 4

/-- Nested sum in a hypothesis requires a blast width of three times the bound -/
example (u v w t : Nat) (x : BitVec w) (hu : u ≤ 4) (hv : v ≤ 4) (hw : w ≤ 4)
    (ht : t = u + v + w) :
    (x.zeroExtend t).setWidth w = x := by
  pbv_decide 4

/-- Sum in a hypothesis larger than any sum in the goal -/
example (w v : Nat) (a b : BitVec w) (hw : w ≤ 4) (hv : v ≤ 4) (h : w + w ≤ w + w + v) :
    (a ++ b) + (b ++ a) = (a ++ a) + (b ++ b) := by
  pbv_decide 4

/-- Sums in a hypothesis under a conjunction contribute to the blast width -/
example (w v : Nat) (x y : BitVec w) (hw : w ≤ 4) (hv : v ≤ 4) (h : w ≤ w + v ∧ v ≤ w + v) :
    x + y = y + x := by
  pbv_decide 4

/-- Sums in a hypothesis using `≥` contribute to the blast width -/
example (w v : Nat) (x y : BitVec w) (hw : w ≤ 4) (hv : v ≤ 4) (h : w + v ≥ v) :
    x + y = y + x := by
  pbv_decide 4

/-- Sums on both sides of a `<` hypothesis contribute to the blast width -/
example (w v : Nat) (x y : BitVec w) (hw : w ≤ 4) (hv : v ≤ 4) (h : w + w < w + v) :
    x + y = y + x := by
  pbv_decide 4

/-- Appending to a bitvector of literal width -/
example (w : Nat) (x : BitVec w) (hw : w ≤ 10) :
    0#4 ++ x = x.zeroExtend (4 + w) := by
  pbv_decide 10

/-- Zero-extending by a literal amount preserves the value -/
example (w : Nat) (x : BitVec w) (hw : w ≤ 8) :
    (x.zeroExtend (w + 2)).setWidth w = x := by
  pbv_decide 8

/-- A hypothesis containing a literal above the blast width -/
example (w : Nat) (x y : BitVec w) (hw : w ≤ 4) (h : w < 9) :
    x + y = y + x := by
  pbv_decide 4

/-- Appending a literal-width bitvector as the low part -/
example (w : Nat) (x : BitVec w) (hw : w ≤ 4) :
    x ++ 0#2 = (x ++ 0#1) ++ 0#1 := by
  pbv_decide 4

/-- Equality at a literal width -/
example (w : Nat) (x : BitVec w) (hw : w ≤ 4) :
    (x ++ 0#2).setWidth 2 = 0#2 := by
  pbv_decide 4

/-- Extending to definitionally equal width using cast -/
example {w v : Nat} (x : BitVec w) (hw : w ≤ 4) (hv : v ≤ 4) :
    x.zeroExtend (w + v) = (0#v ++ x).cast (by grind) := by
  pbv_decide 4

/-- Casting from a width only equal under a hypothesis -/
example {w : Nat} (x : BitVec (w - 1 + 1)) (y : BitVec w) (h0 : 0 < w) (hw : w ≤ 4) :
    x.cast (by omega) + y = y + x.cast (by omega) := by
  pbv_decide 4

/-- Subtraction of two width variables -/
example {v w : Nat} (x : BitVec (w - v)) (hvw : v ≤ w) (hw : w ≤ 4) :
    (x.zeroExtend w).setWidth (w - v) = x := by
  pbv_decide 4

/-- Subtraction in a precondition relating two widths -/
example {v w : Nat} (x : BitVec v) (h : v = w - 2) (h2 : 2 ≤ w) (hw : w ≤ 4) :
    x.zeroExtend w = (x.zeroExtend (v + 2)).cast (by omega) := by
  pbv_decide 4

/-- Adding zero is identity with width subtraction by literal -/
example {w : Nat} (x : BitVec (w - 8)) (hw : w ≤ 4) :
    x + 0 = x := by
  pbv_decide 4

/-- Adding zero is identity with width subtraction of variables -/
example {u v w : Nat} (x : BitVec (w - (u + v))) (_hu : u ≤ 4) (_hv : v ≤ 4) (hw : w ≤ 4) :
    x + 0 = x := by
  pbv_decide 4

/-- Nested casts with different equality proofs -/
example {w v u : Nat} (x : BitVec w) (h1 : w = v) (h2 : w = u) (h3 : v = u) (hw : w ≤ 4) :
    (x.cast h1).cast h3 = x.cast h2 := by
  pbv_decide 4

/-- A variable of literal width above the bound -/
example (w : Nat) (x y : BitVec w) (a b : BitVec 4) (hw : w ≤ 2) :
    x + y = y + x ∧ a + b = b + a := by
  pbv_decide 2

/-- A conjunction with a literal above the blast width -/
example (w : Nat) (x y : BitVec w) (h : w ≤ 4 ∧ w < 9) :
    x + y = y + x := by
  pbv_decide 4

/-- A variable whose width is a raw `nat_lit` -/
example (w : Nat) (x y : BitVec w) (a b : BitVec (nat_lit 4)) (hw : w ≤ 4) :
    x + y = y + x ∧ a + b = b + a := by
  pbv_decide 4

/-- A variable of width zero -/
example (w : Nat) (x : BitVec w) (z : BitVec 0) (hw : w ≤ 4) :
    x ++ z = x ++ 0#0 := by
  pbv_decide 4

/-- The same literal as a variable width and in a hypothesis -/
example (w : Nat) (x : BitVec w) (a : BitVec 4) (hw : w ≤ 4) :
    (a ++ x).setWidth w = x := by
  pbv_decide 4

/-- Sign extension to a literal width below the blast width -/
example (w : Nat) (x : BitVec w) (hw : w ≤ 2) :
    (x.signExtend 3).setWidth w = x := by
  pbv_decide 4

/-- A sum with a literal on the larger side of a hypothesis -/
example (w : Nat) (x y : BitVec w) (hw : w ≤ 4) (h : 1 ≤ w + 2) :
    x + y = y + x := by
  pbv_decide 4

/-- A variable whose width is a sum with a literal -/
example (w : Nat) (x y : BitVec (w + 2)) (hw : w ≤ 4) :
    x + y = y + x := by
  pbv_decide 6 -- Need to extend the bound to account for the w + 2

/-- Sign extension to a literal width equal to the blast width -/
example (w : Nat) (x : BitVec w) (hw : w ≤ 2) :
    (x.signExtend 4).setWidth w = x := by
  pbv_decide 4

/-- Adding zero is identity -/
example (w : Nat) (x : BitVec w) (hw : w ≤ 2) :
    x + 0 = x := by
  pbv_decide 4

/-- Adding a constant commutes -/
example (w : Nat) (x : BitVec w) (hw : w ≤ 2) :
    x + 1 = 1 + x := by
  pbv_decide 4

/-- Adding a variable which is zero in the hypothesis is zero -/
example (w : Nat) (x y : BitVec w) (hy : y = 0) (hw : w ≤ 2) :
    x + y = x := by
  pbv_decide 4

/-- A `Nat` constant defined in the hypothesis -/
example (w n : Nat) (x : BitVec w) (hn : n = 0) (hw : w ≤ 4) :
    x + BitVec.ofNat w n = x := by
  pbv_decide 4

/-- A hypothesis links the goal to a variable that is not in the goal -/
example (w : Nat) (x z : BitVec w) (hz : z = 0) (hxz : x = z) (hw : w ≤ 4) :
    x + 1 = 1 := by
  pbv_decide 4

/-- A chain of hypotheses through two variables that are not in the goal -/
example (w : Nat) (x y z : BitVec w) (hz : z = 1) (hyz : y = z) (hxy : x = y + 1) (hw : w ≤ 4) :
    x = 2 := by
  pbv_decide 4

/-- A variable only in a hypothesis, at a width that is not in the goal -/
example (w v : Nat) (x : BitVec w) (z : BitVec v) (hz : z = 0) (hxz : x = z.setWidth w)
    (hw : w ≤ 4) (hv : v ≤ 4) :
    x + 1 = 1 := by
  pbv_decide 4

/-- Multiplying commutes -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x * y = y * x := by
  pbv_decide 4

/-- Multiplying by one is identity -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x * 1 = x := by
  pbv_decide 4

/-- Subtracting self equals 0 -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x - x = 0 := by
  pbv_decide 4

/-- Multiplication distributes over addition -/
example {w : Nat} (x y z : BitVec w) (hw : w ≤ 4) :
    x * (y + z) = x * y + x * z := by
  pbv_decide 4

/-- Subtracting and adding back is identity -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x - y + y = x := by
  pbv_decide 4

/-- Subtraction is adding the negation -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x - y = x + -y := by
  pbv_decide 4

/-- Negation is an involution -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    -(-x) = x := by
  pbv_decide 4

/-- Negation commutes with multiplication -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    -(x * y) = -x * y := by
  pbv_decide 4

/-- Dividing by zero is zero -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x / 0 = 0 := by
  pbv_decide 4

/-- Quotient and remainder reconstruct the dividend -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x / y * y + x % y = x := by
  pbv_decide 4

/-- Taking the remainder is idempotent -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x % y % y = x % y := by
  pbv_decide 4

/-- Truncating a wide subtraction is subtracting the truncations -/
example {w v : Nat} (x y : BitVec v) (hw : w ≤ v) (hv : v ≤ 4) :
    (x - y).setWidth w = x.setWidth w - y.setWidth w := by
  pbv_decide 4

/-- Negation commutes with sign extension of a non-negative value -/
example {w v : Nat} (x : BitVec w) (hx : x.msb = false) (hwv : w ≤ v) (hv : v ≤ 4) :
    -(x.signExtend v) = (-x).signExtend v := by
  pbv_decide 4

/-- Shifting left appends same as appending zero -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x <<< 1 = (x ++ 0#1).setWidth w := by
  pbv_decide 4

/-- Shifting by width is zero -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x <<< BitVec.ofNat w w = 0#w := by
  pbv_decide 4

/-- Left-Shifting by the width variable -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x <<< w = 0#w := by
  pbv_decide 4

/-- Shifting by two variable amounts commutes -/
example {w : Nat} (x y z : BitVec w) (hw : w ≤ 4) :
    (x <<< y) <<< z = (x <<< z) <<< y := by
  pbv_decide 4

/-- Shifting by a variable amount distributes over addition -/
example {w : Nat} (x y z : BitVec w) (hw : w ≤ 4) :
    (x + y) <<< z = (x <<< z) + (y <<< z) := by
  pbv_decide 4

/-- Shifting by a `Nat` variable distributes over addition -/
example {w : Nat} (n : Nat) (x y : BitVec w) (hw : w ≤ 4) :
    (x + y) <<< n = (x <<< n) + (y <<< n) := by
  pbv_decide 4

/-- Doubling a variable shift is shifting it once more -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    (x <<< y) + (x <<< y) = (x <<< y) <<< 1 := by
  pbv_decide 4

/-- Shifting at double width and truncating is the same as shifting -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x <<< y = (x.zeroExtend (w + w) <<< y.zeroExtend (w + w)).setWidth w := by
  pbv_decide 4

/-- Shifting left by a variable amount is multiplying by a power of two -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x <<< y = x * (1#w <<< y) := by
  pbv_decide 4

/-- Shifting right and then left by the same amount clears the low bits -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    (x >>> y) <<< y = x - x % (1#w <<< y) := by
  pbv_decide 4

/-- Shifting right by a variable amount is dividing by a power of two -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x >>> y = x / (1#w <<< y) := by
  pbv_decide 4

/-- Shifting left by a wider amount of at least the width shifts out every bit -/
example {w v : Nat} (x : BitVec w) (y : BitVec v) (hwv : w ≤ v) (hv : v ≤ 4)
    (h : BitVec.ofNat v w ≤ y) :
    x <<< y = 0#w := by
  pbv_decide 4

/-- Shifting left and back right by an amount of unrelated width clears the top bits -/
example {w v : Nat} (x : BitVec w) (y : BitVec v) (hw : w ≤ 4) (hv : v ≤ 4) :
    (x <<< y) >>> y = x &&& (BitVec.allOnes w >>> y) := by
  pbv_decide 4

/-- Shifting right by one clears the sign bit -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) (hw0 : 0 < w) :
    (x >>> (1#w)).msb = false := by
  pbv_decide 4

/-- Shifting right by zero is identity -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x >>> 0 = x := by
  pbv_decide 4

/-- Shifting right by one is dividing by two -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x >>> 1 = x / 2 := by
  pbv_decide 4

/-- Shifting right twice by literal amounts is shifting by their sum -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    (x >>> 1) >>> 2 = x >>> 3 := by
  pbv_decide 4

/-- Shifting right by a `Nat` agrees with shifting by the same `BitVec` amount -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x >>> 1 = x >>> (1#w) := by
  pbv_decide 4

/-- Right-shifting by the width variable -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x >>> w = 0#w := by
  pbv_decide 4

/-- Shifting right commutes with zero extension -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    (x.zeroExtend (w + w)) >>> 1 = (x >>> 1).zeroExtend (w + w) := by
  pbv_decide 4

/-- Extracting the low half of an append -/
example {w : Nat} (a b : BitVec w) (hw : w ≤ 4) :
    (a ++ b).extractLsb' 0 w = b := by
  pbv_decide 4

/-- Extracting the top half of an append -/
example {w : Nat} (a b : BitVec w) (hw : w ≤ 4) :
    (a ++ b).extractLsb' w w = a := by
  pbv_decide 8

/-- Nested extracts collapse to the narrower one -/
example {w v u : Nat} (x : BitVec w) (hw : w ≤ 4) (hv : v ≤ w) (hu : u ≤ v) :
    (x.extractLsb' 0 v).extractLsb' 0 u = x.extractLsb' 0 u := by
  pbv_decide 4

/-- Shifting left with extension by a literal is appending zeros -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.shiftLeftZeroExtend 2 = x ++ 0#2 := by
  pbv_decide 4

/-- Shifting left with extension and truncating is shifting left -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    (x.shiftLeftZeroExtend 1).setWidth w = x <<< 1 := by
  pbv_decide 4

/-- And absorbs or -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x &&& (x ||| y) = x := by
  pbv_decide 4

/-- And with the complement is zero -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x &&& ~~~x = 0 := by
  pbv_decide 4

/-- Or with the complement is all ones -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x ||| ~~~x = -1 := by
  pbv_decide 4

/-- Xoring twice with the same value is identity -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x ^^^ y ^^^ y = x := by
  pbv_decide 4

/-- De Morgan's law -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    ~~~(x &&& y) = ~~~x ||| ~~~y := by
  pbv_decide 4

/-- Complement is negation minus one -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    ~~~x = -x - 1 := by
  pbv_decide 4

/-- Addition is xor plus the shifted carries -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by
  pbv_decide 4

/-- And commutes with zero extension -/
example {w v : Nat} (x y : BitVec w) (hwv : w ≤ v) (hv : v ≤ 4) :
    (x &&& y).zeroExtend v = x.zeroExtend v &&& y.zeroExtend v := by
  pbv_decide 4

/-- Complementing flips the sign bit -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) (hw0 : 0 < w) :
    (~~~x).msb = !x.msb := by
  pbv_decide 4

/-- Extracting is masking -/
example {w v : Nat} (x : BitVec w) (hw : w ≤ 4) (hv : v ≤ w) :
    x.extractLsb' 0 v = (x &&& ((1#w <<< BitVec.ofNat w v) - 1)).setWidth v := by
  pbv_decide 4

/-- Extracting is masking with composite widths -/
example {w : Nat} (a : BitVec (w + w)) (hw4 : w + w ≤ 4):
  a.extractLsb w 0 = (a &&& ((1#((w + w)) <<< BitVec.ofNat (w + w) (w + 1)) - 1)).setWidth (w + 1)
  := by
  pbv_decide 4

/-- Extracting top bit equals msb -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.extractLsb' (w - 1) 1 = if x.msb then 1#1 else 0 := by
  pbv_decide 4

/-- Extracting at an offset which is not a width needs no bound on the offset -/
example {w s v : Nat} (x : BitVec w) (hw : w ≤ 4) (hv : v ≤ w) :
    x.extractLsb' s v = (x >>> s).setWidth v := by
  pbv_decide 4

/-- Arithmetic shifting right by zero is identity -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.sshiftRight' 0#w = x := by
  pbv_decide 4

/-- Arithmetic shifting right preserves the sign bit -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    (x.sshiftRight' y).msb = x.msb := by
  pbv_decide 4

/-- Arithmetic shifting right a non-negative value is logical shifting right -/
example {w : Nat} (x y : BitVec w) (hx : x.msb = false) (hw : w ≤ 4) :
    x.sshiftRight' y = x >>> y := by
  pbv_decide 4

/-- Arithmetic shifting right `-1` is `-1` -/
example {w : Nat} (y : BitVec w) (hw : w ≤ 4) :
    (-1#w).sshiftRight' y = -1#w := by
  pbv_decide 4

/-- Arithmetic shifting right a negative value by the width is `-1` -/
example {w : Nat} (x : BitVec w) (hx : x.msb = true) (hw : w ≤ 4) :
    x.sshiftRight' (BitVec.ofNat w w) = -1#w := by
  pbv_decide 4

/-- Arithmetic shifting right a non-negative value by the width is zero -/
example {w : Nat} (x : BitVec w) (hx : x.msb = false) (hw : w ≤ 4) :
    x.sshiftRight' (BitVec.ofNat w w) = 0#w := by
  pbv_decide 4

/-- Arithmetic shifting right by `Nat` zero is identity -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.sshiftRight 0 = x := by
  pbv_decide 4

/-- Arithmetic shifting right by a `Nat` agrees with shifting by the same `BitVec` amount -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.sshiftRight 1 = x.sshiftRight' 1#w := by
  pbv_decide 4

/-- Arithmetic shifting right by two `Nat` variables commutes -/
example {w : Nat} (n m : Nat) (x : BitVec w) (hw : w ≤ 4) :
    (x.sshiftRight n).sshiftRight m = (x.sshiftRight m).sshiftRight n := by
  pbv_decide 4

/-- Arithmetic shifting right by a `Nat` variable commutes with sign extension -/
example {w v : Nat} (n : Nat) (x : BitVec w) (hwv : w ≤ v) (hv : v ≤ 4) :
    (x.sshiftRight n).signExtend v = (x.signExtend v).sshiftRight n := by
  pbv_decide 4

/-- SshiftRight by `w - 1` (encoded as v) equals negation of normal shift right -/
example {w v : Nat} (a : BitVec w) (h : v + 1 = w) (hw : w ≤ 4):
  (a.sshiftRight v) = -(a >>> v) := by pbv_decide 8

/-- Signed dividing by zero is zero -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.sdiv 0#w = 0#w := by
  pbv_decide 4

/-- Signed dividing by `-1` is negation -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.sdiv (-1#w) = -x := by
  pbv_decide 4

/-- Signed dividing a non-zero value by itself is one -/
example {w : Nat} (x : BitVec w) (hx : x ≠ 0#w) (hw : w ≤ 4) :
    x.sdiv x = 1#w := by
  pbv_decide 4

/-- Signed dividing non-negative values is unsigned dividing -/
example {w : Nat} (x y : BitVec w) (hx : x.msb = false) (hy : y.msb = false) (hw : w ≤ 4) :
    x.sdiv y = x / y := by
  pbv_decide 4

/-- Signed dividing non-negative values commutes with sign extension -/
example {w v : Nat} (x y : BitVec w) (hx : x.msb = false) (hy : y.msb = false)
    (hwv : w ≤ v) (hv : v ≤ 4) :
    (x.sdiv y).signExtend v = (x.signExtend v).sdiv (y.signExtend v) := by
  pbv_decide 4

/-- Signed remainder by zero is identity -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.srem 0#w = x := by
  pbv_decide 4

/-- Signed remainder by one is zero -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.srem 1#w = 0#w := by
  pbv_decide 4

/-- Signed remainder ignores the sign of the divisor -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x.srem (-y) = x.srem y := by
  pbv_decide 4

/-- Signed remainder of non-negative values is unsigned remainder -/
example {w : Nat} (x y : BitVec w) (hx : x.msb = false) (hy : y.msb = false) (hw : w ≤ 4) :
    x.srem y = x % y := by
  pbv_decide 4

/-- Signed quotient and remainder reconstruct the dividend -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x.sdiv y * y + x.srem y = x := by
  pbv_decide 4

/-- Signed remainder commutes with sign extension -/
example {w v : Nat} (x y : BitVec w) (hwv : w ≤ v) (hv : v ≤ 4) :
    (x.srem y).signExtend v = (x.signExtend v).srem (y.signExtend v) := by
  pbv_decide 4

/-- Signed modulo by zero is identity -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.smod 0#w = x := by
  pbv_decide 4

/-- Signed modulo by one is zero -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.smod 1#w = 0#w := by
  pbv_decide 4

/-- Signed modulo by self is zero -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.smod x = 0#w := by
  pbv_decide 4

/-- Signed modulo of non-negative values is unsigned remainder -/
example {w : Nat} (x y : BitVec w) (hx : x.msb = false) (hy : y.msb = false) (hw : w ≤ 4) :
    x.smod y = x % y := by
  pbv_decide 4

/-- Signed modulo agrees with signed remainder when the signs match -/
example {w : Nat} (x y : BitVec w) (hxy : x.msb = y.msb) (hw : w ≤ 4) :
    x.smod y = x.srem y := by
  pbv_decide 4

/-- Signed modulo commutes with sign extension -/
example {w v : Nat} (x y : BitVec w) (hwv : w ≤ v) (hv : v ≤ 4) :
    (x.smod y).signExtend v = (x.signExtend v).smod (y.signExtend v) := by
  pbv_decide 4

/-- smtUDiv of zero is allones -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4 ) (h : y = 0) :
    x.smtUDiv y = -1 := by
  pbv_decide 4

/-- smtSDiv of zero is one or minus one -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4 ) (h : y = 0) :
    x.smtSDiv y = bif x.msb then 1 else -1 := by
  pbv_decide 4

/-- Popcounts of a conjunction and disjunction sum to the popcounts of the operands -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    (x &&& y).cpop + (x ||| y).cpop = x.cpop + y.cpop := by
  pbv_decide 4

/-- Popcount commutes with zero extension -/
example {w v : Nat} (x : BitVec w) (hwv : w ≤ v) (hv : v ≤ 4) :
    (x.zeroExtend v).cpop = x.cpop.zeroExtend v := by
  pbv_decide 4

/-- Popcounts of a value and its complement sum to the popcount of all ones -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.cpop + (~~~x).cpop = (BitVec.allOnes w).cpop := by
  pbv_decide 4

/-- Reversing twice is the identity -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    x.reverse.reverse = x := by
  pbv_decide 8

/-- Reverse distributes over conjunction -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 8) :
    (x &&& y).reverse = x.reverse &&& y.reverse := by
  pbv_decide 8

/-- Reverse commutes with complement -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    (~~~x).reverse = ~~~x.reverse := by
  pbv_decide 8

/-- Reverse preserves the popcount -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    x.reverse.cpop = x.cpop := by
  pbv_decide 8

/-- Reverse of an append swaps and reverses the operands -/
example {w v : Nat} (x : BitVec w) (y : BitVec v) (hw : w ≤ 4) (hv : v ≤ 4) :
    (x ++ y).reverse = (y.reverse ++ x.reverse).cast (Nat.add_comm v w) := by
  pbv_decide 8

/-- Reversing a zero extension moves the bits to the top -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    (x.zeroExtend 8).reverse = x.reverse.zeroExtend 8 <<< (8#8 - BitVec.ofNat 8 w) := by
  pbv_decide 8

/-- Trailing zeros are the leading zeros of the reverse -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    x.ctz = x.reverse.clz := by
  pbv_decide 8

/-- Leading zeros are the trailing zeros of the reverse -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    x.clz = x.reverse.ctz := by
  pbv_decide 8

/-- Leading zeros are at most the width -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    x.clz ≤ BitVec.ofNat w w := by
  pbv_decide 8

/-- Trailing zeros of a nonzero value are below the width -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) (hx : x ≠ 0#w) :
    x.ctz < BitVec.ofNat w w := by
  pbv_decide 8

/-- Leading zeros of zero are the width -/
example {w : Nat} (hw : w ≤ 8) :
    (0#w).clz = BitVec.ofNat w w := by
  pbv_decide 8

/-- Trailing zeros of zero are the width -/
example {w : Nat} (hw : w ≤ 8) :
    (0#w).ctz = BitVec.ofNat w w := by
  pbv_decide 8

/-- The lowest bit is set iff there are no trailing zeros -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) (hw0 : 0 < w) :
    (x.ctz == 0#w) = ((x &&& 1#w) != 0#w) := by
  pbv_decide 8

/-- Isolating the lowest set bit keeps the trailing zeros -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    (x &&& -x).ctz = x.ctz := by
  pbv_decide 8

/-- Zero extension keeps the trailing zeros of a nonzero value -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) (hx : x ≠ 0#w) :
    (x.zeroExtend 8).ctz = x.ctz.zeroExtend 8 := by
  pbv_decide 8

/-- Zero extension from `w` to `v` bits adds `v - w` leading zeros -/
example {w v : Nat} (x : BitVec w) (hv : v ≤ 8) (hwv : w ≤ v) :
    (x.zeroExtend v).clz + BitVec.ofNat v w = x.clz.zeroExtend v + BitVec.ofNat v v := by
  pbv_decide 8

/-- Unsigned addition overflows iff the sum wraps below an operand -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x.uaddOverflow y = (x + y).ult x := by
  pbv_decide 4

/-- Unsigned subtraction overflows iff the subtrahend is larger -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x.usubOverflow y = x.ult y := by
  pbv_decide 4

/-- Signed addition overflow is symmetric -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x.saddOverflow y = y.saddOverflow x := by
  pbv_decide 4

/-- Signed subtraction overflows only when the operands' signs differ -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) (h : x.msb = y.msb) :
    x.ssubOverflow y = false := by
  pbv_decide 4

/-- The difference of two widths adds back up to the larger one -/
example {w t : Nat} (hwt : w ≤ t) (ht : t ≤ 8) :
    BitVec.ofNat t (t - w) + BitVec.ofNat t w = BitVec.ofNat t t := by
  pbv_decide 8

/-- The difference of two widths is zero when the subtrahend is larger -/
example {w t : Nat} (hwt : t ≤ w) (hw : w ≤ 8) :
    BitVec.ofNat w (t - w) = 0#w := by
  pbv_decide 8

/-- Subtracting a `Nat` which is not a width from a width does not exceed the width -/
example {w n : Nat} (hw : w ≤ 8) :
    BitVec.ofNat w (w - n) ≤ BitVec.ofNat w w := by
  pbv_decide 8

/-- A width which only appears in a value, minus a literal, at a fixed width -/
example {w : Nat} (hw0 : 0 < w) (hw : w ≤ 8) :
    BitVec.ofNat 8 (w - 1) + 1#8 = BitVec.ofNat 8 w := by
  pbv_decide 8

/-- Xor with all ones is complement -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x ^^^ BitVec.allOnes w = ~~~x := by
  pbv_decide 4

namespace RefinementTest
/-! ### Constants and conversions -/

/-- Xor with all ones is complement -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x ^^^ BitVec.allOnes w = ~~~x := by
  pbv_decide 4

/-- The signed maximum is one below the signed minimum -/
example {w : Nat} (hw : w ≤ 4) : BitVec.intMax w + 1#w = BitVec.intMin w := by
  pbv_decide 4

/-- Converting to `Int` and back is the identity -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    BitVec.ofInt w x.toInt + y = x + y := by
  pbv_decide 4

/-- Converting to `Nat`, through `Int`, and back is the identity -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    BitVec.ofInt w (x.toNat : Int) + y = x + y := by
  pbv_decide 4

/-! ### Popcount, reverse, leading and trailing zeros -/

/-- Popcounts of a conjunction and disjunction sum to the popcounts of the operands -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    (x &&& y).cpop + (x ||| y).cpop = x.cpop + y.cpop := by
  pbv_decide 4

/-- Popcounts of a value and its complement sum to the popcount of all ones -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.cpop + (~~~x).cpop = (BitVec.allOnes w).cpop := by
  pbv_decide 4

/-- Reverse distributes over conjunction -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    (x &&& y).reverse = x.reverse &&& y.reverse := by
  pbv_decide 4

/-- Reverse commutes with complement -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    (~~~x).reverse = ~~~x.reverse := by
  pbv_decide 4

/-- Reverse of an append swaps and reverses the operands -/
example {w v : Nat} (x : BitVec w) (y : BitVec v) (hw : w ≤ 4) (hv : v ≤ 4) :
    (x ++ y).reverse = (y.reverse ++ x.reverse).cast (Nat.add_comm v w) := by
  pbv_decide 8

/-- The overflow flag of an LLVM addition is symmetric -/
example {w : Nat} (x y : LLVM.Int w) (hw : w ≤ 4) :
    LLVM.Int.uaddOverflowFlag x y ⊒ LLVM.Int.uaddOverflowFlag y x := by
  veir_bv_normalize
  pbv_decide 4

/-- `2 ^ w` wraps to zero at width `w` -/
example {w : Nat} (x : LLVM.Int w) (hw : w ≤ 4) :
    LLVM.Int.add x (LLVM.Int.constant w (2 ^ w)) ⊒ x := by
  veir_bv_normalize
  pbv_decide 4

/-- `2 ^ w - 1` is all ones at width `w` -/
example {w : Nat} (hw : w ≤ 4) :
    LLVM.Int.constant w (2 ^ w - 1) ⊒ LLVM.Int.constant w (-1) := by
  veir_bv_normalize
  pbv_decide 4

/-- `-2 ^ (w - 1)` is the signed minimum, which is its own negation -/
example {w : Nat} (hw : w ≤ 4) :
    LLVM.Int.constant w (-2 ^ (w - 1)) ⊒ LLVM.Int.constant w (2 ^ (w - 1)) := by
  veir_bv_normalize
  pbv_decide 4

end RefinementTest
/-- Reversing a zero extension moves the bits to the top -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    (x.zeroExtend 8).reverse = x.reverse.zeroExtend 8 <<< (8#8 - BitVec.ofNat 8 w) := by
  pbv_decide 8

/-- Trailing zeros are the leading zeros of the reverse -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.ctz = x.reverse.clz := by
  pbv_decide 4

/-- Leading zeros are at most the width -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.clz ≤ BitVec.ofNat w w := by
  pbv_decide 4

/-- Trailing zeros of a nonzero value are below the width -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) (hx : x ≠ 0#w) :
    x.ctz < BitVec.ofNat w w := by
  pbv_decide 4

/-- Trailing zeros of zero are the width -/
example {w : Nat} (hw : w ≤ 4) :
    (0#w).ctz = BitVec.ofNat w w := by
  pbv_decide 4

/-- The lowest bit is set iff there are no trailing zeros -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) (hw0 : 0 < w) :
    (x.ctz == 0#w) = ((x &&& 1#w) != 0#w) := by
  pbv_decide 4

/-- Isolating the lowest set bit keeps the trailing zeros -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    (x &&& -x).ctz = x.ctz := by
  pbv_decide 4

/-- Zero extension keeps the trailing zeros of a nonzero value -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) (hx : x ≠ 0#w) :
    (x.zeroExtend 8).ctz = x.ctz.zeroExtend 8 := by
  pbv_decide 8

/-- Zero extension from `w` to `v` bits adds `v - w` leading zeros -/
example {w v : Nat} (x : BitVec w) (hv : v ≤ 4) (hwv : w ≤ v) :
    (x.zeroExtend v).clz + BitVec.ofNat v w = x.clz.zeroExtend v + BitVec.ofNat v v := by
  pbv_decide 4

/-! ### Overflow flags -/

/-- Unsigned addition overflows iff the sum wraps below an operand -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x.uaddOverflow y = (x + y).ult x := by
  pbv_decide 4

/-- Unsigned subtraction overflows iff the subtrahend is larger -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x.usubOverflow y = x.ult y := by
  pbv_decide 4

/-- Signed addition overflow is symmetric -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    x.saddOverflow y = y.saddOverflow x := by
  pbv_decide 4

/-- Signed subtraction overflows only when the operands' signs differ -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) (h : x.msb = y.msb) :
    x.ssubOverflow y = false := by
  pbv_decide 4

/-! ### Operations unfolded into supported ones -/

/-- Negation overflows only on the signed minimum, which is its own negation -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) : x.negOverflow → -x = x := by
  pbv_decide 4

/-- The signed minimum overflows on negation -/
example {w : Nat} (hw : w ≤ 4) (h : 0 < w) : (BitVec.intMin w).negOverflow := by
  pbv_decide 4

/-- Signed division overflows only when the dividend overflows on negation -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) : x.sdivOverflow y → x.negOverflow := by
  pbv_decide 4

/-- Signed division overflows only for a divisor of `-1` -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) : x.sdivOverflow y → y = BitVec.allOnes w := by
  pbv_decide 4

/-- Dividing by one never overflows -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) (h : 1 < w) : x.sdivOverflow 1 = false := by
  pbv_decide 4

/-- Absolute value is idempotent -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) : x.abs.abs = x.abs := by
  pbv_decide 4

/-- Absolute value ignores negation -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) : (-x).abs = x.abs := by
  pbv_decide 4

/-- Filling with `true` gives all ones -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) : x &&& BitVec.fill w true = x := by
  pbv_decide 4

/-- The lowest bit of `concat` is the new bit -/
example {w : Nat} (x : BitVec w) (b : Bool) (hw : w ≤ 4) : (x.concat b).getLsbD 0 = b := by
  pbv_decide 8

/-- Shifting out the new bit of `concat` gives the zero-extension -/
example {w : Nat} (x : BitVec w) (b : Bool) (hw : w ≤ 4) :
    (x.concat b) >>> 1 = x.setWidth (w + 1) := by
  pbv_decide 8

/-- The top bit of `cons` is the new bit -/
example {w : Nat} (x : BitVec w) (b : Bool) (hw : w ≤ 4) : (BitVec.cons b x).msb = b := by
  pbv_decide 8

/-- Truncating `cons` drops the new bit -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) : (BitVec.cons false x).setWidth w = x := by
  pbv_decide 8

/-- Bits of a xor are the xor of the bits -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    (x ^^^ y).getLsbD 2 = (x.getLsbD 2 ^^ y.getLsbD 2) := by
  pbv_decide 4

/-- The bit at the width is out of bounds -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) : x.getLsbD w = false := by
  pbv_decide 4

/-- The first bit from the top is the sign bit -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) : x.getMsbD 0 = x.msb := by
  pbv_decide 4

/-- Bits from the top and from the bottom agree -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) (h : 1 < w) : x.getMsbD 1 = x.getLsbD (w - 2) := by
/-- Rotating by the width is the identity -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) : x.rotateLeft w = x := by
  pbv_decide 4

/-- Rotating right by the width is the identity -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) : x.rotateRight w = x := by
  pbv_decide 4

/-- Indexing the complement complements the bit -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) (h : 0 < w) : (~~~x)[0] = !x[0] := by
  pbv_decide 4

/-- Shifting the sign bit down to the lowest bit -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) (h : 0 < w) : (x >>> (w - 1))[0] = x.msb := by
  pbv_decide 4

/-- Rotating left then right is the identity -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) : (x.rotateLeft 13).rotateRight 13 = x := by
  pbv_decide 8

/-- Rotating by the width is the identity -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) : x.rotateLeft w = x := by
  pbv_decide 4

/-- Rotating left by one moves the second-highest bit to the top -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) (h : 1 < w) :
    (x.rotateLeft 1).msb = x.getLsbD (w - 2) := by
  pbv_decide 4

/-- Rotating right by one, as shifts -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.rotateRight 1 = (x >>> 1) ||| (x <<< (w - 1)) := by
  pbv_decide 4

/-- A `Nat` shift by a difference of widths agrees with the `BitVec` shift -/
example {w t : Nat} (x : BitVec t) (hwt : w ≤ t) (ht : t ≤ 8) :
    x >>> (t - w) = x >>> BitVec.ofNat t (t - w) := by
  pbv_decide 8

/-- A `Nat` shift amount built from the width is reified, and given a mask -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    x <<< (w + 1) = 0#w := by
  pbv_decide 8

/-- A bit index built from widths is a shift amount -/
example {w t : Nat} (x : BitVec t) (hwt : w ≤ t) (ht : t ≤ 8) :
    x.getLsbD (t - w) = (x >>> BitVec.ofNat t (t - w)).getLsbD 0 := by
  pbv_decide 8
/-- Bits of a xor are the xor of the bits -/
example {w : Nat} (x y : BitVec w) (hw : w ≤ 4) :
    (x ^^^ y).getLsbD 2 = (x.getLsbD 2 ^^ y.getLsbD 2) := by
  pbv_decide 4

/-- The first bit from the top is the sign bit -/
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) : x.getMsbD 0 = x.msb := by
  pbv_decide 4
