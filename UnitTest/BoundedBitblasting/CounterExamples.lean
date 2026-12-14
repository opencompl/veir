import Veir.Meta.Tactic.PBVDecide

-- Truncating to a width below the source loses bits that widening cannot recover
/--
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, substring := true) in
example (p q r : Nat) (x : BitVec p) (hr : r ≤ 8) (h_qp : q < p) (h_pr : p < r) :
    (x.setWidth q).setWidth r = x.setWidth r := by
  pbv_decide 8

-- With `-bv_decide` the goal is handed back, and `bv_decide` finds the counterexample instead
/--
error: The prover found a counterexample
-/
#guard_msgs(error, substring := true) in
example (p q r : Nat) (x : BitVec p) (hr : r ≤ 8) (h_qp : q < p) (h_pr : p < r) :
    (x.setWidth q).setWidth r = x.setWidth r := by
  pbv_decide 8 -bv_decide
  bv_decide

-- Every width must be bounded, even when the statement holds: `q` can exceed 8
/--
warning: `grind` could not prove the following : q ≤ 8
---
error: unsolved goals
-/
#guard_msgs(error, warning, substring := true) in
example (p q r : Nat) (x : BitVec p) (hr : r ≤ 8) (h_qp : p < q) (h_pr : p < r) :
    (x.setWidth q).setWidth r = x.setWidth r := by
  pbv_decide 8

-- A false equation over a single bounded width
/--
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, substring := true) in
example (w : Nat) (x y : BitVec w) (hw : w ≤ 4) :
    x + y = x := by
  pbv_decide 4

-- Masks are named after the width variables they encode
/--
(m_v_add_w =
-/
#guard_msgs(error, substring := true) in
example (v w : Nat) (x : BitVec v) (y : BitVec w) (hv : v ≤ 4) (hw : w ≤ 4) (h : v = w) :
    x ++ y = (y ++ x).setWidth (v + w) := by
  pbv_decide 4

-- Widths mixing literals and variables
/--
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, substring := true) in
example (w : Nat) (x : BitVec w) (hw : w ≤ 4) :
    (0#4 ++ x).setWidth 4 = 0#4 := by
  pbv_decide 8

-- A width only mentioned in a hypothesis is reported alongside the sum it is equal to
/--
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, substring := true) in
example (v w : Nat) (x : BitVec w) (hw : w ≤ 4) (hv : v = w + 1) :
    (x.zeroExtend v).msb = x.msb := by
  pbv_decide 4

-- `signExtend` and `zeroExtend` differ whenever the msb is set
/--
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, substring := true) in
example (p r : Nat) (x : BitVec p) (hr : r ≤ 8) (h : p < r) :
    x.signExtend r = x.zeroExtend r := by
  pbv_decide 8

-- The counterexample can pick a width of zero
/--
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, substring := true) in
example (p w : Nat) (x : BitVec p) (hp : p ≤ 8) (hwp : w < p) :
    (x.setWidth w).msb = x.msb := by
  pbv_decide 8

-- A statement that is false at width `w = 0`
/--
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, substring := true) in
example (w : Nat) (x : BitVec w) (hw : w ≤ 4) :
    x + 1#w ≠ x := by
  pbv_decide 4

-- Without a bound on `w` the side goal is left to the user, but the counterexample is still reported
/--
warning: `grind` could not prove the following : w ≤ 4
---
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, warning, substring := true) in
example (w : Nat) (x y : BitVec w) :
    x + y = x := by
  pbv_decide 4

-- The counterexample can pick a width of zero
/--
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, substring := true) in
example (w : Nat) (y : BitVec 4) (hw : w ≤ 4) :
    (y.setWidth w).zeroExtend 4 = y := by
  pbv_decide 4

-- Expected failure: a constant at width `w + 0` is not pushed, as `w + 0` is not syntactically `w`
/--
error: `pbv_decide` found a spurious counterexample.
  The following expressions were abstracted as opaque variables:
    - 1#(w + 0) =
-/
#guard_msgs(error, substring := true) in
example (w : Nat) (x : BitVec w) (hw : w ≤ 4) :
    x + (1 : BitVec (w + 0)) = 1 + x := by
  pbv_decide 4

-- Expected failure: the widths `v - 1 - 0 + 1` are translated, but `extractLsb'` is not pushed
/--
`pbv_decide` found a spurious counterexample.
  The following expressions were abstracted as opaque variables:
-/
#guard_msgs(error, substring := true) in
example {v : Nat} (x : BitVec w) (hw : w ≤ 8) (hv : v ≤ w) (hv1 : v > 0):
    (x.extractLsb (v - 1) 0).cast (by lia) = (x &&& ((1#w <<< BitVec.ofNat w v) - 1)).setWidth v := by
  pbv_decide 8

-- A width built by subtraction is translated faithfully, so the counterexample is genuine
/--
error: `pbv_decide` found a counterexample, consider the following assignment:
-/
#guard_msgs(error, substring := true) in
example (w : Nat) (x : BitVec (w - 1)) (hw : w ≤ 4) :
    x.zeroExtend w = x.signExtend w := by
  pbv_decide 4

-- Expected failure: `w / 2` is a width independent of `w`, so a true statement fails spuriously
/--
error: `pbv_decide` found a spurious counterexample.
  The following widths were abstracted as independent variables:
    - w / 2
-/
#guard_msgs(error, substring := true) in
example (w : Nat) (x : BitVec (w / 2)) (hw : w ≤ 4) :
    (x.setWidth w).setWidth (w / 2) = x := by
  pbv_decide 4

-- Expected failure: the exponent `w - 1` of `twoPow` is not the width of any bitvector,
-- so it is abstracted and a true statement fails spuriously
/--
error: `pbv_decide` found a spurious counterexample.
-/
#guard_msgs(error, substring := true) in
example {w : Nat} (hw : w ≤ 4) : BitVec.twoPow w (w - 1) = BitVec.intMin w := by
  pbv_decide 4

-- `w + w` correctly interpreted as a sum of widths
/--
`pbv_decide` found a counterexample, consider the following assignment:
-/
#guard_msgs(error, substring := true) in
example (a : BitVec (w + w)) (b : BitVec w) (hw4 : w + w ≤ 4):
  a ++ b = (b ++ a).cast (by grind)
  := by
  pbv_decide 4

-- Width term containing subtraction induces unnecessary bounding obligation on
-- the subtrahend
/--
`grind` could not prove the following : v ≤ 4
---
error: unsolved goals
-/
#guard_msgs(error, warning, substring := true) in
example {v w : Nat} (x : BitVec (w - v)) (hw : w ≤ 4) :
    x + 0 = x := by
  pbv_decide 4

-- Extracting at a symbolic offset induces spurious bound requirement
/--
warning: `grind` could not prove the following : s ≤ 4
---
error: unsolved goals
-/
#guard_msgs(error, warning, substring := true) in
example {w s v : Nat} (x : BitVec w) (hw : w ≤ 4) (hv : v ≤ w) :
    x.extractLsb' s v = (x >>> s).setWidth v := by
  pbv_decide 4

/--
error: `pbv_decide` found a spurious counterexample.
  The assignment does not falsify the original goal: it violates the hypothesis h : 4 + 4 ≤ 4.
Consider the following assignment:
  u = 4  	(m_u = 0xf#4)
  u + v = 4  	(m_u_add_v = 0xf#4)
  v = 4  	(m_v = 0xf#4)
-/
#guard_msgs(error, substring := true) in
example (u v : Nat) (h : u + v ≤ 4) (hu : u = 4) (y z : BitVec v) :
    y = z := by
  pbv_decide 2

/-! ## Confirmed counterexamples -/

structure CexBVPair (w : Nat) where
  fst : BitVec w
  snd : BitVec w

-- A `BitVec` that is not a variable is reported at its own width
/--
error: `pbv_decide` found a potentially spurious counterexample.
  The following expressions were abstracted as opaque variables:
    - a.fst = 0xf#4 (BitVec.setWidth 16 a.fst = 0xffff#16)
-/
#guard_msgs(error, substring := true) in
example (p : Nat) (a : CexBVPair p) (hp : p ≤ 4) : a.fst + 1 = a.fst := by
  pbv_decide 16

-- Leading and trailing zeros differ
/--
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, substring := true) in
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    x.clz = x.ctz := by
  pbv_decide 8
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.clz = x.ctz := by
  pbv_decide 4

-- Reverse is not the identity
/--
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, substring := true) in
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    x.reverse = x := by
  pbv_decide 8
example {w : Nat} (x : BitVec w) (hw : w ≤ 4) :
    x.reverse = x := by
  pbv_decide 4

-- Zero extension keeps the trailing zeros only of nonzero values
/--
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, substring := true) in
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    (x.zeroExtend 8).ctz = x.ctz.zeroExtend 8 := by
  pbv_decide 8

-- Zero extension adds leading zeros
/--
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, substring := true) in
example {w : Nat} (x : BitVec w) (hw : w ≤ 8) :
    (x.zeroExtend 8).clz = x.clz.zeroExtend 8 := by
  pbv_decide 8

-- Without `0 < w` this fails at `w = 0`
/--
error: `pbv_decide` found a counterexample
-/
#guard_msgs(error, substring := true) in
example {w : Nat} (hw : w ≤ 8) :
    BitVec.ofNat w (w - 1) < BitVec.ofNat w w := by
  pbv_decide 8
-- A false statement: the counterexample falsifies the original goal.
-- The values depend on the SAT model, so only the check is matched.
/--
The assignment satisfies the hypotheses and falsifies the original goal.
-/
#guard_msgs(error, substring := true) in
example (w : Nat) (x y : BitVec w) (hw : w ≤ 4) : x + y = x := by
  pbv_decide 4

-- `1#(w + 0)` is abstracted as an opaque variable, but the decoded assignment
-- still falsifies the original goal, so the counterexample is genuine.
/--
The assignment satisfies the hypotheses and falsifies the original goal.
-/
#guard_msgs(error, substring := true) in
example (w : Nat) (x : BitVec w) (hw : w ≤ 4) (hw1 : 0 < w) :
    x + (1 : BitVec (w + 0)) = x := by
  pbv_decide 4
