import Veir.PatternRewriter.Puddle.Scoped

open Veir.Puddle.Scoped

namespace ScopedPuddleTest

-- There is no first variable in a closed scope.
/-- error: Application type mismatch -/
#guard_msgs(error, substring := true) in
example : Matcher Unit Nat := .ret (.fst .input)

def matchByte {Γ : Type} : Matcher Γ Nat := .read (.lit 256)

def matchTwoBytes {Γ : Type} : Matcher Γ (Nat × Nat) := puddle_do
  let lo ← matchByte
  let hi ← matchByte
  return .pair lo hi

@[puddle] theorem matchByte_matches {Γ : Type} (env : Γ) (x : Nat) :
    matchByte.Matches env x ↔ x < 256 := by
  simp only [matchByte, puddle]

-- The following callers can use the handwritten rule, even with the implementation hidden.
attribute [local irreducible] matchByte

@[puddle] theorem matchTwoBytes_matches {Γ : Type} (env : Γ) (p : Nat × Nat) :
    matchTwoBytes.Matches env p ↔ p.1 < 256 ∧ p.2 < 256 := by
  cases p
  simp [matchTwoBytes, puddle]

attribute [local irreducible] matchTwoBytes

example (lo hi : Nat) : (lo, hi) ∈ matchTwoBytes (Γ := Unit) ↔ lo < 256 ∧ hi < 256 := by
  simp only [puddle]

def sameByte : Matcher Unit (Nat × Nat) := puddle_do
  let x ← matchByte
  return .pair x x

example (a b : Nat) : (a, b) ∈ sameByte ↔ a < 256 ∧ b = a := by
  simp [sameByte, puddle]
  grind

def decreasing : Matcher Unit (Nat × Nat) := puddle_do
  let x ← matchByte
  let y ← Matcher.read x
  return .pair x y

example (a b : Nat) : (a, b) ∈ decreasing ↔ a < 256 ∧ b < a := by
  simp [decreasing, puddle]

-- The same question in the form used for a rewrite proof. Each read supplies
-- one symbolic variable, with no explicit environment in the resulting goal.
example (P : Nat → Nat → Prop) :
    (∀ p ∈ decreasing, P p.1 p.2) ↔ ∀ a, a < 256 → ∀ b, b < a → P a b := by
  rw [Matcher.forall_mem]
  dsimp only [decreasing, Matcher.letIn, Matcher.Forall]
  simp only [puddle]
  dsimp only [Matcher.forallStep, Expr.eval]
  rfl

#guard (matchTwoBytes.run () [3, 9, 10]) == some ((3, 9), [10])
#guard (sameByte.run () [3, 9]) == some ((3, 3), [9])
#guard (decreasing.run () [3, 9]) == none
#guard (decreasing.run () [9, 3]) == some ((9, 3), [])

-- A compound helper can itself be bound. The same byte pair remains in scope
-- while a third input is read, and its first component bounds that read.
def triple : Matcher Unit (Nat × (Nat × Nat)) := puddle_do
  let p ← matchTwoBytes
  let z ← Matcher.read p.fst
  return .pair z p

example (x y z : Nat) : (z, x, y) ∈ triple ↔ (x < 256 ∧ y < 256) ∧ z < x := by
  simp [triple, puddle]
  grind

#guard (triple.run () [9, 4, 8]) == some ((8, (9, 4)), [])
#guard (triple.run () [9, 4, 9]) == none
#guard (triple.run () [9, 4]) == none
#guard (triple.run () [256, 4, 0]) == none

-- Resolve two older bindings under a third one. The same AST accepts any input limit.
def bounded : Matcher Nat Nat := puddle_do
  let limit ← Matcher.ret .input
  let x ← Matcher.read limit
  let y ← Matcher.read x
  return .add limit (.add x y)

#guard (bounded.run 10 [9, 4]) == some (23, [])
#guard (bounded.run 9 [9, 4]) == none

def shadow : Matcher Unit Nat := puddle_do
  let x ← matchByte
  let x ← Matcher.read x
  return x

#guard (shadow.run () [9, 4]) == some (4, [])

/-- Inspect and rewrite an instruction without needing the original builder. -/
def dropZero : Expr Γ α → Expr Γ α
  | .add x (.lit 0) => x
  | e => e

theorem eval_dropZero (env : Γ) (e : Expr Γ α) : (dropZero e).eval env = e.eval env := by
  unfold dropZero
  split <;> simp [puddle]

def redundant : Matcher Unit Nat := puddle_do
  let x ← matchByte
  let y ← Matcher.read (.add x (.lit 0))
  return .add y (.lit 0)

theorem optimize_redundant : redundant.mapExpr dropZero = shadow := by
  simp only [redundant, shadow, matchByte, Matcher.letIn, Matcher.mapExpr, dropZero]

example (xs : List Nat) : redundant.run () xs = shadow.run () xs := by
  rw [← optimize_redundant, Matcher.run_mapExpr dropZero eval_dropZero]

end ScopedPuddleTest
