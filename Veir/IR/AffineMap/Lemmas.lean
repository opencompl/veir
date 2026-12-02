module

public import Veir.IR.AffineMap
import all Veir.IR.AffineMap

/-!
  # Lemmas about affine maps

  Properties of `AffineExpr.eval` and `AffineMap.eval` that operation semantics
  can rely on, and soundness of the simplifications.
-/

public section

namespace Veir

namespace AffineExpr

/-! ## Evaluation of leaves and binary operations -/

@[simp] theorem eval_dim (i : Nat) (dims syms : Array Int) :
    (dim i).eval dims syms = dims[i]? := rfl

@[simp] theorem eval_sym (j : Nat) (dims syms : Array Int) :
    (sym j).eval dims syms = syms[j]? := rfl

@[simp] theorem eval_const (c : Int) (dims syms : Array Int) :
    (const c).eval dims syms = some c := rfl

theorem eval_add (a b : AffineExpr) (dims syms : Array Int) :
    (add a b).eval dims syms = (do return (← a.eval dims syms) + (← b.eval dims syms)) := rfl

theorem eval_mul (a b : AffineExpr) (dims syms : Array Int) :
    (mul a b).eval dims syms = (do return (← a.eval dims syms) * (← b.eval dims syms)) := rfl

/-- Sums evaluate to the sum of the values of the operands. -/
@[simp] theorem eval_add_some {a b : AffineExpr} {dims syms : Array Int} {x y : Int}
    (ha : a.eval dims syms = some x) (hb : b.eval dims syms = some y) :
    (add a b).eval dims syms = some (x + y) := by
  simp [eval_add, ha, hb]

/-- Products evaluate to the product of the values of the operands. -/
@[simp] theorem eval_mul_some {a b : AffineExpr} {dims syms : Array Int} {x y : Int}
    (ha : a.eval dims syms = some x) (hb : b.eval dims syms = some y) :
    (mul a b).eval dims syms = some (x * y) := by
  simp [eval_mul, ha, hb]

/-! ## Well-scoped expressions without division have a value -/

/--
  A well-scoped expression without divisions evaluates to a value whenever enough
  dimension and symbol values are given.
-/
theorem eval_isSome_of_wellScoped {e : AffineExpr} {nd ns : Nat} {dims syms : Array Int}
    (hscope : e.WellScoped nd ns) (hdiv : e.isDivFree) (hd : nd ≤ dims.size)
    (hs : ns ≤ syms.size) : (e.eval dims syms).isSome := by
  induction e with
  | dim i =>
    simp only [WellScoped, isWellScoped, decide_eq_true_eq] at hscope
    simp [Array.getElem?_eq_getElem (by omega : i < dims.size)]
  | sym j =>
    simp only [WellScoped, isWellScoped, decide_eq_true_eq] at hscope
    simp [Array.getElem?_eq_getElem (by omega : j < syms.size)]
  | const c => simp
  | add a b iha ihb =>
    simp only [WellScoped, isWellScoped, Bool.and_eq_true] at hscope
    simp only [isDivFree, Bool.and_eq_true] at hdiv
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (iha hscope.1 hdiv.1)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (ihb hscope.2 hdiv.2)
    simp [eval_add_some hx hy]
  | mul a b iha ihb =>
    simp only [WellScoped, isWellScoped, Bool.and_eq_true] at hscope
    simp only [isDivFree, Bool.and_eq_true] at hdiv
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (iha hscope.1 hdiv.1)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (ihb hscope.2 hdiv.2)
    simp [eval_mul_some hx hy]
  | mod => simp [isDivFree] at hdiv
  | floorDiv => simp [isDivFree] at hdiv
  | ceilDiv => simp [isDivFree] at hdiv

/-! ## Division-like operations -/

/-- A `mod`, `floordiv`, or `ceildiv` has a value iff both operands do and the divisor is positive. -/
theorem evalDivLike_eq_some {f : Int → Int → Int} {a b : Option Int} {v : Int} :
    evalDivLike f a b = some v ↔ ∃ x y, a = some x ∧ b = some y ∧ 0 < y ∧ v = f x y := by
  constructor
  · intro h
    unfold evalDivLike at h
    cases a <;> cases b <;> simp at h
    rename_i x y
    exact ⟨x, y, rfl, rfl, h.1, h.2.symm⟩
  · rintro ⟨x, y, rfl, rfl, hy, rfl⟩
    simp [evalDivLike, show ¬ y ≤ 0 by omega]

/-- Exact division: if `r ∣ d` and `d ∣ x`, then `d / r` divides `x fdiv r`. -/
theorem dvd_fdiv_of_dvd {d r x : Int} (hr : r ≠ 0) (hrd : r ∣ d) (hdx : d ∣ x) :
    d / r ∣ Int.fdiv x r := by
  obtain ⟨m, rfl⟩ := hrd
  obtain ⟨k, rfl⟩ := hdx
  rw [Int.mul_ediv_cancel_left _ hr, Int.mul_assoc, Int.fdiv_eq_ediv_of_dvd ⟨m * k, rfl⟩,
    Int.mul_ediv_cancel_left _ hr]
  exact ⟨k, rfl⟩

/--
  `largestKnownDivisor` (MLIR's `getLargestKnownDivisor`) divides the value of the
  expression. The construction-time rules for `mod` and `floordiv` rely on this.
-/
theorem largestKnownDivisor_dvd {e : AffineExpr} {dims syms : Array Int} {v : Int}
    (h : e.eval dims syms = some v) : e.largestKnownDivisor ∣ v := by
  induction e generalizing v with
  | dim => simp [largestKnownDivisor]
  | sym => simp [largestKnownDivisor]
  | const c =>
    simp only [eval, Option.some.injEq] at h
    subst h
    simp only [largestKnownDivisor]
    exact Int.natAbs_dvd.mpr (Int.dvd_refl _)
  | add a b iha ihb =>
    cases ha : a.eval dims syms <;> cases hb : b.eval dims syms <;> simp [eval, ha, hb] at h
    subst h
    simp only [largestKnownDivisor]
    exact Int.dvd_add (Int.dvd_trans (Int.gcd_dvd_left _ _) (iha ha))
      (Int.dvd_trans (Int.gcd_dvd_right _ _) (ihb hb))
  | mul a b iha ihb =>
    cases ha : a.eval dims syms <;> cases hb : b.eval dims syms <;> simp [eval, ha, hb] at h
    subst h
    exact Int.mul_dvd_mul (iha ha) (ihb hb)
  | mod a b iha ihb =>
    obtain ⟨x, y, ha, hb, -, rfl⟩ := evalDivLike_eq_some.mp h
    simp only [largestKnownDivisor, modInt]
    rw [Int.emod_def]
    exact Int.dvd_sub (Int.dvd_trans (Int.gcd_dvd_left _ _) (iha ha))
      (Int.dvd_mul_of_dvd_left (Int.dvd_trans (Int.gcd_dvd_right _ _) (ihb hb)))
  | floorDiv a b iha ihb =>
    obtain ⟨x, y, ha, hb, hy, rfl⟩ := evalDivLike_eq_some.mp h
    rcases b with _ | _ | r | _ | _ | _ | _ | _ <;> simp only [largestKnownDivisor] <;>
      try exact Int.one_dvd _
    simp only [eval, Option.some.injEq] at hb
    subst hb
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [Int.natAbs_dvd]
      exact dvd_fdiv_of_dvd hc.1 (Int.dvd_of_emod_eq_zero hc.2) (iha ha)
    · exact Int.one_dvd _
  | ceilDiv a b iha ihb =>
    obtain ⟨x, y, ha, hb, hy, rfl⟩ := evalDivLike_eq_some.mp h
    rcases b with _ | _ | r | _ | _ | _ | _ | _ <;> simp only [largestKnownDivisor] <;>
      try exact Int.one_dvd _
    simp only [eval, Option.some.injEq] at hb
    subst hb
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [Int.natAbs_dvd, ceilDivInt]
      exact Int.dvd_neg.mpr
        (dvd_fdiv_of_dvd hc.1 (Int.dvd_of_emod_eq_zero hc.2) (Int.dvd_neg.mpr (iha ha)))
    · exact Int.one_dvd _

/-! ## Soundness of the construction-time simplifications

  `Refines e' e` states that wherever `e` has a value, `e'` has the same value.
  Simplification may turn an undefined expression into a defined one (e.g.
  `x * 0` into `0`), so refinement, not equality of `eval`, is the right notion.
-/

/-- `e'` refines `e`: wherever `e` has a value, `e'` has the same value. -/
def Refines (e' e : AffineExpr) : Prop :=
  ∀ dims syms v, e.eval dims syms = some v → e'.eval dims syms = some v

theorem Refines.refl (e : AffineExpr) : Refines e e := fun _ _ _ h => h

theorem Refines.trans {a b c : AffineExpr} (h1 : Refines a b) (h2 : Refines b c) : Refines a c :=
  fun d s v h => h1 d s v (h2 d s v h)

theorem eval_mul_eq_some {a b : AffineExpr} {d s : Array Int} {v : Int} :
    (mul a b).eval d s = some v ↔ ∃ x y, a.eval d s = some x ∧ b.eval d s = some y ∧ v = x * y := by
  cases ha : a.eval d s <;> cases hb : b.eval d s <;> simp [eval, ha, hb, eq_comm]

theorem eval_add_eq_some {a b : AffineExpr} {d s : Array Int} {v : Int} :
    (add a b).eval d s = some v ↔ ∃ x y, a.eval d s = some x ∧ b.eval d s = some y ∧ v = x + y := by
  cases ha : a.eval d s <;> cases hb : b.eval d s <;> simp [eval, ha, hb, eq_comm]

theorem eval_mod_eq_some {a b : AffineExpr} {d s : Array Int} {v : Int} :
    (mod a b).eval d s = some v ↔
      ∃ x y, a.eval d s = some x ∧ b.eval d s = some y ∧ 0 < y ∧ v = modInt x y :=
  evalDivLike_eq_some

theorem eval_floorDiv_eq_some {a b : AffineExpr} {d s : Array Int} {v : Int} :
    (floorDiv a b).eval d s = some v ↔
      ∃ x y, a.eval d s = some x ∧ b.eval d s = some y ∧ 0 < y ∧ v = floorDivInt x y :=
  evalDivLike_eq_some

theorem eval_ceilDiv_eq_some {a b : AffineExpr} {d s : Array Int} {v : Int} :
    (ceilDiv a b).eval d s = some v ↔
      ∃ x y, a.eval d s = some x ∧ b.eval d s = some y ∧ 0 < y ∧ v = ceilDivInt x y :=
  evalDivLike_eq_some

theorem Refines.add {a a' b b' : AffineExpr} (ha : Refines a' a) (hb : Refines b' b) :
    Refines (add a' b') (add a b) := by
  intro d s v h
  obtain ⟨x, y, hx, hy, rfl⟩ := eval_add_eq_some.mp h
  exact eval_add_eq_some.mpr ⟨x, y, ha d s x hx, hb d s y hy, rfl⟩

theorem Refines.mul {a a' b b' : AffineExpr} (ha : Refines a' a) (hb : Refines b' b) :
    Refines (mul a' b') (mul a b) := by
  intro d s v h
  obtain ⟨x, y, hx, hy, rfl⟩ := eval_mul_eq_some.mp h
  exact eval_mul_eq_some.mpr ⟨x, y, ha d s x hx, hb d s y hy, rfl⟩

theorem Refines.mod {a a' b b' : AffineExpr} (ha : Refines a' a) (hb : Refines b' b) :
    Refines (mod a' b') (mod a b) := by
  intro d s v h
  obtain ⟨x, y, hx, hy, hp, rfl⟩ := eval_mod_eq_some.mp h
  exact eval_mod_eq_some.mpr ⟨x, y, ha d s x hx, hb d s y hy, hp, rfl⟩

theorem Refines.floorDiv {a a' b b' : AffineExpr} (ha : Refines a' a) (hb : Refines b' b) :
    Refines (floorDiv a' b') (floorDiv a b) := by
  intro d s v h
  obtain ⟨x, y, hx, hy, hp, rfl⟩ := eval_floorDiv_eq_some.mp h
  exact eval_floorDiv_eq_some.mpr ⟨x, y, ha d s x hx, hb d s y hy, hp, rfl⟩

theorem Refines.ceilDiv {a a' b b' : AffineExpr} (ha : Refines a' a) (hb : Refines b' b) :
    Refines (ceilDiv a' b') (ceilDiv a b) := by
  intro d s v h
  obtain ⟨x, y, hx, hy, hp, rfl⟩ := eval_ceilDiv_eq_some.mp h
  exact eval_ceilDiv_eq_some.mpr ⟨x, y, ha d s x hx, hb d s y hy, hp, rfl⟩

/-! ### Integer facts for positive divisors -/

theorem fdiv_pos (x : Int) {y : Int} (hy : 0 < y) : Int.fdiv x y = x / y := by
  rw [Int.fdiv_eq_ediv]; simp [Int.le_of_lt hy]

theorem floor_pos (x : Int) {y : Int} (hy : 0 < y) : floorDivInt x y = x / y := fdiv_pos x hy

theorem ceil_pos (x : Int) {y : Int} (hy : 0 < y) : ceilDivInt x y = -((-x) / y) := by
  simp [ceilDivInt, fdiv_pos _ hy]

theorem mod_of_floor (x : Int) {y : Int} (hy : 0 < y) :
    x + floorDivInt x y * y * -1 = modInt x y := by
  simp only [floorDivInt, modInt, fdiv_pos _ hy, Int.emod_def]
  rw [Int.mul_neg_one, Int.mul_comm, ← Int.sub_eq_add_neg]

/-! ### Building blocks -/

theorem comm_add (a b : AffineExpr) : Refines (add b a) (add a b) := by
  intro d s v h
  obtain ⟨x, y, hx, hy, rfl⟩ := eval_add_eq_some.mp h
  exact eval_add_eq_some.mpr ⟨y, x, hy, hx, Int.add_comm _ _⟩

theorem comm_mul (a b : AffineExpr) : Refines (mul b a) (mul a b) := by
  intro d s v h
  obtain ⟨x, y, hx, hy, rfl⟩ := eval_mul_eq_some.mp h
  exact eval_mul_eq_some.mpr ⟨y, x, hy, hx, Int.mul_comm _ _⟩

theorem addNode_refines (a b : AffineExpr) : Refines (addNode a b) (add a b) := by
  unfold addNode orderCommutativeArgs
  split <;> (try split) <;> first | exact Refines.refl _ | exact comm_add _ _

theorem mulNode_refines (a b : AffineExpr) : Refines (mulNode a b) (mul a b) := by
  unfold mulNode orderCommutativeArgs
  split <;> (try split) <;> first | exact Refines.refl _ | exact comm_mul _ _

theorem coeffView_eval {e f : AffineExpr} {c : Int} (hv : coeffView e = (f, c))
    {d s : Array Int} {v : Int} (h : e.eval d s = some v) :
    ∃ vf, f.eval d s = some vf ∧ v = vf * c := by
  unfold coeffView at hv
  split at hv
  · simp only [Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv
    obtain ⟨x, y, hx, hy, rfl⟩ := eval_mul_eq_some.mp h
    simp [eval] at hy; subst hy; exact ⟨x, hx, rfl⟩
  · simp only [Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv
    exact ⟨v, h, (Int.mul_one _).symm⟩

theorem mul_const_refines (x y : Int) : Refines (const (x * y)) (mul (const x) (const y)) := by
  intro d s v h
  obtain ⟨a, b, ha, hb, rfl⟩ := eval_mul_eq_some.mp h
  simp [eval] at ha hb; subst ha hb; rfl

theorem mul_one_refines (e : AffineExpr) : Refines e (mul e (const 1)) := by
  intro d s v h
  obtain ⟨a, b, ha, hb, rfl⟩ := eval_mul_eq_some.mp h
  simp [eval] at hb; subst hb; simpa using ha

theorem mul_zero_refines (e : AffineExpr) : Refines (const 0) (mul e (const 0)) := by
  intro d s v h
  obtain ⟨a, b, ha, hb, rfl⟩ := eval_mul_eq_some.mp h
  simp [eval] at hb; subst hb; simp [eval]

theorem mul_assoc_refines (e : AffineExpr) (c1 c2 : Int) :
    Refines (mul e (const (c1 * c2))) (mul (mul e (const c1)) (const c2)) := by
  intro d s v h
  obtain ⟨xy, z, hxy, hz, rfl⟩ := eval_mul_eq_some.mp h
  obtain ⟨x, y, hx, hy, rfl⟩ := eval_mul_eq_some.mp hxy
  simp [eval] at hy hz; subst hy hz
  exact eval_mul_eq_some.mpr ⟨x, c1 * c2, hx, rfl, Int.mul_assoc _ _ _⟩

theorem mul_swap_refines (e r : AffineExpr) (c : Int) :
    Refines (mul (mul e r) (const c)) (mul (mul e (const c)) r) := by
  intro d s v h
  obtain ⟨xc, y, hxc, hy, rfl⟩ := eval_mul_eq_some.mp h
  obtain ⟨x, c', hx, hc, rfl⟩ := eval_mul_eq_some.mp hxc
  exact eval_mul_eq_some.mpr ⟨x * y, c', eval_mul_eq_some.mpr ⟨x, y, hx, hy, rfl⟩, hc,
    Int.mul_right_comm _ _ _⟩

/--
  All construction-time rules at fuel `n` refine the operation they build. The
  rules are mutually recursive, so their soundness is proved together by
  induction on the fuel (`soundAt`).
-/
structure SoundAt (n : Nat) : Prop where
  add : ∀ l r, Refines (addF n l r) (.add l r)
  trySimplifyAdd : ∀ l r e, trySimplifyAdd n l r = some e → Refines e (.add l r)
  mul : ∀ l r, Refines (mulF n l r) (.mul l r)
  floorDiv : ∀ l r, Refines (floorDivF n l r) (.floorDiv l r)
  ceilDiv : ∀ l r, Refines (ceilDivF n l r) (.ceilDiv l r)
  mod : ∀ l r, Refines (modF n l r) (.mod l r)

theorem soundAt_zero : SoundAt 0 :=
  ⟨fun _ _ => Refines.refl _, fun _ _ _ h => by simp [trySimplifyAdd] at h,
   fun _ _ => Refines.refl _, fun _ _ => Refines.refl _, fun _ _ => Refines.refl _,
   fun _ _ => Refines.refl _⟩

theorem mulF_step (n : Nat) (ih : SoundAt n) (lhs rhs : AffineExpr) :
    Refines (mulF (n + 1) lhs rhs) (.mul lhs rhs) := by
  have ihm := ih.mul
  unfold mulF
  split
  · split
    · exact mul_const_refines _ _
    · exact mulNode_refines _ _
  · split
    · exact mulNode_refines _ _
    split
    · exact (ihm rhs lhs).trans (comm_mul lhs rhs)
    split
    · rename_i h1; simp only [beq_iff_eq] at h1; subst h1; exact mul_one_refines _
    split
    · rename_i h0; simp only [beq_iff_eq] at h0; subst h0; exact mul_zero_refines _
    split
    · exact (ihm _ _).trans (mul_assoc_refines _ _ _)
    · exact ((ihm _ _).trans (Refines.mul (ihm _ _) (Refines.refl _))).trans
        (mul_swap_refines _ _ _)
    · exact mulNode_refines _ _

theorem ceilDivF_step (n : Nat) (ih : SoundAt n) (l r : AffineExpr) :
    Refines (ceilDivF (n + 1) l r) (.ceilDiv l r) := by
  intro d s v h
  have h0 := h
  obtain ⟨x, y, hx, hy, hpos, rfl⟩ := eval_ceilDiv_eq_some.mp h
  by_cases hrc : ∃ c, r = const c
  · obtain ⟨c, rfl⟩ := hrc
    simp only [eval, Option.some.injEq] at hy; subst c
    simp only [ceilDivF]
    by_cases hc : (l == const y && decide (y ≥ 1)) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, -⟩ := hc
      simp only [eval, Option.some.injEq] at hx; subst hx
      simp only [eval, ceil_pos _ hpos, Option.some.injEq]
      rw [Int.neg_ediv_of_dvd (Int.dvd_refl _), Int.ediv_self (by omega), Int.neg_neg]
    rw [ite_eq_right hc, ite_eq_right (show ¬ y = 0 by omega)]
    split
    · split
      · exact h0
      · simp only [eval, Option.some.injEq] at hx; subst hx; rfl
    by_cases h1 : y = 1
    · subst h1; rw [ite_eq_left rfl]; simp [hx, ceilDivInt]
    rw [ite_eq_right h1]
    split
    · rename_i e c _
      obtain ⟨xe, xc, he, hc', rfl⟩ := eval_mul_eq_some.mp hx
      simp only [eval, Option.some.injEq] at hc'; subst c
      split
      · rename_i hz
        apply ih.mul e (const (xc / y)) d s
        refine eval_mul_eq_some.mpr ⟨xe, xc / y, he, rfl, ?_⟩
        rw [ceil_pos _ hpos, ← Int.neg_mul, Int.mul_ediv_assoc _ (Int.dvd_of_emod_eq_zero hz),
          Int.neg_mul, Int.neg_neg]
      · exact h0
    · exact h0
  · cases r with
    | const c => exact absurd ⟨c, rfl⟩ hrc
    | _ =>
      simp only [ceilDivF]
      split
      · rename_i hc
        simp only [Bool.and_true, beq_iff_eq] at hc
        subst hc; rw [hx] at hy; cases hy
        simp only [eval, ceil_pos _ hpos, Option.some.injEq]
        rw [Int.neg_ediv_of_dvd (Int.dvd_refl _), Int.ediv_self (by omega), Int.neg_neg]
      · exact h0

theorem modF_step (n : Nat) (ih : SoundAt n) (l r : AffineExpr) :
    Refines (modF (n + 1) l r) (.mod l r) := by
  have hmod := ih.mod
  intro d s v h
  have h0 := h
  obtain ⟨x, y, hx, hy, hpos, rfl⟩ := eval_mod_eq_some.mp h
  by_cases hrc : ∃ c, r = const c
  · obtain ⟨c, rfl⟩ := hrc
    simp only [eval, Option.some.injEq] at hy; subst c
    simp only [modF]
    by_cases hc : (l == const y && decide (y ≥ 1)) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, -⟩ := hc
      simp only [eval, Option.some.injEq] at hx; subst hx
      simp [eval, modInt]
    rw [ite_eq_right hc, ite_eq_right (show ¬ y < 1 by omega)]
    split
    · simp only [eval, Option.some.injEq] at hx; subst hx; rfl
    by_cases hz : l.largestKnownDivisor % y = 0
    · rw [ite_eq_left hz]
      have := Int.dvd_trans (Int.dvd_of_emod_eq_zero hz) (largestKnownDivisor_dvd hx)
      simp [eval, modInt, Int.emod_eq_zero_of_dvd this]
    rw [ite_eq_right hz]
    split
    · rename_i a b _
      obtain ⟨xa, xb, ha, hb, rfl⟩ := eval_add_eq_some.mp hx
      by_cases hza : a.largestKnownDivisor % y = 0
      · rw [ite_eq_left hza]
        obtain ⟨k, hk⟩ := Int.dvd_trans (Int.dvd_of_emod_eq_zero hza) (largestKnownDivisor_dvd ha)
        apply hmod b (const y) d s
        refine eval_mod_eq_some.mpr ⟨xb, y, hb, rfl, hpos, ?_⟩
        simp only [modInt]; rw [hk, Int.add_comm, Int.add_mul_emod_self_left]
      rw [ite_eq_right hza]
      by_cases hzb : b.largestKnownDivisor % y = 0
      · rw [ite_eq_left hzb]
        obtain ⟨k, hk⟩ := Int.dvd_trans (Int.dvd_of_emod_eq_zero hzb) (largestKnownDivisor_dvd hb)
        apply hmod a (const y) d s
        refine eval_mod_eq_some.mpr ⟨xa, y, ha, rfl, hpos, ?_⟩
        simp only [modInt]; rw [hk, Int.add_mul_emod_self_left]
      rw [ite_eq_right hzb]
      exact h0
    · rename_i e a _
      obtain ⟨xe, ya, he, hya, hapos, rfl⟩ := eval_mod_eq_some.mp hx
      simp only [eval, Option.some.injEq] at hya; subst hya
      split
      · rename_i hc'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
        apply hmod e (const y) d s
        refine eval_mod_eq_some.mpr ⟨xe, y, he, rfl, hpos, ?_⟩
        simp only [modInt]
        exact Int.emod_emod_of_dvd _ (Int.dvd_of_emod_eq_zero hc'.2)
      · exact h0
    · exact h0
  · cases r with
    | const c => exact absurd ⟨c, rfl⟩ hrc
    | _ =>
      simp only [modF]
      split
      · rename_i hc
        simp only [Bool.and_true, beq_iff_eq] at hc
        subst hc; rw [hx] at hy; cases hy
        simp [eval, modInt]
      · exact h0




theorem floorDivF_step (n : Nat) (ih : SoundAt n) (l r : AffineExpr) :
    Refines (floorDivF (n + 1) l r) (.floorDiv l r) := by
  intro d s v h
  have h0 := h
  obtain ⟨x, y, hx, hy, hpos, rfl⟩ := eval_floorDiv_eq_some.mp h
  by_cases hrc : ∃ c, r = const c
  · obtain ⟨c, rfl⟩ := hrc
    simp only [eval, Option.some.injEq] at hy; subst c
    simp only [floorDivF]
    by_cases hc : (l == const y && decide (y ≥ 1)) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, -⟩ := hc
      simp only [eval, Option.some.injEq] at hx; subst hx
      simp only [eval, floor_pos _ hpos, Option.some.injEq]
      rw [Int.ediv_self (by omega)]
    rw [ite_eq_right hc, ite_eq_right (show ¬ y = 0 by omega)]
    split
    · split
      · exact h0
      · simp only [eval, Option.some.injEq] at hx; subst hx; rfl
    by_cases h1 : y = 1
    · subst h1; rw [ite_eq_left rfl]; simp [hx, floorDivInt]
    rw [ite_eq_right h1]
    split
    · rename_i e c _
      obtain ⟨xe, xc, he, hc', rfl⟩ := eval_mul_eq_some.mp hx
      simp only [eval, Option.some.injEq] at hc'; subst c
      split
      · rename_i hz
        apply ih.mul e (const (xc / y)) d s
        refine eval_mul_eq_some.mpr ⟨xe, xc / y, he, rfl, ?_⟩
        rw [floor_pos _ hpos, Int.mul_ediv_assoc _ (Int.dvd_of_emod_eq_zero hz)]
      · exact h0
    · rename_i a b _
      obtain ⟨xa, xb, ha, hb, rfl⟩ := eval_add_eq_some.mp hx
      split
      · rename_i hz
        have hfa := ih.floorDiv a (const y) d s (xa / y)
          (eval_floorDiv_eq_some.mpr ⟨xa, y, ha, rfl, hpos, (floor_pos _ hpos).symm⟩)
        have hfb := ih.floorDiv b (const y) d s (xb / y)
          (eval_floorDiv_eq_some.mpr ⟨xb, y, hb, rfl, hpos, (floor_pos _ hpos).symm⟩)
        apply ih.add _ _ d s
        refine eval_add_eq_some.mpr ⟨xa / y, xb / y, hfa, hfb, ?_⟩
        rw [floor_pos _ hpos]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hz
        rcases hz with hz | hz
        · exact Int.add_ediv_of_dvd_left
            (Int.dvd_trans (Int.dvd_of_emod_eq_zero hz) (largestKnownDivisor_dvd ha))
        · exact Int.add_ediv_of_dvd_right
            (Int.dvd_trans (Int.dvd_of_emod_eq_zero hz) (largestKnownDivisor_dvd hb))
      · exact h0
    · exact h0
  · cases r with
    | const c => exact absurd ⟨c, rfl⟩ hrc
    | _ =>
      simp only [floorDivF]
      split
      · rename_i hc
        simp only [Bool.and_true, beq_iff_eq] at hc
        subst hc; rw [hx] at hy; cases hy
        simp only [eval, floor_pos _ hpos, Option.some.injEq]
        rw [Int.ediv_self (by omega)]
      · exact h0



theorem add_const_refines (x y : Int) : Refines (const (x + y)) (add (const x) (const y)) := by
  intro d s v h
  obtain ⟨a, b, ha, hb, rfl⟩ := eval_add_eq_some.mp h
  simp [eval] at ha hb; subst ha hb; rfl

theorem add_zero_refines (e : AffineExpr) : Refines e (add e (const 0)) := by
  intro d s v h
  obtain ⟨a, b, ha, hb, rfl⟩ := eval_add_eq_some.mp h
  simp [eval] at hb; subst hb; simpa using ha

theorem add_assoc_const (e : AffineExpr) (c1 c2 : Int) :
    Refines (add e (const (c1 + c2))) (add (add e (const c1)) (const c2)) := by
  intro d s v h
  obtain ⟨xy, z, hxy, hz, rfl⟩ := eval_add_eq_some.mp h
  obtain ⟨x, y, hx, hy, rfl⟩ := eval_add_eq_some.mp hxy
  simp [eval] at hy hz; subst hy hz
  exact eval_add_eq_some.mpr ⟨x, c1 + c2, hx, rfl, Int.add_assoc _ _ _⟩

theorem add_swap_const (e r : AffineExpr) (c : Int) :
    Refines (add (add e r) (const c)) (add (add e (const c)) r) := by
  intro d s v h
  obtain ⟨xc, y, hxc, hy, rfl⟩ := eval_add_eq_some.mp h
  obtain ⟨x, c', hx, hc, rfl⟩ := eval_add_eq_some.mp hxc
  exact eval_add_eq_some.mpr ⟨x + y, c', eval_add_eq_some.mpr ⟨x, y, hx, hy, rfl⟩, hc,
    Int.add_right_comm _ _ _⟩

theorem add_assoc_right (a b r : AffineExpr) : Refines (add a (add b r)) (add (add a b) r) := by
  intro d s v h
  obtain ⟨xy, z, hxy, hz, rfl⟩ := eval_add_eq_some.mp h
  obtain ⟨x, y, hx, hy, rfl⟩ := eval_add_eq_some.mp hxy
  exact eval_add_eq_some.mpr ⟨x, y + z, hx, eval_add_eq_some.mpr ⟨y, z, hy, hz, rfl⟩,
    Int.add_assoc _ _ _⟩

theorem coeff_merge {l r : AffineExpr} (h : (coeffView l).1 = (coeffView r).1) :
    Refines (mul (coeffView l).1 (const ((coeffView l).2 + (coeffView r).2))) (add l r) := by
  intro d s v hv
  obtain ⟨x, y, hx, hy, rfl⟩ := eval_add_eq_some.mp hv
  obtain ⟨vf, hvf, rfl⟩ := coeffView_eval (show coeffView l = ((coeffView l).1, (coeffView l).2)
    from rfl) hx
  obtain ⟨vf', hvf', rfl⟩ := coeffView_eval (show coeffView r = ((coeffView l).1, (coeffView r).2)
    by rw [h]) hy
  rw [hvf] at hvf'; cases hvf'
  exact eval_mul_eq_some.mpr ⟨vf, _, hvf, rfl, (Int.mul_add _ _ _).symm⟩

theorem mod_rule1 (l q : AffineExpr) :
    Refines (mod l q) (add l (mul (mul (floorDiv l q) q) (const (-1)))) := by
  intro d s v h
  obtain ⟨x, t, hx, ht, rfl⟩ := eval_add_eq_some.mp h
  obtain ⟨kq, m, hkq, hm, rfl⟩ := eval_mul_eq_some.mp ht
  obtain ⟨k, qv, hk, hq, rfl⟩ := eval_mul_eq_some.mp hkq
  obtain ⟨x', qv', hx', hq', hpos, rfl⟩ := eval_floorDiv_eq_some.mp hk
  rw [hx] at hx'; cases hx'
  rw [hq] at hq'; cases hq'
  simp [eval] at hm; subst hm
  exact eval_mod_eq_some.mpr ⟨x, qv, hx, hq, hpos, mod_of_floor x hpos⟩

theorem mod_rule2 (l rr : AffineExpr) (c : Int)
    (hrr : ∀ d s w, rr.eval d s = some w → c = -w) :
    Refines (mod l (const c)) (add l (mul (floorDiv l (const c)) rr)) := by
  intro d s v h
  obtain ⟨x, t, hx, ht, rfl⟩ := eval_add_eq_some.mp h
  obtain ⟨q, w, hq, hw, rfl⟩ := eval_mul_eq_some.mp ht
  obtain ⟨x', c', hx', hc', hpos, rfl⟩ := eval_floorDiv_eq_some.mp hq
  rw [hx] at hx'; cases hx'
  simp [eval] at hc'; subst hc'
  have hcw := hrr d s w hw
  refine eval_mod_eq_some.mpr ⟨x, c, hx, rfl, hpos, ?_⟩
  rw [← mod_of_floor x hpos, show w = -c by omega, Int.mul_assoc, Int.mul_neg_one]

theorem mod_last1 {n : Nat} (ih : SoundAt n) {l a q rl rr : AffineExpr}
    (hrr : (rr == const (-1)) = true) (hc : (q == rl && l == a) = true) :
    Refines (modF n l rl) (add l (mul (mul (floorDiv a q) rl) rr)) := by
  simp only [beq_iff_eq] at hrr; subst hrr
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  exact (ih.mod _ _).trans (mod_rule1 _ _)

theorem mod_last2 {n : Nat} (ih : SoundAt n) {l ll rl rr : AffineExpr}
    (hc : (rl.isPosConst && l == ll && rl == mulF n rr (const (-1))) = true) :
    Refines (modF n l rl) (add l (mul (floorDiv ll rl) rr)) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨h1, rfl⟩, h3⟩ := hc
  cases rl with
  | const c =>
    have hrr : ∀ d s w, rr.eval d s = some w → c = -w := fun d s w hw => by
      have := ih.mul rr (const (-1)) d s (w * -1) (eval_mul_eq_some.mpr ⟨w, -1, hw, rfl, rfl⟩)
      rw [← h3] at this; simp [eval] at this; omega
    exact (ih.mod _ _).trans (mod_rule2 _ _ c hrr)
  | _ => simp [isPosConst] at h1

theorem add_last_rule {n : Nat} (ih : SoundAt n) {a b r s' : AffineExpr}
    (hs : trySimplifyAdd n b r = some s') : Refines (addF n a s') (add (add a b) r) :=
  (ih.add a s').trans ((Refines.add (Refines.refl a) (ih.trySimplifyAdd b r s' hs)).trans (add_assoc_right _ _ _))

theorem trySimplifyAdd_step (n : Nat) (ih : SoundAt n) (l r e : AffineExpr)
    (he : trySimplifyAdd (n + 1) l r = some e) : Refines e (add l r) := by
  unfold trySimplifyAdd at he
  split at he
  · split at he
    · cases he; exact add_const_refines _ _
    · cases he
  · split at he
    · cases he; exact (ih.add r l).trans (comm_add l r)
    split at he
    · rename_i h0; cases he; simp only [beq_iff_eq] at h0; subst h0; exact add_zero_refines _
    split at he
    · cases he; exact (ih.add _ _).trans (add_assoc_const _ _ _)
    split at he
    · rename_i hcv; cases he; simp only [beq_iff_eq] at hcv
      exact (ih.mul _ _).trans (coeff_merge hcv)
    split at he
    · cases he
      exact ((ih.add _ _).trans (Refines.add (ih.add _ _) (Refines.refl _))).trans
        (add_swap_const _ _ _)
    split at he
    · split at he
      · split at he
        · split at he
          · split at he
            · cases he; exact mod_last1 ih (by assumption) (by assumption)
            · cases he
          · cases he
        · cases he
      · split at he
        · cases he; exact mod_last2 ih (by assumption)
        · split at he
          · obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp he; exact add_last_rule ih hs
          · cases he
      · cases he
    · cases he

theorem addF_step (n : Nat) (ih : SoundAt n) (l r : AffineExpr) :
    Refines (addF (n + 1) l r) (add l r) := by
  unfold addF
  split
  · rename_i e he; exact ih.trySimplifyAdd l r e he
  · exact addNode_refines _ _


theorem soundAt_succ (n : Nat) (ih : SoundAt n) : SoundAt (n + 1) :=
  ⟨addF_step n ih, trySimplifyAdd_step n ih, mulF_step n ih, floorDivF_step n ih,
   ceilDivF_step n ih, modF_step n ih⟩

/-- Every construction-time rule, at any fuel, refines the operation it builds. -/
theorem soundAt (n : Nat) : SoundAt n := by
  induction n with
  | zero => exact soundAt_zero
  | succ n ih => exact soundAt_succ n ih

/-- `simplify` (the parser's simplification) refines the original expression. -/
theorem simplify_refines (e : AffineExpr) : Refines e.simplify e := by
  induction e with
  | add a b iha ihb =>
    simp only [simplify, mkAdd]
    exact ((soundAt _).add _ _).trans (Refines.add iha ihb)
  | mul a b iha ihb =>
    simp only [simplify, mkMul]
    exact ((soundAt _).mul _ _).trans (Refines.mul iha ihb)
  | mod a b iha ihb =>
    simp only [simplify, mkMod]
    exact ((soundAt _).mod _ _).trans (Refines.mod iha ihb)
  | floorDiv a b iha ihb =>
    simp only [simplify, mkFloorDiv]
    exact ((soundAt _).floorDiv _ _).trans (Refines.floorDiv iha ihb)
  | ceilDiv a b iha ihb =>
    simp only [simplify, mkCeilDiv]
    exact ((soundAt _).ceilDiv _ _).trans (Refines.ceilDiv iha ihb)
  | dim => exact Refines.refl _
  | sym => exact Refines.refl _
  | const => exact Refines.refl _

/-- Simplification preserves the value of every expression that has one. -/
theorem eval_simplify {e : AffineExpr} {dims syms : Array Int} {v : Int}
    (h : e.eval dims syms = some v) : e.simplify.eval dims syms = some v :=
  simplify_refines e dims syms v h

/-! ## Substitution and renaming -/

/-- Renaming binders is evaluation at renamed binder values. -/
theorem eval_rename (e : AffineExpr) (fd fs : Nat → Nat) {dims syms dims' syms' : Array Int}
    (hd : ∀ i, dims[fd i]? = dims'[i]?) (hs : ∀ j, syms[fs j]? = syms'[j]?) :
    (e.rename fd fs).eval dims syms = e.eval dims' syms' := by
  induction e with
  | dim i => exact hd i
  | sym j => exact hs j
  | const c => rfl
  | add a b iha ihb => simp only [rename, eval, iha, ihb]
  | mul a b iha ihb => simp only [rename, eval, iha, ihb]
  | mod a b iha ihb => simp only [rename, eval, iha, ihb]
  | floorDiv a b iha ihb => simp only [rename, eval, iha, ihb]
  | ceilDiv a b iha ihb => simp only [rename, eval, iha, ihb]

/-- Shifting the symbols by `pre.size` is evaluation with the symbol values `pre` prepended. -/
theorem eval_shiftSymbols (e : AffineExpr) (pre : Array Int) (dims syms : Array Int) :
    (e.shiftSymbols pre.size).eval dims (pre ++ syms) = e.eval dims syms := by
  unfold shiftSymbols
  apply eval_rename
  · intro i; rfl
  · intro j
    simp [Array.getElem?_append_right]

/-- Shifting the dimensions by `pre.size` is evaluation with the dimension values `pre` prepended. -/
theorem eval_shiftDims (e : AffineExpr) (pre : Array Int) (dims syms : Array Int) :
    (e.shiftDims pre.size).eval (pre ++ dims) syms = e.eval dims syms := by
  unfold shiftDims
  apply eval_rename
  · intro i
    simp [Array.getElem?_append_right]
  · intro j; rfl

/--
  Substitution lemma: if every binder value at `(dims', syms')` is the value of its
  replacement at `(dims, syms)`, then the substituted expression has, at
  `(dims, syms)`, every value the original expression has at `(dims', syms')`.
-/
theorem eval_replaceDimsAndSymbols {e : AffineExpr} {dimRepl symRepl : Array AffineExpr}
    {dims syms dims' syms' : Array Int}
    (hd : ∀ i y, dims'[i]? = some y → (dimRepl[i]?.getD (dim i)).eval dims syms = some y)
    (hs : ∀ j y, syms'[j]? = some y → (symRepl[j]?.getD (sym j)).eval dims syms = some y)
    {v : Int} (h : e.eval dims' syms' = some v) :
    (e.replaceDimsAndSymbols dimRepl symRepl).eval dims syms = some v := by
  induction e generalizing v with
  | dim i => exact hd i v h
  | sym j => exact hs j v h
  | const c => exact h
  | add a b iha ihb =>
    obtain ⟨x, y, hx, hy, rfl⟩ := eval_add_eq_some.mp h
    exact eval_add_eq_some.mpr ⟨x, y, iha hx, ihb hy, rfl⟩
  | mul a b iha ihb =>
    obtain ⟨x, y, hx, hy, rfl⟩ := eval_mul_eq_some.mp h
    exact eval_mul_eq_some.mpr ⟨x, y, iha hx, ihb hy, rfl⟩
  | mod a b iha ihb =>
    obtain ⟨x, y, hx, hy, hp, rfl⟩ := eval_mod_eq_some.mp h
    exact eval_mod_eq_some.mpr ⟨x, y, iha hx, ihb hy, hp, rfl⟩
  | floorDiv a b iha ihb =>
    obtain ⟨x, y, hx, hy, hp, rfl⟩ := eval_floorDiv_eq_some.mp h
    exact eval_floorDiv_eq_some.mpr ⟨x, y, iha hx, ihb hy, hp, rfl⟩
  | ceilDiv a b iha ihb =>
    obtain ⟨x, y, hx, hy, hp, rfl⟩ := eval_ceilDiv_eq_some.mp h
    exact eval_ceilDiv_eq_some.mpr ⟨x, y, iha hx, ihb hy, hp, rfl⟩

/--
  Substituting dimensions: if every value in `ys` is the value of its replacement
  at `(dims, syms)`, and `syms` extends `syms'`, then the substituted expression has,
  at `(dims, syms)`, every value the original expression has at `(ys, syms')`.
-/
theorem eval_substDims {e : AffineExpr} {repl : Array AffineExpr} {dims syms ys syms' : Array Int}
    (hrepl : ∀ i y, ys[i]? = some y → (repl[i]?.getD (dim i)).eval dims syms = some y)
    (hsyms : ∀ (j : Nat) (y : Int), syms'[j]? = some y → syms[j]? = some y)
    {v : Int} (h : e.eval ys syms' = some v) : (e.substDims repl).eval dims syms = some v :=
  eval_replaceDimsAndSymbols hrepl (fun j y hj => by simpa using hsyms j y hj) h

/-! ## Total evaluation -/

/-- Wherever `eval` has a value, `eval'` computes the same value. -/
theorem eval'_eq_of_eval_eq_some {nd ns : Nat} (e : AffineExpr) (h : e.WellScoped nd ns)
    (d : Vector Int nd) (s : Vector Int ns) {v : Int}
    (hv : e.eval d.toArray s.toArray = some v) : e.eval' h d s = v := by
  induction e generalizing v with
  | dim i =>
    have hi : i < d.toArray.size := by simpa using h.dim_lt
    rw [eval_dim, Array.getElem?_eq_getElem hi, Option.some.injEq] at hv
    simpa [eval'] using hv
  | sym j =>
    have hj : j < s.toArray.size := by simpa using h.sym_lt
    rw [eval_sym, Array.getElem?_eq_getElem hj, Option.some.injEq] at hv
    simpa [eval'] using hv
  | const c =>
    rw [eval_const, Option.some.injEq] at hv
    simpa [eval'] using hv
  | add a b iha ihb =>
    obtain ⟨x, y, hx, hy, rfl⟩ := eval_add_eq_some.mp hv
    simp only [eval']
    rw [iha _ hx, ihb _ hy]
  | mul a b iha ihb =>
    obtain ⟨x, y, hx, hy, rfl⟩ := eval_mul_eq_some.mp hv
    simp only [eval']
    rw [iha _ hx, ihb _ hy]
  | mod a b iha ihb =>
    obtain ⟨x, y, hx, hy, -, rfl⟩ := eval_mod_eq_some.mp hv
    simp only [eval']
    rw [iha _ hx, ihb _ hy]
  | floorDiv a b iha ihb =>
    obtain ⟨x, y, hx, hy, -, rfl⟩ := eval_floorDiv_eq_some.mp hv
    simp only [eval']
    rw [iha _ hx, ihb _ hy]
  | ceilDiv a b iha ihb =>
    obtain ⟨x, y, hx, hy, -, rfl⟩ := eval_ceilDiv_eq_some.mp hv
    simp only [eval']
    rw [iha _ hx, ihb _ hy]

/--
  For a well-scoped expression without divisions, `eval` always has a value, and
  it is `eval'`.
-/
theorem eval_eq_some_eval' {nd ns : Nat} (e : AffineExpr) (h : e.WellScoped nd ns)
    (hdiv : e.isDivFree) (d : Vector Int nd) (s : Vector Int ns) :
    e.eval d.toArray s.toArray = some (e.eval' h d s) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
    (eval_isSome_of_wellScoped (dims := d.toArray) (syms := s.toArray) h hdiv
      (by simp) (by simp))
  rw [hv, eval'_eq_of_eval_eq_some e h d s hv]

/-! ## Values of flat expressions

  The semantics of `FlatExpr`, used to prove `simplifyFull` sound: a flat
  expression is the linear combination `Σ coeffs[j] * vals j + Σ locals[i] * lv i +
  const`, where `vals` gives the values of the dimensions and symbols and `lv` the
  values of the local variables.
-/

namespace FlatExpr

/-! ### Finite sums -/

/-- `f 0 + … + f (n - 1)`. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun j => f j + g j) = sumTo n f + sumTo n g := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih]; omega

theorem sumTo_mul (n : Nat) (c : Int) (f : Nat → Int) :
    sumTo n (fun j => f j * c) = sumTo n f * c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih, Int.add_mul]

theorem sumTo_congr {n : Nat} {f g : Nat → Int} (h : ∀ j, j < n → f j = g j) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem sumTo_zero (n : Nat) : sumTo n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih, Int.add_zero]

theorem sumTo_zero_tail {n m : Nat} {f : Nat → Int} (hnm : n ≤ m)
    (h : ∀ j, n ≤ j → f j = 0) : sumTo m f = sumTo n f := by
  induction m with
  | zero => obtain rfl : n = 0 := by omega
            rfl
  | succ m ih =>
    by_cases hm : n ≤ m
    · simp only [sumTo]; rw [ih hm, h m hm, Int.add_zero]
    · obtain rfl : n = m + 1 := by omega
      rfl

theorem sumTo_single {n i : Nat} (hi : i < n) (x : Int) :
    sumTo n (fun j => if j = i then x else 0) = x := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases h : i < n
    · rw [ih h, ite_eq_right (by omega), Int.add_zero]
    · obtain rfl : i = n := by omega
      rw [sumTo_congr (g := fun _ => 0) (fun j hj => ite_eq_right (by omega)), sumTo_zero,
        ite_eq_left rfl, Int.zero_add]

theorem dvd_sumTo {n : Nat} {d : Int} {f : Nat → Int} (h : ∀ j, j < n → d ∣ f j) :
    d ∣ sumTo n f := by
  induction n with
  | zero => exact Int.dvd_zero d
  | succ n ih => exact Int.dvd_add (ih (fun j hj => h j (by omega))) (h n (by omega))

/-! ### Dot products -/

/-- `Σ a[j] * v j`. -/
def dot (a : Array Int) (v : Nat → Int) : Int := sumTo a.size (fun j => a.getD j 0 * v j)

theorem getD_eq_zero_of_size_le {a : Array Int} {j : Nat} (h : a.size ≤ j) : a.getD j 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]; rfl

theorem dot_eq_sumTo {a : Array Int} {v : Nat → Int} {n : Nat} (hn : a.size ≤ n) :
    dot a v = sumTo n (fun j => a.getD j 0 * v j) :=
  (sumTo_zero_tail hn (fun j hj => by rw [getD_eq_zero_of_size_le hj, Int.zero_mul])).symm

theorem dot_congr {a : Array Int} {v w : Nat → Int} (h : ∀ j, j < a.size → v j = w j) :
    dot a v = dot a w := by
  unfold dot; exact sumTo_congr (fun j hj => by rw [h j hj])

theorem dot_eq_zero {a : Array Int} {v : Nat → Int} (h : ∀ j, a.getD j 0 = 0) : dot a v = 0 := by
  unfold dot
  rw [sumTo_congr (g := fun _ => 0) (fun j _ => by rw [h j, Int.zero_mul]), sumTo_zero]

theorem dvd_getD_of_mem {a : Array Int} {d : Int} (h : ∀ x ∈ a, d ∣ x) (j : Nat) :
    d ∣ a.getD j 0 := by
  by_cases hj : j < a.size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]
    exact h _ (Array.getElem_mem hj)
  · rw [getD_eq_zero_of_size_le (by omega)]; exact Int.dvd_zero d

theorem dvd_dot {a : Array Int} {d : Int} (h : ∀ j, d ∣ a.getD j 0) (v : Nat → Int) :
    d ∣ dot a v :=
  dvd_sumTo (fun j _ => Int.dvd_mul_of_dvd_left (h j))

theorem getD_zipPad_add (a b : Array Int) (j : Nat) :
    (zipPad (· + ·) a b).getD j 0 = a.getD j 0 + b.getD j 0 := by
  by_cases hj : j < max a.size b.size
  · simp [zipPad, Array.getD_eq_getD_getElem?, hj]
  · simp only [Nat.not_lt, Nat.max_le] at hj
    rw [getD_eq_zero_of_size_le (by simp [zipPad]; omega), getD_eq_zero_of_size_le hj.1,
      getD_eq_zero_of_size_le hj.2]
    rfl

theorem dot_zipPad_add (a b : Array Int) (v : Nat → Int) :
    dot (zipPad (· + ·) a b) v = dot a v + dot b v := by
  rw [dot_eq_sumTo (n := max a.size b.size) (by simp [zipPad]),
    dot_eq_sumTo (n := max a.size b.size) (Nat.le_max_left _ _),
    dot_eq_sumTo (n := max a.size b.size) (Nat.le_max_right _ _), ← sumTo_add]
  exact sumTo_congr (fun j _ => by rw [getD_zipPad_add, Int.add_mul])

theorem getD_map_mul (a : Array Int) (c : Int) (j : Nat) :
    (a.map (· * c)).getD j 0 = a.getD j 0 * c := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[j]? <;> simp

theorem getD_map_div (a : Array Int) (g : Int) (j : Nat) :
    (a.map (· / g)).getD j 0 = a.getD j 0 / g := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[j]? <;> simp

theorem dot_map_mul (a : Array Int) (c : Int) (v : Nat → Int) :
    dot (a.map (· * c)) v = dot a v * c := by
  unfold dot
  rw [Array.size_map, ← sumTo_mul]
  exact sumTo_congr (fun j _ => by rw [getD_map_mul, Int.mul_right_comm])

theorem dot_map_div {a : Array Int} {g : Int} (hg : ∀ j, g ∣ a.getD j 0) (v : Nat → Int) :
    dot (a.map (· / g)) v * g = dot a v := by
  unfold dot
  rw [Array.size_map, ← sumTo_mul]
  exact sumTo_congr (fun j _ => by
    rw [getD_map_div, Int.mul_right_comm, Int.ediv_mul_cancel (hg j)])

theorem getD_push_replicate (i j : Nat) (c : Int) :
    ((Array.replicate i (0 : Int)).push c).getD j 0 = if j = i then c else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_replicate]
  by_cases h : j = i
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h, Array.getElem?_replicate]
    split <;> rfl

theorem dot_single (i : Nat) (c : Int) (v : Nat → Int) :
    dot ((Array.replicate i (0 : Int)).push c) v = c * v i := by
  unfold dot
  rw [Array.size_push, Array.size_replicate,
    sumTo_congr (g := fun j => if j = i then c * v i else 0) (fun j _ => by
      rw [getD_push_replicate]; split
      · rename_i h; subst h; rfl
      · exact Int.zero_mul _)]
  exact sumTo_single (by omega) _

theorem getD_replicate_zero (n j : Nat) : (Array.replicate n (0 : Int)).getD j 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-! ### Values -/

/-- The value of a flat expression, with binder values `vals` and local values `lv`. -/
def val (vals lv : Nat → Int) (f : FlatExpr) : Int :=
  dot f.coeffs vals + dot f.locals lv + f.const

theorem val_add (vals lv : Nat → Int) (a b : FlatExpr) :
    (a.add b).val vals lv = a.val vals lv + b.val vals lv := by
  simp only [val, add, dot_zipPad_add]; omega

theorem val_scale (vals lv : Nat → Int) (c : Int) (f : FlatExpr) :
    (f.scale c).val vals lv = f.val vals lv * c := by
  simp only [val, scale, dot_map_mul, Int.add_mul]

theorem val_divExact (vals lv : Nat → Int) {g : Int} {f : FlatExpr}
    (hc : ∀ j, g ∣ f.coeffs.getD j 0) (hl : ∀ j, g ∣ f.locals.getD j 0) (hk : g ∣ f.const) :
    (f.divExact g).val vals lv * g = f.val vals lv := by
  simp only [val, divExact, Int.add_mul, dot_map_div hc, dot_map_div hl, Int.ediv_mul_cancel hk]

theorem val_addLocal (vals lv : Nat → Int) (i : Nat) (c : Int) (f : FlatExpr) :
    (f.addLocal i c).val vals lv = f.val vals lv + c * lv i := by
  simp only [val, addLocal, dot_zipPad_add, dot_single]; omega

theorem val_zero (vals lv : Nat → Int) (n : Nat) : (zero n).val vals lv = 0 := by
  show dot (Array.replicate n 0) vals + dot #[] lv + 0 = 0
  rw [dot_eq_zero (getD_replicate_zero n)]
  simp [dot, sumTo]

theorem getD_eq_zero_of_all {a : Array Int} (h : a.all (· == 0) = true) (j : Nat) :
    a.getD j 0 = 0 := by
  rw [Array.all_eq_true_iff_forall_mem] at h
  by_cases hj : j < a.size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
    simpa using h _ (Array.getElem_mem hj)
  · exact getD_eq_zero_of_size_le (by omega)

theorem val_of_isConst {vals lv : Nat → Int} {f : FlatExpr} {r : Int} (h : f.isConst? = some r) :
    f.val vals lv = r := by
  unfold isConst? at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    simp [val, dot_eq_zero (getD_eq_zero_of_all hc.1), dot_eq_zero (getD_eq_zero_of_all hc.2)]
  · cases h

theorem mem_allCoeffs {f : FlatExpr} {x : Int} :
    x ∈ f.allCoeffs ↔ x ∈ f.coeffs ∨ x ∈ f.locals ∨ x = f.const := by
  simp [allCoeffs]

/-- If `d` divides every coefficient, it divides the value. -/
theorem dvd_val {vals lv : Nat → Int} {f : FlatExpr} {d : Int} (h : ∀ x ∈ f.allCoeffs, d ∣ x) :
    d ∣ f.val vals lv :=
  Int.dvd_add (Int.dvd_add
    (dvd_dot (dvd_getD_of_mem fun x hx => h x (mem_allCoeffs.mpr (.inl hx))) _)
    (dvd_dot (dvd_getD_of_mem fun x hx => h x (mem_allCoeffs.mpr (.inr (.inl hx)))) _))
    (h _ (mem_allCoeffs.mpr (.inr (.inr rfl))))

theorem foldl_gcd_dvd : ∀ (l : List Int) (g0 : Nat),
    l.foldl (fun g x => Nat.gcd g x.natAbs) g0 ∣ g0 ∧
      ∀ x ∈ l, l.foldl (fun g x => Nat.gcd g x.natAbs) g0 ∣ x.natAbs
  | [], g0 => by simp
  | x :: l, g0 => by
    obtain ⟨h1, h2⟩ := foldl_gcd_dvd l (Nat.gcd g0 x.natAbs)
    refine ⟨Nat.dvd_trans h1 (Nat.gcd_dvd_left _ _), fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.dvd_trans h1 (Nat.gcd_dvd_right _ _)
    · exact h2 y hy

/-- `gcdWith n f` divides `n` and every coefficient of `f`. -/
theorem gcdWith_dvd (n : Nat) (f : FlatExpr) :
    f.gcdWith n ∣ n ∧ ∀ x ∈ f.allCoeffs, ((f.gcdWith n : Nat) : Int) ∣ x := by
  unfold gcdWith
  rw [← Array.foldl_toList]
  obtain ⟨h1, h2⟩ := foldl_gcd_dvd f.allCoeffs.toList n
  exact ⟨h1, fun x hx => Int.ofNat_dvd_left.mpr (h2 x (Array.mem_def.mp hx))⟩

end FlatExpr

/-! ## Soundness of `simplifyFull` -/

/-! ### Evaluation of the construction-time builders -/

theorem eval_mkAdd {a b : AffineExpr} {d s : Array Int} {x y : Int}
    (ha : a.eval d s = some x) (hb : b.eval d s = some y) : (mkAdd a b).eval d s = some (x + y) :=
  (soundAt _).add a b d s _ (eval_add_eq_some.mpr ⟨x, y, ha, hb, rfl⟩)

theorem eval_mkMul {a b : AffineExpr} {d s : Array Int} {x y : Int}
    (ha : a.eval d s = some x) (hb : b.eval d s = some y) : (mkMul a b).eval d s = some (x * y) :=
  (soundAt _).mul a b d s _ (eval_mul_eq_some.mpr ⟨x, y, ha, hb, rfl⟩)

theorem eval_mkFloorDiv {a : AffineExpr} {d s : Array Int} {x r : Int} (hr : 0 < r)
    (ha : a.eval d s = some x) : (mkFloorDiv a (const r)).eval d s = some (floorDivInt x r) :=
  (soundAt _).floorDiv a _ d s _ (eval_floorDiv_eq_some.mpr ⟨x, r, ha, rfl, hr, rfl⟩)

theorem eval_mkCeilDiv {a : AffineExpr} {d s : Array Int} {x r : Int} (hr : 0 < r)
    (ha : a.eval d s = some x) : (mkCeilDiv a (const r)).eval d s = some (ceilDivInt x r) :=
  (soundAt _).ceilDiv a _ d s _ (eval_ceilDiv_eq_some.mpr ⟨x, r, ha, rfl, hr, rfl⟩)

namespace FlatExpr

/-- The fold used by `toExpr` adds `Σ g j * xv j` to the accumulated value. -/
theorem foldl_range_eval {d s : Array Int} (g : Nat → Int) (xs : Nat → AffineExpr)
    (xv : Nat → Int) : ∀ (n : Nat), (∀ j, j < n → (xs j).eval d s = some (xv j)) →
    ∀ {e : AffineExpr} {acc : Int}, e.eval d s = some acc →
    ((List.range n).foldl (fun e j =>
        let c := g j
        if c != 0 then mkAdd e (mkMul (xs j) (AffineExpr.const c)) else e) e).eval d s =
      some (acc + sumTo n (fun j => g j * xv j))
  | 0, _, e, acc, he => by simpa [sumTo] using he
  | n + 1, hx, e, acc, he => by
    rw [List.range_succ, List.foldl_append]
    have ih := foldl_range_eval g xs xv n (fun j hj => hx j (by omega)) he
    simp only [List.foldl_cons, List.foldl_nil, sumTo]
    split
    · rw [eval_mkAdd ih (eval_mkMul (hx n (by omega)) (eval_const _ d s)), Int.mul_comm (xv n),
        Int.add_assoc]
    · rename_i hc
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hc
      rw [ih, hc, Int.zero_mul, Int.add_zero]

/-- The binder expression `toExpr` uses for coefficient position `j`. -/
def binderExpr (nd j : Nat) : AffineExpr := if j < nd then .dim j else .sym (j - nd)

/--
  `toExpr` evaluates to the value of the flat expression, given the values of the
  binders and of the local variables.
-/
theorem eval_toExpr {nd : Nat} {ls : Array AffineExpr} {f : FlatExpr} {d s : Array Int}
    {vals lv : Nat → Int}
    (hv : ∀ j, j < f.coeffs.size → (binderExpr nd j).eval d s = some (vals j))
    (hl : ∀ j, j < f.locals.size → (ls.getD j (AffineExpr.const 0)).eval d s = some (lv j)) :
    (f.toExpr nd ls).eval d s = some (f.val vals lv) := by
  have h1 := foldl_range_eval (d := d) (s := s) (fun j => f.coeffs.getD j 0) (binderExpr nd) vals
    f.coeffs.size hv (e := AffineExpr.const 0) (acc := 0) rfl
  have h2 := foldl_range_eval (d := d) (s := s) (fun j => f.locals.getD j 0)
    (fun j => ls.getD j (AffineExpr.const 0)) lv f.locals.size hl h1
  unfold toExpr
  simp only [binderExpr] at h2
  split
  · rw [eval_mkAdd h2 (eval_const _ d s)]
    simp only [val, dot, Int.zero_add]
  · rename_i hk
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hk
    rw [h2]
    simp only [val, dot, Int.zero_add, hk, Int.add_zero]

theorem size_zipPad (op : Int → Int → Int) (a b : Array Int) :
    (zipPad op a b).size = max a.size b.size := by
  simp [zipPad]

theorem val_congr_lv {vals lv lv' : Nat → Int} {f : FlatExpr}
    (h : ∀ j, j < f.locals.size → lv j = lv' j) : f.val vals lv = f.val vals lv' := by
  simp only [val, dot_congr h]

theorem getD_set_replicate {n i : Nat} (hi : i < n) (c : Int) (j : Nat) :
    ((Array.replicate n (0 : Int)).set! i c).getD j 0 = if j = i then c else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    Array.getElem?_replicate]
  by_cases h : j = i
  · subst h; simp [hi]
  · have h' : ¬ i = j := fun e => h e.symm
    simp only [h, h', ↓reduceIte]
    split <;> rfl

theorem dot_set_replicate {n i : Nat} (hi : i < n) (c : Int) (v : Nat → Int) :
    dot ((Array.replicate n (0 : Int)).set! i c) v = c * v i := by
  unfold dot
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, Array.size_replicate,
    sumTo_congr (g := fun j => if j = i then c * v i else 0) (fun j _ => by
      rw [← Array.set!_eq_setIfInBounds, getD_set_replicate hi]
      split <;> simp_all)]
  exact sumTo_single hi _

end FlatExpr

/-! ### Soundness of the flattener -/

/-- `b` extends `a`: it has every entry of `a` at the same position. -/
def Ext (a b : Array AffineExpr) : Prop := a.size ≤ b.size ∧ ∀ i, i < a.size → b[i]? = a[i]?

theorem Ext.refl (a : Array AffineExpr) : Ext a a := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Ext.trans {a b c : Array AffineExpr} (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => by rw [h2.2 i (Nat.lt_of_lt_of_le hi h1.1), h1.2 i hi]⟩

theorem Ext.push (a : Array AffineExpr) (e : AffineExpr) : Ext a (a.push e) :=
  ⟨by simp, fun i hi => by rw [Array.getElem?_push]; simp [Nat.ne_of_lt hi]⟩

/-- The value of local variable `i` (`0` if it has none). -/
def lvOf (d s : Array Int) (L : Array AffineExpr) (i : Nat) : Int :=
  ((L.getD i (const 0)).eval d s).getD 0

/-- Every local variable has a value. -/
def LocalsOk (d s : Array Int) (L : Array AffineExpr) : Prop :=
  ∀ i, i < L.size → ((L.getD i (const 0)).eval d s).isSome

theorem LocalsOk.eval {d s : Array Int} {L : Array AffineExpr} (h : LocalsOk d s L) {i : Nat}
    (hi : i < L.size) : (L.getD i (const 0)).eval d s = some (lvOf d s L i) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h i hi)
  unfold lvOf
  rw [hv]
  rfl

theorem lvOf_ext {d s : Array Int} {a b : Array AffineExpr} (h : Ext a b) {i : Nat}
    (hi : i < a.size) : lvOf d s b i = lvOf d s a i := by
  simp only [lvOf, Array.getD_eq_getD_getElem?, h.2 i hi]

/-- The value of binder position `j` (dimensions, then symbols). -/
def bv (d s : Array Int) (nd j : Nat) : Int := ((FlatExpr.binderExpr nd j).eval d s).getD 0

theorem eval_binderExpr {nd ns : Nat} {d s : Array Int} (hd : nd ≤ d.size) (hs : ns ≤ s.size)
    {j : Nat} (hj : j < nd + ns) : (FlatExpr.binderExpr nd j).eval d s = some (bv d s nd j) := by
  unfold bv FlatExpr.binderExpr
  by_cases h : j < nd
  · simp [h, Array.getElem?_eq_getElem (show j < d.size by omega)]
  · simp [h, Array.getElem?_eq_getElem (show j - nd < s.size by omega)]

/-- Extending the local variables does not change the value of a flat expression over the old ones. -/
theorem val_ext {d s : Array Int} {nd : Nat} {f : FlatExpr} {a b : Array AffineExpr} (h : Ext a b)
    (hl : f.locals.size ≤ a.size) :
    f.val (bv d s nd) (lvOf d s b) = f.val (bv d s nd) (lvOf d s a) :=
  FlatExpr.val_congr_lv (fun _ hj => lvOf_ext h (by omega))

theorem run_bind_some {α β : Type} {x : FlattenM α} {f : α → FlattenM β}
    {s : Array AffineExpr} {r : β × Array AffineExpr} (h : (x >>= f).run s = some r) :
    ∃ a s1, x.run s = some (a, s1) ∧ (f a).run s1 = some r := by
  rw [StateT.run_bind] at h
  cases hx : x.run s with
  | none => simp [hx] at h
  | some p => exact ⟨p.1, p.2, rfl, by simpa [hx] using h⟩

theorem run_pure {α : Type} (x : α) (s : Array AffineExpr) :
    (pure x : FlattenM α).run s = some (x, s) := rfl

theorem run_failure {α : Type} (s : Array AffineExpr) :
    (FlattenM.fail : FlattenM α).run s = none := rfl

theorem run_get_bind {β : Type} (f : Array AffineExpr → FlattenM β) (s : Array AffineExpr) :
    (get >>= f).run s = (f s).run s := rfl

theorem findOrAddLocal_spec {e : AffineExpr} {ls ls' : Array AffineExpr} {i : Nat}
    (h : (findOrAddLocal e).run ls = some (i, ls')) :
    (ls' = ls ∨ ls' = ls.push e) ∧ ls'[i]? = some e := by
  unfold findOrAddLocal at h
  cases hf : ls.findIdx? (· == e) with
  | none =>
    simp [hf] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.inr rfl, by simp⟩
  | some k =>
    simp [hf] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hk1, hk2, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    exact ⟨.inl rfl, by simpa [Array.getElem?_eq_getElem hk1] using hk2⟩

theorem addLocalExpr {d s : Array Int} {ls ls' : Array AffineExpr} {E : AffineExpr} {w : Int}
    {i : Nat} (hok : LocalsOk d s ls) (hE : E.eval d s = some w)
    (h : (findOrAddLocal E).run ls = some (i, ls')) :
    Ext ls ls' ∧ LocalsOk d s ls' ∧ i < ls'.size ∧ lvOf d s ls' i = w := by
  obtain ⟨hcase, hi⟩ := findOrAddLocal_spec h
  have hlt : i < ls'.size := (Array.getElem?_eq_some_iff.mp hi).1
  have hlv : lvOf d s ls' i = w := by simp [lvOf, Array.getD_eq_getD_getElem?, hi, hE]
  rcases hcase with rfl | rfl
  · exact ⟨Ext.refl _, hok, hlt, hlv⟩
  · refine ⟨Ext.push _ _, fun j hj => ?_, hlt, hlv⟩
    simp only [Array.size_push] at hj
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
    split
    · simp [hE]
    · rw [← Array.getD_eq_getD_getElem?]; exact hok j (by omega)

theorem gcd_facts (lhs : FlatExpr) {r : Int} (hr : 0 < r) :
    0 < ((lhs.gcdWith r.natAbs : Nat) : Int) ∧ ((lhs.gcdWith r.natAbs : Nat) : Int) ∣ r ∧
      (∀ j, ((lhs.gcdWith r.natAbs : Nat) : Int) ∣ lhs.coeffs.getD j 0) ∧
      (∀ j, ((lhs.gcdWith r.natAbs : Nat) : Int) ∣ lhs.locals.getD j 0) ∧
      ((lhs.gcdWith r.natAbs : Nat) : Int) ∣ lhs.const := by
  obtain ⟨h1, h2⟩ := FlatExpr.gcdWith_dvd r.natAbs lhs
  have hpos : 0 < lhs.gcdWith r.natAbs :=
    Nat.pos_of_dvd_of_pos h1 (Int.natAbs_pos.mpr (by omega))
  exact ⟨by omega, Int.ofNat_dvd_left.mpr h1,
    FlatExpr.dvd_getD_of_mem (fun x hx => h2 x (FlatExpr.mem_allCoeffs.mpr (.inl hx))),
    FlatExpr.dvd_getD_of_mem (fun x hx => h2 x (FlatExpr.mem_allCoeffs.mpr (.inr (.inl hx)))),
    h2 _ (FlatExpr.mem_allCoeffs.mpr (.inr (.inr rfl)))⟩

theorem div_cancel_common {x r g Y q : Int} (hg : 0 < g) (hx : Y * g = x) (hr : q * g = r) :
    x / r = Y / q := by
  subst hx hr
  rw [Int.mul_comm Y, Int.mul_comm q, Int.mul_ediv_mul_of_pos _ _ hg]

theorem floorDiv_cancel {x r g Y : Int} (hg : 0 < g) (hgr : g ∣ r) (hr : 0 < r)
    (hx : Y * g = x) : floorDivInt x r = floorDivInt Y (r / g) := by
  have hq : r / g * g = r := Int.ediv_mul_cancel hgr
  have hq0 : 0 < r / g := Int.ediv_pos_of_pos_of_dvd hr (Int.le_of_lt hg) hgr
  rw [floor_pos _ hr, floor_pos _ hq0, div_cancel_common hg hx hq]

theorem ceilDiv_cancel {x r g Y : Int} (hg : 0 < g) (hgr : g ∣ r) (hr : 0 < r)
    (hx : Y * g = x) : ceilDivInt x r = ceilDivInt Y (r / g) := by
  have hq : r / g * g = r := Int.ediv_mul_cancel hgr
  have hq0 : 0 < r / g := Int.ediv_pos_of_pos_of_dvd hr (Int.le_of_lt hg) hgr
  rw [ceil_pos _ hr, ceil_pos _ hq0,
    div_cancel_common hg (show (-Y) * g = -x by rw [Int.neg_mul, hx]) hq]

/--
  A semi-affine local variable `mk lhs rhs` has the value `w` of the operation, if `mk`
  builds an expression with that value from any expressions with the values of the operands.
-/
theorem flattenSemi_sound {nd ns : Nat} {d s : Array Int} (hd : nd ≤ d.size) (hs : ns ≤ s.size)
    {mk : AffineExpr → AffineExpr → AffineExpr} {lhs rhs f : FlatExpr}
    {ls ls' : Array AffineExpr} {w : Int}
    (hok : LocalsOk d s ls) (h : (flattenSemi nd mk lhs rhs).run ls = some (f, ls'))
    (hcs : lhs.coeffs.size = nd + ns) (hls : lhs.locals.size ≤ ls.size)
    (hcr : rhs.coeffs.size = nd + ns) (hlr : rhs.locals.size ≤ ls.size)
    (hmk : ∀ A B, A.eval d s = some (lhs.val (bv d s nd) (lvOf d s ls)) →
      B.eval d s = some (rhs.val (bv d s nd) (lvOf d s ls)) → (mk A B).eval d s = some w) :
    Ext ls ls' ∧ LocalsOk d s ls' ∧ f.coeffs.size = nd + ns ∧ f.locals.size ≤ ls'.size ∧
      f.val (bv d s nd) (lvOf d s ls') = w := by
  unfold flattenSemi at h
  simp only [run_get_bind] at h
  obtain ⟨i, ls2, hi, hp⟩ := run_bind_some h
  simp only [run_pure, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have ha := FlatExpr.eval_toExpr (nd := nd) (ls := ls) (f := lhs) (d := d) (s := s)
    (fun j hj => eval_binderExpr hd hs (by omega)) (fun j hj => hok.eval (by omega))
  have hb := FlatExpr.eval_toExpr (nd := nd) (ls := ls) (f := rhs) (d := d) (s := s)
    (fun j hj => eval_binderExpr hd hs (by omega)) (fun j hj => hok.eval (by omega))
  obtain ⟨hext, hok', hilt, hlv⟩ := addLocalExpr hok (hmk _ _ ha hb) hi
  refine ⟨hext, hok', by simp [FlatExpr.addLocal, FlatExpr.zero, hcs], ?_, ?_⟩
  · simp [FlatExpr.addLocal, FlatExpr.zero, FlatExpr.size_zipPad] <;> omega
  · rw [FlatExpr.val_addLocal, FlatExpr.val_zero, hlv]
    simp

theorem flattenDiv_sound {nd ns : Nat} {d s : Array Int} (hd : nd ≤ d.size) (hs : ns ≤ s.size)
    {isCeil : Bool} {lhs rhs f : FlatExpr} {ls ls' : Array AffineExpr} {x y : Int}
    (hok : LocalsOk d s ls) (h : (flattenDiv nd isCeil lhs rhs).run ls = some (f, ls'))
    (hcs : lhs.coeffs.size = nd + ns) (hls : lhs.locals.size ≤ ls.size)
    (hcr : rhs.coeffs.size = nd + ns) (hlr : rhs.locals.size ≤ ls.size)
    (hx : lhs.val (bv d s nd) (lvOf d s ls) = x) (hy : rhs.val (bv d s nd) (lvOf d s ls) = y)
    (hy0 : 0 < y) :
    Ext ls ls' ∧ LocalsOk d s ls' ∧ f.coeffs.size = nd + ns ∧ f.locals.size ≤ ls'.size ∧
      f.val (bv d s nd) (lvOf d s ls') = if isCeil then ceilDivInt x y else floorDivInt x y := by
  unfold flattenDiv at h
  cases hc : rhs.isConst? with
  | none =>
    simp only [hc] at h
    cases isCeil
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      refine flattenSemi_sound hd hs hok h hcs hls hcr hlr (fun A B hA hB => ?_)
      rw [hx] at hA; rw [hy] at hB
      exact (soundAt _).floorDiv A B d s _ (eval_floorDiv_eq_some.mpr ⟨x, y, hA, hB, hy0, rfl⟩)
    · simp only [↓reduceIte] at h ⊢
      refine flattenSemi_sound hd hs hok h hcs hls hcr hlr (fun A B hA hB => ?_)
      rw [hx] at hA; rw [hy] at hB
      exact (soundAt _).ceilDiv A B d s _ (eval_ceilDiv_eq_some.mpr ⟨x, y, hA, hB, hy0, rfl⟩)
  | some r =>
    have hry : r = y := by rw [← hy, FlatExpr.val_of_isConst hc]
    subst hry
    simp only [hc, show ¬ r ≤ 0 by omega, ite_false] at h
    obtain ⟨hg, hgr, hgc, hgl, hgk⟩ := gcd_facts lhs hy0
    generalize ((lhs.gcdWith r.natAbs : Nat) : Int) = g at h hg hgr hgc hgl hgk
    have hY : (lhs.divExact g).val (bv d s nd) (lvOf d s ls) * g = x := by
      rw [FlatExpr.val_divExact _ _ hgc hgl hgk, hx]
    have hq0 : 0 < r / g := Int.ediv_pos_of_pos_of_dvd hy0 (Int.le_of_lt hg) hgr
    have hcs' : (lhs.divExact g).coeffs.size = nd + ns := by simp [FlatExpr.divExact, hcs]
    have hls' : (lhs.divExact g).locals.size ≤ ls.size := by simp [FlatExpr.divExact, hls]
    have ha := FlatExpr.eval_toExpr (nd := nd) (ls := ls) (f := lhs.divExact g) (d := d) (s := s)
      (fun j hj => eval_binderExpr hd hs (by omega)) (fun j hj => hok.eval (by omega))
    split at h
    · rename_i h1
      simp only [beq_iff_eq] at h1
      simp only [run_pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Ext.refl _, hok, hcs', hls', ?_⟩
      cases isCeil
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [floorDiv_cancel hg hgr hy0 hY, h1, floor_pos _ Int.one_pos, Int.ediv_one]
      · simp only [↓reduceIte]
        rw [ceilDiv_cancel hg hgr hy0 hY, h1, ceil_pos _ Int.one_pos, Int.ediv_one, Int.neg_neg]
    · simp only [run_get_bind] at h
      obtain ⟨i, ls2, hi, hp⟩ := run_bind_some h
      simp only [run_pure, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      cases isCeil
      · simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢
        obtain ⟨hext, hok', hilt, hlv⟩ := addLocalExpr hok (eval_mkFloorDiv hq0 ha) hi
        refine ⟨hext, hok', by simp [FlatExpr.addLocal, FlatExpr.zero, hcs'], ?_, ?_⟩
        · simp [FlatExpr.addLocal, FlatExpr.zero, FlatExpr.size_zipPad] <;> omega
        · rw [FlatExpr.val_addLocal, FlatExpr.val_zero, hlv, floorDiv_cancel hg hgr hy0 hY]
          simp
      · simp only [↓reduceIte] at hi ⊢
        obtain ⟨hext, hok', hilt, hlv⟩ := addLocalExpr hok (eval_mkCeilDiv hq0 ha) hi
        refine ⟨hext, hok', by simp [FlatExpr.addLocal, FlatExpr.zero, hcs'], ?_, ?_⟩
        · simp [FlatExpr.addLocal, FlatExpr.zero, FlatExpr.size_zipPad] <;> omega
        · rw [FlatExpr.val_addLocal, FlatExpr.val_zero, hlv, ceilDiv_cancel hg hgr hy0 hY]
          simp

theorem flattenMod_sound {nd ns : Nat} {d s : Array Int} (hd : nd ≤ d.size) (hs : ns ≤ s.size)
    {lhs rhs f : FlatExpr} {ls ls' : Array AffineExpr} {x y : Int}
    (hok : LocalsOk d s ls) (h : (flattenMod nd lhs rhs).run ls = some (f, ls'))
    (hcs : lhs.coeffs.size = nd + ns) (hls : lhs.locals.size ≤ ls.size)
    (hcr : rhs.coeffs.size = nd + ns) (hlr : rhs.locals.size ≤ ls.size)
    (hx : lhs.val (bv d s nd) (lvOf d s ls) = x) (hy : rhs.val (bv d s nd) (lvOf d s ls) = y)
    (hy0 : 0 < y) :
    Ext ls ls' ∧ LocalsOk d s ls' ∧ f.coeffs.size = nd + ns ∧ f.locals.size ≤ ls'.size ∧
      f.val (bv d s nd) (lvOf d s ls') = modInt x y := by
  unfold flattenMod at h
  cases hc : rhs.isConst? with
  | none =>
    simp only [hc] at h
    refine flattenSemi_sound hd hs hok h hcs hls hcr hlr (fun A B hA hB => ?_)
    rw [hx] at hA; rw [hy] at hB
    exact (soundAt _).mod A B d s _ (eval_mod_eq_some.mpr ⟨x, y, hA, hB, hy0, rfl⟩)
  | some r =>
    have hry : r = y := by rw [← hy, FlatExpr.val_of_isConst hc]
    subst hry
    simp only [hc, show ¬ r ≤ 0 by omega, ite_false] at h
    split at h
    · rename_i hall
      simp only [run_pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Ext.refl _, hok, by simp [FlatExpr.scale, hcs], by simp [FlatExpr.scale, hls], ?_⟩
      have hdvd : r ∣ x := by
        rw [← hx]
        apply FlatExpr.dvd_val
        intro z hz
        rw [Array.all_eq_true_iff_forall_mem] at hall
        exact Int.dvd_of_emod_eq_zero (by simpa using hall z hz)
      rw [FlatExpr.val_scale, Int.mul_zero]
      simp [modInt, Int.emod_eq_zero_of_dvd hdvd]
    · obtain ⟨hg, hgr, hgc, hgl, hgk⟩ := gcd_facts lhs hy0
      generalize ((lhs.gcdWith r.natAbs : Nat) : Int) = g at h hg hgr hgc hgl hgk
      have hY : (lhs.divExact g).val (bv d s nd) (lvOf d s ls) * g = x := by
        rw [FlatExpr.val_divExact _ _ hgc hgl hgk, hx]
      have hq0 : 0 < r / g := Int.ediv_pos_of_pos_of_dvd hy0 (Int.le_of_lt hg) hgr
      have ha := FlatExpr.eval_toExpr (nd := nd) (ls := ls) (f := lhs.divExact g) (d := d) (s := s)
        (fun j hj => eval_binderExpr hd hs (by simp [FlatExpr.divExact] at hj; omega))
        (fun j hj => hok.eval (by simp [FlatExpr.divExact] at hj; omega))
      simp only [run_get_bind] at h
      obtain ⟨i, ls2, hi, hp⟩ := run_bind_some h
      simp only [run_pure, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨hext, hok', hilt, hlv⟩ := addLocalExpr hok (eval_mkFloorDiv hq0 ha) hi
      refine ⟨hext, hok', by simp [FlatExpr.addLocal, hcs], ?_, ?_⟩
      · have := hext.1
        simp [FlatExpr.addLocal, FlatExpr.size_zipPad] <;> omega
      · rw [FlatExpr.val_addLocal,
          val_ext hext hls,
          hx, hlv, ← floorDiv_cancel hg hgr hy0 hY, floor_pos _ hy0]
        simp only [modInt, Int.emod_def]
        rw [Int.sub_eq_add_neg, Int.neg_mul]

/-- The flattener's invariant: the flat form has the value of the expression. -/
theorem flatten_sound {nd ns : Nat} {d s : Array Int} (hd : nd ≤ d.size) (hs : ns ≤ s.size) :
    ∀ (e : AffineExpr) {ls ls' : Array AffineExpr} {f : FlatExpr} {v : Int},
      LocalsOk d s ls → (flatten nd ns e).run ls = some (f, ls') → e.eval d s = some v →
      Ext ls ls' ∧ LocalsOk d s ls' ∧ f.coeffs.size = nd + ns ∧ f.locals.size ≤ ls'.size ∧
        f.val (bv d s nd) (lvOf d s ls') = v := by
  intro e
  induction e with
  | dim i =>
    intro ls ls' f v hok h hv
    simp only [flatten] at h
    split at h
    · rename_i hi
      simp only [run_pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [eval_dim] at hv
      refine ⟨Ext.refl _, hok, by simp [Array.set!_eq_setIfInBounds], by simp, ?_⟩
      have hb : bv d s nd i = v := by simp [bv, FlatExpr.binderExpr, hi, hv]
      show FlatExpr.dot _ _ + FlatExpr.dot #[] _ + 0 = v
      rw [FlatExpr.dot_set_replicate (by omega)]
      simp [FlatExpr.dot, FlatExpr.sumTo, hb]
    · simp [run_failure] at h
  | sym j =>
    intro ls ls' f v hok h hv
    simp only [flatten] at h
    split at h
    · rename_i hj
      simp only [run_pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [eval_sym] at hv
      refine ⟨Ext.refl _, hok, by simp [Array.set!_eq_setIfInBounds], by simp, ?_⟩
      have hb : bv d s nd (nd + j) = v := by
        simp [bv, FlatExpr.binderExpr, show ¬ nd + j < nd by omega, hv]
      show FlatExpr.dot _ _ + FlatExpr.dot #[] _ + 0 = v
      rw [FlatExpr.dot_set_replicate (by omega)]
      simp [FlatExpr.dot, FlatExpr.sumTo, hb]
    · simp [run_failure] at h
  | const c =>
    intro ls ls' f v hok h hv
    simp only [flatten, run_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [eval_const, Option.some.injEq] at hv
    subst hv
    refine ⟨Ext.refl _, hok, by simp, by simp, ?_⟩
    show FlatExpr.dot _ _ + FlatExpr.dot #[] _ + c = c
    rw [FlatExpr.dot_eq_zero (FlatExpr.getD_replicate_zero _)]
    simp [FlatExpr.dot, FlatExpr.sumTo]
  | add a b iha ihb =>
    intro ls ls' f v hok h hv
    obtain ⟨x, y, hx, hy, rfl⟩ := eval_add_eq_some.mp hv
    simp only [flatten] at h
    obtain ⟨fa, ls1, h1, h⟩ := run_bind_some h
    obtain ⟨fb, ls2, h2, h⟩ := run_bind_some h
    obtain ⟨e1, ok1, c1, l1, v1⟩ := iha hok h1 hx
    obtain ⟨e2, ok2, c2, l2, v2⟩ := ihb ok1 h2 hy
    split at h
    · simp only [run_pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := e2.1
      refine ⟨e1.trans e2, ok2, by simp [FlatExpr.add, FlatExpr.size_zipPad, c1, c2], ?_, ?_⟩
      · simp only [FlatExpr.add, FlatExpr.size_zipPad]; omega
      · rw [FlatExpr.val_add,
          val_ext e2 l1, v1, v2]
    · simp [run_failure] at h
  | mul a b iha ihb =>
    intro ls ls' f v hok h hv
    obtain ⟨x, y, hx, hy, rfl⟩ := eval_mul_eq_some.mp hv
    simp only [flatten] at h
    obtain ⟨fa, ls1, h1, h⟩ := run_bind_some h
    obtain ⟨fb, ls2, h2, h⟩ := run_bind_some h
    obtain ⟨e1, ok1, c1, l1, v1⟩ := iha hok h1 hx
    obtain ⟨e2, ok2, c2, l2, v2⟩ := ihb ok1 h2 hy
    have v1' : fa.val (bv d s nd) (lvOf d s ls2) = x := (val_ext e2 l1).trans v1
    have := e2.1
    cases hcb : fb.isConst? with
    | some c =>
      have hyc : y = c := by rw [← v2, FlatExpr.val_of_isConst hcb]
      simp only [hcb, pure_bind] at h
      split at h
      · simp only [run_pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨e1.trans e2, ok2, by simp [FlatExpr.scale, c1], ?_, ?_⟩
        · simp only [FlatExpr.scale, Array.size_map]; omega
        · rw [FlatExpr.val_scale, v1', hyc]
      · simp [run_failure] at h
    | none =>
      cases hca : fa.isConst? with
      | none =>
        simp only [hcb, hca] at h
        obtain ⟨r, ls3, hf, h⟩ := run_bind_some h
        split at h
        · simp only [run_pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨e3, ok3, c3, l3, v3⟩ :=
            flattenSemi_sound hd hs ok2 hf c1 (Nat.le_trans l1 e2.1) c2 l2 (fun A B hA hB => by
              rw [v1'] at hA; rw [v2] at hB
              exact (soundAt _).mul A B d s _ (eval_mul_eq_some.mpr ⟨x, y, hA, hB, rfl⟩))
          exact ⟨e1.trans (e2.trans e3), ok3, c3, l3, v3⟩
        · simp [run_failure] at h
      | some c =>
        have hxc : x = c := by rw [← v1', FlatExpr.val_of_isConst hca]
        simp only [hcb, hca, pure_bind] at h
        split at h
        · simp only [run_pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨e1.trans e2, ok2, by simp [FlatExpr.scale, c2], ?_, ?_⟩
          · simp only [FlatExpr.scale, Array.size_map]; omega
          · rw [FlatExpr.val_scale, v2, hxc, Int.mul_comm]
        · simp [run_failure] at h
  | mod a b iha ihb =>
    intro ls ls' f v hok h hv
    obtain ⟨x, y, hx, hy, hy0, rfl⟩ := eval_mod_eq_some.mp hv
    simp only [flatten] at h
    obtain ⟨fa, ls1, h1, h⟩ := run_bind_some h
    obtain ⟨fb, ls2, h2, h⟩ := run_bind_some h
    obtain ⟨e1, ok1, c1, l1, v1⟩ := iha hok h1 hx
    obtain ⟨e2, ok2, c2, l2, v2⟩ := ihb ok1 h2 hy
    have v1' : fa.val (bv d s nd) (lvOf d s ls2) = x := (val_ext e2 l1).trans v1
    obtain ⟨e3, ok3, c3, l3, v3⟩ :=
      flattenMod_sound hd hs ok2 h c1 (Nat.le_trans l1 e2.1) c2 l2 v1' v2 hy0
    exact ⟨e1.trans (e2.trans e3), ok3, c3, l3, v3⟩
  | floorDiv a b iha ihb =>
    intro ls ls' f v hok h hv
    obtain ⟨x, y, hx, hy, hy0, rfl⟩ := eval_floorDiv_eq_some.mp hv
    simp only [flatten] at h
    obtain ⟨fa, ls1, h1, h⟩ := run_bind_some h
    obtain ⟨fb, ls2, h2, h⟩ := run_bind_some h
    obtain ⟨e1, ok1, c1, l1, v1⟩ := iha hok h1 hx
    obtain ⟨e2, ok2, c2, l2, v2⟩ := ihb ok1 h2 hy
    have v1' : fa.val (bv d s nd) (lvOf d s ls2) = x := (val_ext e2 l1).trans v1
    obtain ⟨e3, ok3, c3, l3, v3⟩ :=
      flattenDiv_sound hd hs ok2 h c1 (Nat.le_trans l1 e2.1) c2 l2 v1' v2 hy0
    exact ⟨e1.trans (e2.trans e3), ok3, c3, l3, by simpa using v3⟩
  | ceilDiv a b iha ihb =>
    intro ls ls' f v hok h hv
    obtain ⟨x, y, hx, hy, hy0, rfl⟩ := eval_ceilDiv_eq_some.mp hv
    simp only [flatten] at h
    obtain ⟨fa, ls1, h1, h⟩ := run_bind_some h
    obtain ⟨fb, ls2, h2, h⟩ := run_bind_some h
    obtain ⟨e1, ok1, c1, l1, v1⟩ := iha hok h1 hx
    obtain ⟨e2, ok2, c2, l2, v2⟩ := ihb ok1 h2 hy
    have v1' : fa.val (bv d s nd) (lvOf d s ls2) = x := (val_ext e2 l1).trans v1
    obtain ⟨e3, ok3, c3, l3, v3⟩ :=
      flattenDiv_sound hd hs ok2 h c1 (Nat.le_trans l1 e2.1) c2 l2 v1' v2 hy0
    exact ⟨e1.trans (e2.trans e3), ok3, c3, l3, by simpa using v3⟩

/-! ### Soundness of the semi-affine simplification -/

/-- `exactDivBySym k e = some q` means `e = q * s_k` wherever `e` has a value and `s_k > 0`. -/
theorem exactDivBySym_eval {k : Nat} {d s : Array Int} {y : Int} (hk : s[k]? = some y)
    (hy : 0 < y) : ∀ {e q : AffineExpr} {x : Int}, exactDivBySym k e = some q →
      e.eval d s = some x → ∃ qv, q.eval d s = some qv ∧ x = qv * y := by
  intro e
  induction e with
  | dim => intro q x h _; simp [exactDivBySym] at h
  | sym j =>
    intro q x h hx
    simp only [exactDivBySym] at h
    split at h
    · rename_i hj
      subst hj
      cases h
      rw [eval_sym, hk, Option.some.injEq] at hx
      subst hx
      exact ⟨1, rfl, (Int.one_mul _).symm⟩
    · cases h
  | const c =>
    intro q x h hx
    simp only [exactDivBySym] at h
    split at h
    · rename_i hc
      subst hc
      cases h
      rw [eval_const, Option.some.injEq] at hx
      subst hx
      exact ⟨0, rfl, (Int.zero_mul _).symm⟩
    · cases h
  | add a b iha ihb =>
    intro q x h hx
    simp only [exactDivBySym, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨qa, hqa, qb, hqb, rfl⟩ := h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := eval_add_eq_some.mp hx
    obtain ⟨va, hva, rfl⟩ := iha hqa ha
    obtain ⟨vb, hvb, rfl⟩ := ihb hqb hb
    exact ⟨va + vb, eval_mkAdd hva hvb, (Int.add_mul _ _ _).symm⟩
  | mul a b iha ihb =>
    intro q x h hx
    obtain ⟨xa, xb, ha, hb, rfl⟩ := eval_mul_eq_some.mp hx
    simp only [exactDivBySym] at h
    cases hqa : exactDivBySym k a with
    | some qa =>
      simp only [hqa, Option.some.injEq] at h
      subst h
      obtain ⟨va, hva, rfl⟩ := iha hqa ha
      exact ⟨va * xb, eval_mkMul hva hb, Int.mul_right_comm _ _ _⟩
    | none =>
      simp only [hqa] at h
      obtain ⟨qb, hqb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨vb, hvb, rfl⟩ := ihb hqb hb
      exact ⟨xa * vb, eval_mkMul ha hvb, (Int.mul_assoc _ _ _).symm⟩
  | mod a b iha ihb =>
    intro q x h hx
    simp only [exactDivBySym, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨qa, hqa, qb, hqb, rfl⟩ := h
    obtain ⟨xa, xb, ha, hb, hpos, rfl⟩ := eval_mod_eq_some.mp hx
    obtain ⟨va, hva, rfl⟩ := iha hqa ha
    obtain ⟨vb, hvb, rfl⟩ := ihb hqb hb
    have hvb0 : 0 < vb := Int.pos_of_mul_pos_left hpos hy
    refine ⟨va % vb,
      (soundAt _).mod qa qb d s _ (eval_mod_eq_some.mpr ⟨va, vb, hva, hvb, hvb0, rfl⟩), ?_⟩
    simp only [modInt]
    rw [Int.mul_comm va, Int.mul_comm vb, Int.mul_emod_mul_of_pos _ _ hy, Int.mul_comm]
  | floorDiv => intro q x h _; simp [exactDivBySym] at h
  | ceilDiv => intro q x h _; simp [exactDivBySym] at h

/-- `divBySym ceil k e` is `e floordiv s_k` (or `e ceildiv s_k`) wherever `e` has a value and `s_k > 0`. -/
theorem divBySym_eval {k : Nat} {d s : Array Int} {y : Int} (hk : s[k]? = some y) (hy : 0 < y)
    (ceil : Bool) : ∀ {e q : AffineExpr} {x : Int}, divBySym ceil k e = some q →
      e.eval d s = some x →
      q.eval d s = some (if ceil then ceilDivInt x y else floorDivInt x y) := by
  have hexact : ∀ {e q : AffineExpr} {x : Int}, exactDivBySym k e = some q →
      e.eval d s = some x →
      q.eval d s = some (if ceil then ceilDivInt x y else floorDivInt x y) := by
    intro e q x h hx
    obtain ⟨qv, hqv, rfl⟩ := exactDivBySym_eval hk hy h hx
    rw [hqv]
    cases ceil
    · show some qv = some (floorDivInt (qv * y) y)
      rw [floor_pos _ hy, Int.mul_ediv_cancel _ (Int.ne_of_gt hy)]
    · show some qv = some (ceilDivInt (qv * y) y)
      rw [ceil_pos _ hy, ← Int.neg_mul, Int.mul_ediv_cancel _ (Int.ne_of_gt hy), Int.neg_neg]
  intro e
  induction e with
  | dim i => intro q x h hx; exact hexact (e := .dim i) h hx
  | sym j => intro q x h hx; exact hexact (e := .sym j) h hx
  | const c => intro q x h hx; exact hexact (e := .const c) h hx
  | add a b _ _ => intro q x h hx; exact hexact (e := .add a b) h hx
  | mul a b _ _ => intro q x h hx; exact hexact (e := .mul a b) h hx
  | mod a b _ _ => intro q x h hx; exact hexact (e := .mod a b) h hx
  | floorDiv a c iha _ =>
    intro q x h hx
    cases ceil
    · have h' : (divBySym false k a).map (mkFloorDiv · c) = some q := h
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp h'
      obtain ⟨xa, cv, ha, hc, hcv, rfl⟩ := eval_floorDiv_eq_some.mp hx
      have h1 : q'.eval d s = some (floorDivInt xa y) := iha hq' ha
      show (mkFloorDiv q' c).eval d s = some (floorDivInt (floorDivInt xa cv) y)
      refine (soundAt _).floorDiv q' c d s _ (eval_floorDiv_eq_some.mpr ⟨_, cv, h1, hc, hcv, ?_⟩)
      rw [floor_pos xa hcv, floor_pos (xa / cv) hy, floor_pos xa hy, floor_pos (xa / y) hcv,
        Int.ediv_ediv_of_nonneg (Int.le_of_lt hcv), Int.ediv_ediv_of_nonneg (Int.le_of_lt hy),
        Int.mul_comm]
    · simp [divBySym] at h
  | ceilDiv a c iha _ =>
    intro q x h hx
    cases ceil
    · simp [divBySym] at h
    · have h' : (divBySym true k a).map (mkCeilDiv · c) = some q := h
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp h'
      obtain ⟨xa, cv, ha, hc, hcv, rfl⟩ := eval_ceilDiv_eq_some.mp hx
      have h1 : q'.eval d s = some (ceilDivInt xa y) := iha hq' ha
      show (mkCeilDiv q' c).eval d s = some (ceilDivInt (ceilDivInt xa cv) y)
      refine (soundAt _).ceilDiv q' c d s _ (eval_ceilDiv_eq_some.mpr ⟨_, cv, h1, hc, hcv, ?_⟩)
      rw [ceil_pos xa hcv, ceil_pos (-((-xa) / cv)) hy, ceil_pos xa hy,
        ceil_pos (-((-xa) / y)) hcv]
      simp only [Int.neg_neg]
      rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt hcv), Int.ediv_ediv_of_nonneg (Int.le_of_lt hy),
        Int.mul_comm]

theorem simplifyFloorDivBySym_refines (a b : AffineExpr) :
    Refines (simplifyDivBySym false mkFloorDiv a b) (.floorDiv a b) := by
  intro d s v h
  cases b with
  | sym k =>
    show ((divBySym false k a).getD (mkFloorDiv a (.sym k))).eval d s = some v
    cases hq : divBySym false k a with
    | none =>
      rw [Option.getD_none]
      exact (soundAt defaultFuel).floorDiv _ _ d s v h
    | some q =>
      obtain ⟨x, y, hx, hy, hy0, rfl⟩ := eval_floorDiv_eq_some.mp h
      have hk : s[k]? = some y := hy
      exact divBySym_eval hk hy0 false hq hx
  | _ =>
    show (mkFloorDiv a _).eval d s = some v
    exact (soundAt _).floorDiv _ _ d s v h

theorem simplifyCeilDivBySym_refines (a b : AffineExpr) :
    Refines (simplifyDivBySym true mkCeilDiv a b) (.ceilDiv a b) := by
  intro d s v h
  cases b with
  | sym k =>
    show ((divBySym true k a).getD (mkCeilDiv a (.sym k))).eval d s = some v
    cases hq : divBySym true k a with
    | none =>
      rw [Option.getD_none]
      exact (soundAt defaultFuel).ceilDiv _ _ d s v h
    | some q =>
      obtain ⟨x, y, hx, hy, hy0, rfl⟩ := eval_ceilDiv_eq_some.mp h
      have hk : s[k]? = some y := hy
      exact divBySym_eval hk hy0 true hq hx
  | _ =>
    show (mkCeilDiv a _).eval d s = some v
    exact (soundAt _).ceilDiv _ _ d s v h

theorem simplifyModBySym_refines (a b : AffineExpr) :
    Refines (simplifyModBySym a b) (.mod a b) := by
  intro d s v h
  cases b with
  | sym k =>
    show (if (exactDivBySym k a).isSome then const 0 else mkMod a (.sym k)).eval d s = some v
    split
    · rename_i hsome
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨x, y, hx, hy, hy0, rfl⟩ := eval_mod_eq_some.mp h
      have hk : s[k]? = some y := hy
      obtain ⟨qv, -, rfl⟩ := exactDivBySym_eval hk hy0 hq hx
      simp [modInt, Int.mul_emod_left]
    · exact (soundAt _).mod _ _ d s v h
  | _ =>
    show (mkMod a _).eval d s = some v
    exact (soundAt _).mod _ _ d s v h

/-- `simplifySemiAffine` refines the original expression. -/
theorem simplifySemiAffine_refines (e : AffineExpr) : Refines e.simplifySemiAffine e := by
  induction e with
  | add a b iha ihb =>
    simp only [simplifySemiAffine, mkAdd]
    exact ((soundAt _).add _ _).trans (Refines.add iha ihb)
  | mul a b iha ihb =>
    simp only [simplifySemiAffine, mkMul]
    exact ((soundAt _).mul _ _).trans (Refines.mul iha ihb)
  | floorDiv a b iha ihb =>
    simp only [simplifySemiAffine]
    exact (simplifyFloorDivBySym_refines _ _).trans (Refines.floorDiv iha ihb)
  | ceilDiv a b iha ihb =>
    simp only [simplifySemiAffine]
    exact (simplifyCeilDivBySym_refines _ _).trans (Refines.ceilDiv iha ihb)
  | mod a b iha ihb =>
    simp only [simplifySemiAffine]
    exact (simplifyModBySym_refines _ _).trans (Refines.mod iha ihb)
  | dim => exact Refines.refl _
  | sym => exact Refines.refl _
  | const => exact Refines.refl _

/-! ### Soundness of `toSemiExpr` -/

namespace FlatExpr

/-- The value of a term of `toSemiExpr`. -/
def termVal (d s : Array Int) (t : Term) : Int := (t.2.1.eval d s).getD 0 * t.2.2

theorem perm_sum {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; exact Int.add_left_comm _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumTo_split (nd : Nat) (f : Nat → Int) :
    ∀ ns, sumTo (nd + ns) f = sumTo nd f + sumTo ns (fun j => f (nd + j))
  | 0 => by simp [sumTo]
  | ns + 1 => by
    rw [← Nat.add_assoc]
    simp only [sumTo]
    rw [sumTo_split nd f ns, Int.add_assoc]

theorem addTerms_eval {d s : Array Int} : ∀ (ts : List Term) {e : AffineExpr} {acc : Int},
    (∀ t ∈ ts, (t.2.1.eval d s).isSome) → e.eval d s = some acc →
    (addTerms e ts).eval d s = some (acc + (ts.map (termVal d s)).sum)
  | [], e, acc, _, he => by simpa [addTerms] using he
  | t :: ts, e, acc, hts, he => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hts t (by simp))
    have he' := eval_mkAdd he (eval_mkMul hx (eval_const t.2.2 d s))
    have ih := addTerms_eval ts (fun t' ht' => hts t' (by simp [ht'])) he'
    show (addTerms (mkAdd e (mkMul t.2.1 (AffineExpr.const t.2.2))) ts).eval d s = _
    rw [ih]
    simp only [List.map_cons, List.sum_cons, termVal, hx, Option.getD_some]
    rw [Int.add_assoc]

theorem eval_assemble {d s : Array Int} {terms : List Term} (k : Int)
    (h : ∀ t ∈ terms, (t.2.1.eval d s).isSome) :
    (assemble terms k).eval d s = some ((terms.map (termVal d s)).sum + k) := by
  have hk : ((terms.filter fun t => t.1.isSome) ++ terms.filter fun t => !t.1.isSome).Perm terms :=
    List.filter_append_perm _ _
  have hs := List.mergeSort_perm (terms.filter fun t => t.1.isSome) keyLe
  have h1 := addTerms_eval (d := d) (s := s)
    ((terms.filter fun t => t.1.isSome).mergeSort keyLe)
    (fun t ht => h t (List.mem_filter.mp (hs.mem_iff.mp ht)).1) (eval_const 0 d s)
  have h2 := addTerms_eval (terms.filter fun t => !t.1.isSome)
    (fun t ht => h t (List.mem_filter.mp ht).1) h1
  have hsum : (((terms.filter fun t => t.1.isSome).mergeSort keyLe).map (termVal d s)).sum +
      ((terms.filter fun t => !t.1.isSome).map (termVal d s)).sum =
      (terms.map (termVal d s)).sum := by
    rw [perm_sum (hs.map _), ← List.sum_append, ← List.map_append, perm_sum (hk.map _)]
  simp only [assemble]
  split
  · rw [eval_mkAdd h2 (eval_const _ d s), Int.zero_add, hsum]
  · rename_i hk0
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hk0
    rw [h2, Int.zero_add, hsum, hk0, Int.add_zero]

theorem genTerms_mem {σ : Type} (step : σ → Nat → σ × Option (Nat × Int))
    (expr : Nat → AffineExpr) (coeff : Nat → Int) :
    ∀ (n : Nat) (init : σ) (t : Term), t ∈ (genTerms step expr coeff n init).2 →
      ∃ j, j < n ∧ t.2.1 = expr j
  | 0, init, t, h => by simp [genTerms] at h
  | n + 1, init, t, h => by
    simp only [genTerms] at h
    split at h
    · obtain ⟨j, hj, he⟩ := genTerms_mem step expr coeff n init t h
      exact ⟨j, by omega, he⟩
    · dsimp only at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨j, hj, he⟩ := genTerms_mem step expr coeff n init t h
        exact ⟨j, by omega, he⟩
      · simp only [List.mem_singleton] at h
        subst h
        exact ⟨n, by omega, rfl⟩

theorem genTerms_sum {σ : Type} {d s : Array Int} (step : σ → Nat → σ × Option (Nat × Int))
    (expr : Nat → AffineExpr) (coeff : Nat → Int) {xv : Nat → Int} :
    ∀ (n : Nat) (init : σ), (∀ j, j < n → (expr j).eval d s = some (xv j)) →
      ((genTerms step expr coeff n init).2.map (termVal d s)).sum =
        sumTo n (fun j => coeff j * xv j)
  | 0, init, _ => by simp [genTerms, sumTo]
  | n + 1, init, hx => by
    have ih := genTerms_sum step expr coeff n init (fun j hj => hx j (by omega))
    simp only [genTerms, sumTo]
    split
    · rename_i hc
      rw [ih, hc, Int.zero_mul, Int.add_zero]
    · dsimp only
      rw [List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal,
        hx n (by omega), Option.getD_some, Int.add_zero]
      rw [Int.mul_comm]

/-- `toSemiExpr` evaluates to the value of the flat expression. -/
theorem eval_toSemiExpr {nd ns : Nat} {d s : Array Int} (hd : nd ≤ d.size) (hs : ns ≤ s.size)
    {ls : Array AffineExpr} {f : FlatExpr} (hok : LocalsOk d s ls)
    (hc : f.coeffs.size = nd + ns) (hl : f.locals.size ≤ ls.size) :
    (f.toSemiExpr nd ns ls).eval d s = some (f.val (bv d s nd) (lvOf d s ls)) := by
  have hsym : ∀ j, j < ns → (AffineExpr.sym j).eval d s = some (bv d s nd (nd + j)) :=
    fun j hj => by
      have := eval_binderExpr hd hs (j := nd + j) (by omega)
      simpa [binderExpr, show ¬ nd + j < nd by omega] using this
  have hdim : ∀ j, j < nd → (AffineExpr.dim j).eval d s = some (bv d s nd j) :=
    fun j hj => by
      have := eval_binderExpr hd hs (j := j) (by omega)
      simpa [binderExpr, hj] using this
  have hloc : ∀ j, j < f.locals.size →
      (ls.getD j (AffineExpr.const 0)).eval d s = some (lvOf d s ls j) :=
    fun j hj => hok.eval (by omega)
  simp only [toSemiExpr, semiTerms]
  rw [eval_assemble]
  · rw [List.map_append, List.map_append, List.sum_append, List.sum_append,
      genTerms_sum _ _ _ _ _ hsym, genTerms_sum _ _ _ _ _ hloc, genTerms_sum _ _ _ _ _ hdim]
    simp only [val, dot, hc]
    rw [sumTo_split nd _ ns]
    simp only [Option.some.injEq]
    omega
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨j, hj, he⟩ := genTerms_mem _ _ _ _ _ t ht
        rw [he, hsym j hj]; rfl
      · obtain ⟨j, hj, he⟩ := genTerms_mem _ _ _ _ _ t ht
        rw [he, hloc j hj]; rfl
    · obtain ⟨j, hj, he⟩ := genTerms_mem _ _ _ _ _ t ht
      rw [he, hdim j hj]; rfl

end FlatExpr

/-- `simplifyFlat nd ns` is sound (see `eval_simplifyFull`). -/
theorem eval_simplifyFlat {nd ns : Nat} {e : AffineExpr} {d s : Array Int} {v : Int}
    (hd : nd ≤ d.size) (hs : ns ≤ s.size) (h : e.eval d s = some v) :
    (simplifyFlat nd ns e).eval d s = some v := by
  unfold simplifyFlat
  split
  · rename_i f L hf
    obtain ⟨-, hok, hc, hl, hval⟩ :=
      flatten_sound hd hs e (ls := #[]) (fun i hi => by simp at hi) hf h
    rw [← hval]
    split
    · exact FlatExpr.eval_toExpr (fun j hj => eval_binderExpr hd hs (by omega))
        (fun j hj => hok.eval (by omega))
    · split
      · rw [hval]; exact h
      · exact FlatExpr.eval_toSemiExpr hd hs hok hc hl
  · exact h

/--
  `simplifyFull nd ns` is sound: evaluated with at least `nd` dimension values and
  `ns` symbol values, the simplified expression has every value the original has.
-/
theorem eval_simplifyFull {nd ns : Nat} {e : AffineExpr} {d s : Array Int} {v : Int}
    (hd : nd ≤ d.size) (hs : ns ≤ s.size) (h : e.eval d s = some v) :
    (simplifyFull nd ns e).eval d s = some v := by
  unfold simplifyFull
  split
  · exact eval_simplifyFlat hd hs h
  · exact eval_simplifyFlat hd hs (simplifySemiAffine_refines e d s v h)

end AffineExpr

namespace AffineMap

/-! ## Evaluation of maps -/

theorem eval_def (m : AffineMap) (dims syms : Array Int) :
    m.eval dims syms = m.results.mapM (·.eval dims syms) := rfl

/-- A map of dimension positions selects the corresponding dimension values. -/
theorem eval_ofDimPositions (nd : Nat) (pos : Array Nat) (dims syms : Array Int) :
    (ofDimPositions nd pos).eval dims syms = pos.mapM (dims[·]?) := by
  simp only [eval, ofDimPositions, Array.mapM_map]
  rfl

/-- A permutation map selects the dimension values in the order of the permutation. -/
theorem eval_permutation (perm : Array Nat) (dims syms : Array Int) :
    (permutation perm).eval dims syms = perm.mapM (dims[·]?) :=
  eval_ofDimPositions _ _ _ _

private theorem list_range_mapM_getElem? (l : List Int) :
    (List.range l.length).mapM (l[·]?) = some l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons]
    simp [List.mapM_map, Function.comp_def, ih]

/-- Looking up every index of an array, in order, gives back the array. -/
theorem range_mapM_getElem? (dims : Array Int) :
    (Array.range dims.size).mapM (dims[·]?) = some dims := by
  rw [Array.mapM_eq_mapM_toList, Array.toList_range]
  have h : (fun x : Nat => dims[x]?) = (fun x => dims.toList[x]?) := by
    funext x; simp
  rw [h, ← Array.length_toList, list_range_mapM_getElem?]
  rfl

/-- The identity map returns the dimension values unchanged. -/
theorem eval_identity (n : Nat) (dims syms : Array Int) (h : dims.size = n) :
    (identity n).eval dims syms = some dims := by
  subst h
  rw [identity, eval_ofDimPositions, range_mapM_getElem?]

/-! ## Composition -/

private theorem list_mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys →
      ys.length = l.length ∧ ∀ i (hi : i < l.length), f l[i] = ys[i]?
  | [], ys, h => by simp at h; subst h; simp
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h; subst h
        obtain ⟨h1, h2⟩ := list_mapM_some hl
        refine ⟨by simp [h1], fun i hi => ?_⟩
        cases i with
        | zero => simpa using ha
        | succ i => simpa using h2 i (by simp at hi; omega)

private theorem list_mapM_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys →
      (∀ a ∈ l, ∀ b, f a = some b → g a = some b) → l.mapM g = some ys
  | [], ys, h, _ => by simpa using h
  | a :: l, ys, h, H => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h; subst h
        have hgl := list_mapM_congr hl (fun a' ha' b' => H a' (by simp [ha']) b')
        rw [List.mapM_cons, H a (by simp) b ha, hgl]
        rfl

/-- If `xs.mapM f = some ys`, then `ys` has one entry per entry of `xs`, the value of `f`. -/
theorem mapM_eq_some_getElem {α β : Type} {f : α → Option β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) : ys.size = xs.size ∧ ∀ i (hi : i < xs.size), f xs[i] = ys[i]? := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hl : xs.toList.mapM f with
  | none => simp [hl] at h
  | some l =>
    simp [hl] at h; subst h
    obtain ⟨h1, h2⟩ := list_mapM_some hl
    refine ⟨by simp [h1], fun i hi => ?_⟩
    have h3 := h2 i (by simpa using hi)
    simp only [Array.getElem_toList] at h3
    simpa using h3

/-- `mapM` is monotone in the refinement order of `Option`-valued functions. -/
theorem mapM_eq_some_of_refines {α β : Type} {f g : α → Option β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) (H : ∀ a ∈ xs, ∀ b, f a = some b → g a = some b) :
    xs.mapM g = some ys := by
  rw [Array.mapM_eq_mapM_toList] at h ⊢
  cases hl : xs.toList.mapM f with
  | none => simp [hl] at h
  | some l =>
    simp [hl] at h; subst h
    rw [list_mapM_congr hl (fun a ha => H a (by simpa using ha))]
    rfl

/--
  Soundness of `compose`: wherever `g` and then `f` evaluate, `f ∘ g` evaluates to
  the same values, with the symbols of `f` followed by the symbols of `g`.
-/
theorem eval_compose {f g h : AffineMap} (hc : f.compose g = some h)
    {x sf sg y z : Array Int} (hsf : sf.size = f.numSymbols)
    (hg : g.eval x sg = some y) (hf : f.eval y sf = some z) :
    h.eval x (sf ++ sg) = some z := by
  unfold compose at hc
  split at hc
  · cases hc
  cases hc
  obtain ⟨hsize, hgi⟩ := mapM_eq_some_getElem hg
  simp only [eval, Array.mapM_map]
  refine mapM_eq_some_of_refines hf (fun e _ b hb => AffineExpr.eval_simplify ?_)
  refine AffineExpr.eval_substDims (fun i yi hyi => ?_)
    (fun j yj hj => by
      rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hj).1]; exact hj) hb
  have hi : i < g.results.size := by
    rw [← hsize]; exact (Array.getElem?_eq_some_iff.mp hyi).1
  rw [← hsf]
  simp only [Array.getElem?_map, Array.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
    AffineExpr.eval_shiftSymbols]
  rw [hgi i hi, hyi]

/-! ## Inverse permutations -/

private theorem list_mapM_eq_some_of {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, ys.length = l.length →
      (∀ i (hi : i < l.length), f l[i] = ys[i]?) → l.mapM f = some ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: ys, hlen, H => by
    have ha : f a = some b := by
      have h0 := H 0 (by simp)
      rwa [List.getElem_cons_zero, List.getElem?_cons_zero] at h0
    have hl : l.mapM f = some ys :=
      list_mapM_eq_some_of (by simpa using hlen) (fun i hi => by
        have h1 := H (i + 1) (by simp; omega)
        rwa [List.getElem_cons_succ, List.getElem?_cons_succ] at h1)
    rw [List.mapM_cons, ha, hl]; rfl

/-- Converse of `mapM_eq_some_getElem`. -/
theorem mapM_eq_some_of_getElem {α β : Type} {f : α → Option β} {xs : Array α} {ys : Array β}
    (hsize : ys.size = xs.size) (H : ∀ i (hi : i < xs.size), f xs[i] = ys[i]?) :
    xs.mapM f = some ys := by
  rw [Array.mapM_eq_mapM_toList,
    list_mapM_eq_some_of (ys := ys.toList) (by simpa using hsize)
      (fun i hi => by simpa using H i (by simpa using hi))]
  rfl

/--
  `inversePermutation?` inverts the map: if `m` evaluates `dims` to `ys`, its inverse
  evaluates `ys` back to `dims`.
-/
theorem eval_inversePermutation {m inv : AffineMap} (h : m.inversePermutation? = some inv)
    {dims syms ys : Array Int} (hd : dims.size = m.numDims) (hm : m.eval dims syms = some ys)
    (syms' : Array Int) : inv.eval ys syms' = some dims := by
  unfold inversePermutation? at h
  by_cases hs : m.numSymbols = 0
  · simp only [hs, guard, ite_true] at h
    cases hr : (Array.range m.numDims).mapM (fun d =>
        (m.results.findIdx? (· == AffineExpr.dim d)).map AffineExpr.dim) with
    | none => simp [hr] at h
    | some r =>
      simp [hr] at h
      subst h
      obtain ⟨hrsize, hri⟩ := mapM_eq_some_getElem hr
      obtain ⟨hysize, hyi⟩ := mapM_eq_some_getElem hm
      simp only [eval]
      refine mapM_eq_some_of_getElem (by simp at hrsize; omega) (fun d hdr => ?_)
      have hd' : d < m.numDims := by simp at hrsize; omega
      have h1 := hri d (by simpa using hd')
      simp only [Array.getElem_range, Array.getElem?_eq_getElem hdr] at h1
      cases hk : m.results.findIdx? (· == AffineExpr.dim d) with
      | none => simp [hk] at h1
      | some k =>
        simp only [hk, Option.map_some, Option.some.injEq] at h1
        rw [← h1]
        obtain ⟨hk1, hk2, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hk
        simp only [beq_iff_eq] at hk2
        have h2 := hyi k hk1
        rw [hk2] at h2
        simp only [AffineExpr.eval_dim] at h2 ⊢
        rw [← h2]
  · simp only [hs, guard, ite_false] at h
    cases h

/-! ## Projected permutations -/

/--
  Characterization of `isProjectedPermutation`: no symbols, every result is an
  in-range dimension (or the constant `0` if allowed), and no dimension appears twice.
-/
theorem isProjectedPermutation_iff (m : AffineMap) (z : Bool) :
    m.isProjectedPermutation z = true ↔
      m.numSymbols = 0 ∧ m.numResults ≤ m.numInputs ∧
      (∀ e ∈ m.results, (∃ d, e = .dim d ∧ d < m.numDims) ∨ (z = true ∧ e = .const 0)) ∧
      m.resultDimPositions.toList.Nodup := by
  simp only [isProjectedPermutation, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Array.all_eq_true_iff_forall_mem, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  refine forall_congr' fun e => imp_congr_right fun _ => ?_
  cases e <;> simp


/-! ## Full simplification -/

/-- Construction-time folding preserves successful evaluation, even for partial environments. -/
theorem eval_simplify {m : AffineMap} {d s ys : Array Int} (h : m.eval d s = some ys) :
    m.simplify.eval d s = some ys := by
  simp only [eval, simplify, Array.mapM_map]
  exact mapM_eq_some_of_refines h (fun _ _ _ hb => AffineExpr.eval_simplify hb)

/-- `AffineMap.simplifyFull` preserves the values of the map on inputs of the right size. -/
theorem eval_simplifyFull {m : AffineMap} {d s ys : Array Int} (hd : m.numDims ≤ d.size)
    (hs : m.numSymbols ≤ s.size) (h : m.eval d s = some ys) :
    m.simplifyFull.eval d s = some ys := by
  simp only [eval, simplifyFull, Array.mapM_map]
  exact mapM_eq_some_of_refines h (fun e _ b hb => AffineExpr.eval_simplifyFull hd hs hb)

end AffineMap

end Veir
