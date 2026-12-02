/-
Copyright (c) 2018 Simon Hudon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Hudon
-/
module

public import QPFTypes.Theory.PFunctor.Multivariate.Basic
public import QPFTypes.Theory.QPF.Basic
public import QPFTypes.Theory.QPF.IsPolynomial

/-!
# Dependent product and sum of QPFs are QPFs
-/

@[expose] public section

universe w u

namespace QPFTypes.QPF

open MvFunctor

/-
The index type `A` may live in a lower universe `w` than the family `F`;
the universe `max w u` encodes the constraint that `w ≤ max w u`.
-/
variable {n : Nat} {A : Type w}
variable (F : A → TypeVec.{max w u} n → Type (max w u))

/--
Dependent sum of an `n`-ary functor. The sum can range over
data types like `Nat` or over `Type.{u-1}`
-/
def Sigma (v : TypeVec.{max w u} n) : Type (max w u) := Σ α : A, F α v

/--
Dependent product of an `n`-ary functor. The sum can range over
data types like `Nat` or over `Type.{u-1}`
-/
def Pi (v : TypeVec.{max w u} n) : Type (max w u) := ∀ α : A, F α v

instance Sigma.inhabited {α} [Inhabited A] [Inhabited (F default α)] : Inhabited (Sigma F α) :=
  ⟨⟨default, default⟩⟩

instance Pi.inhabited {α} [∀ a, Inhabited (F a α)] : Inhabited (Pi F α) := ⟨fun _a => default⟩

namespace Sigma

instance [∀ α, MvFunctor <| F α] : MvFunctor (Sigma F) where
  map := fun f ⟨a, x⟩ => ⟨a, f <$$> x⟩

variable [∀ α, QPF <| F α]

/-- polynomial functor representation of a dependent sum -/
protected def P : MvPFunctor.{max w u} n := ⟨Σ a, (P (F a)).A, fun x => (P (F x.1)).B x.2⟩

/-- abstraction function for dependent sums -/
protected def abs ⦃α⦄ : Sigma.P F α → Sigma F α
  | ⟨a, f⟩ => ⟨a.1, QPF.abs ⟨a.2, f⟩⟩

/-- representation function for dependent sums -/
protected def repr ⦃α⦄ : Sigma F α → Sigma.P F α
  | ⟨a, f⟩ =>
    let x := QPF.repr f
    ⟨⟨a, x.1⟩, x.2⟩

set_option backward.isDefEq.respectTransparency false in
instance qpf : QPF (Sigma F) where
  P := Sigma.P F
  abs {α} := @Sigma.abs _ _ F _ α
  repr {α} := @Sigma.repr _ _ F _ α
  abs_repr := by
    rintro α ⟨x, f⟩
    have : ⟨(repr f).fst, (repr f).snd⟩ = repr f := by rfl
    simp only [Sigma.abs, Sigma.repr, this, abs_repr]
  abs_map := by
    rintro α β f ⟨x, g⟩
    simp only [Sigma.abs, MvPFunctor.map_eq]
    simp only [(· <$$> ·), ← abs_map, ← MvPFunctor.map_eq]

/-- A dependent sum of polynomial functors is polynomial. -/
instance instIsPolynomial [p : ∀ a, IsPolynomial (F a)] : IsPolynomial (Sigma F) where
  repr_abs {β} x := by
    show Sigma.repr F (Sigma.abs F x) = x
    obtain ⟨⟨a, x⟩, f⟩ := x
    simp only [Sigma.repr, Sigma.abs]
    erw [(p a).repr_abs]

end Sigma

namespace Pi

instance [∀ α, MvFunctor <| F α] : MvFunctor (Pi F) where
  map f x a := f <$$> x a

variable [∀ α, QPF <| F α]

/-- polynomial functor representation of a dependent product -/
protected def P : MvPFunctor.{max w u} n := ⟨∀ a, (P (F a)).A, fun x i => Σ a, (P (F a)).B (x a) i⟩

/-- abstraction function for dependent products -/
protected def abs ⦃α⦄ : Pi.P F α → Pi F α
  | ⟨a, f⟩ => fun x => QPF.abs ⟨a x, fun i y => f i ⟨_, y⟩⟩

/-- representation function for dependent products -/
protected def repr ⦃α⦄ : Pi F α → Pi.P F α
  | f => ⟨fun a => (QPF.repr (f a)).1, fun _i a => (QPF.repr (f _)).2 _ a.2⟩

set_option backward.isDefEq.respectTransparency false in
instance qpf : QPF (Pi F) where
  P := Pi.P F
  abs := @Pi.abs _ _ F _
  repr := @Pi.repr _ _ F _
  abs_repr := by
    rintro α f
    have : ∀ {x}, ⟨(repr (f x)).fst, (repr (f x)).snd⟩ = repr (f x) := by intro; rfl
    simp +instances only [Pi.abs, Pi.repr, this, abs_repr]
  abs_map := by rintro α β f ⟨x, g⟩; simp only [Pi.abs, (· <$$> ·), ← abs_map]; rfl

/-- A dependent product of polynomial functors is polynomial. -/
instance instIsPolynomial [p : ∀ a, IsPolynomial (F a)] : IsPolynomial (Pi F) where
  repr_abs {β} := by
    rintro ⟨a, f⟩
    show Pi.repr F (Pi.abs F _) = _
    simp only [Pi.repr, Pi.abs]
    -- LLM-generated:
    -- `abs`/`repr` act pointwise, by the `abs`/`repr` of each `F b`.
    have h
        : (fun b : A ↦ QPF.repr (QPF.abs (⟨a b, fun i y ↦ f i ⟨b, y⟩⟩ : (QPF.P (F b)) β)))
          = fun b : A ↦ (⟨a b, fun i y ↦ f i ⟨b, y⟩⟩ : (QPF.P (F b)) β) :=
      funext fun _ ↦ IsPolynomial.repr_abs _
    exact congrArg
      (fun k : ∀ b : A, (QPF.P (F b)) β ↦ (⟨fun b ↦ (k b).1, fun i c ↦ (k c.1).2 i c.2⟩ : Pi.P F β))
      h

end Pi

end QPF
