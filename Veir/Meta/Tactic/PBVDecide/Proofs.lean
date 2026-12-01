import Veir.Meta.Tactic.PBVDecide.Basic
import Veir.Data.PBV
import Std.Tactic.BVDecide.Bitblast.BVExpr

namespace Veir.Meta.Tactic.PBVDecide

open Veir.Data.PBV

open Std.Tactic.BVDecide

structure Env where
  atom : Std.HashMap Nat Nat := {}

abbrev TmKind.Sem : TmKind → Type
  | .width => Nat
  | .prop  => Prop

def Tm.denoteWidth (self : WidthTm) (ρ : Env) : Nat :=
  match self with
  | .widthLit val => val
  | .widthAtom id | .widthFVar id _ => ρ.atom[id]!
  | .widthAdd a b => (a.denoteWidth ρ) + (b.denoteWidth ρ)
  | .widthSub a b => (a.denoteWidth ρ) - (b.denoteWidth ρ)
  | .widthMin a b => (a.denoteWidth ρ).min (b.denoteWidth ρ)

def Tm.denoteProp (self : WidthProp) (ρ : Env) : Prop :=
  match self with
  | .widthLt v w => (v.denoteWidth ρ) < (w.denoteWidth ρ)
  | .widthLe v w => (v.denoteWidth ρ) ≤ (w.denoteWidth ρ)
  | .widthEq v w => (v.denoteWidth ρ) = (w.denoteWidth ρ)
  | .and     v w => (v.denoteProp ρ)  ∧ (w.denoteProp ρ)

theorem Tm.width_induction {motive : WidthTm → Prop}
    (lit  : ∀ n, motive (.widthLit n))
    (atom : ∀ i, motive (.widthAtom i))
    (fvar : ∀ i f, motive (.widthFVar i f))
    (add  : ∀ a b, motive a → motive b → motive (.widthAdd a b))
    (sub  : ∀ a b, motive a → motive b → motive (.widthSub a b))
    (min  : ∀ a b, motive a → motive b → motive (.widthMin a b)) :
    ∀ t, motive t
  | .widthLit n     => lit n
  | .widthAtom i    => atom i
  | .widthFVar i f  => fvar i f
  | .widthAdd a b   => add a b (width_induction lit atom fvar add sub min a) (width_induction lit atom fvar add sub min b)
  | .widthSub a b   => sub a b (width_induction lit atom fvar add sub min a) (width_induction lit atom fvar add sub min b)
  | .widthMin a b   => min a b (width_induction lit atom fvar add sub min a) (width_induction lit atom fvar add sub min b)

def TmIdValid (ρ : Env) : WidthTm → Prop
  | .widthFVar id _
  | .widthAtom id => id ∈ ρ.atom
  | _ => True

-- theorem upperBound_correct (bound : Nat) (ρ : Env) (tm : WidthTm)
--     (hρ : ∀ i, (h : i ∈ ρ.atom) → ρ.atom[i]'h ≤ bound)
--     (hρTm : TmIdValid ρ tm) :
--   tm.denote ρ ≤ tm.getUpperBound bound := by
--   induction tm using Tm.width_induction with
--   | lit val =>
--     unfold Tm.denote Tm.getUpperBound
--     simp
--   | atom id
--   | fvar id _ =>
--     apply hρ
--   | add v w vih wih =>
--     apply Nat.add_le_add
--     exact vih
--     exact wih
--   | sub v w vih wih =>
--     unfold Tm.denote Tm.getUpperBound
--     grind
--   | min v w vih wih =>
--     unfold Tm.denote Tm.getUpperBound
--     grind

@[simp]
def NoSub : Tm k → Prop
  | .widthAdd a b
  | .widthEq a b
  | .widthLe a b
  | .widthLt a b
  | .and a b
  | .widthMin a b => NoSub a ∧ NoSub b
  | .widthLit _
  | .widthAtom _
  | .widthFVar _ _ => True
  | .widthSub _ _ => False

abbrev WidthTmNoSub := {t : Tm .width // NoSub t}

def Tm.removeSub (getId : Unit → Nat) : WidthTm → (List WidthProp × WidthTmNoSub)
  | .widthSub v w => Id.run do
    -- s = a - b iff a = s + min(a, b)
    let (vp, v') := Tm.removeSub getId v
    let (wp, w') := Tm.removeSub getId w
    let newVar := Tm.widthAtom (getId ())
    let newProp : WidthProp := .widthEq v' (.widthAdd newVar (.widthMin v' w'))
    let newTm := ⟨newVar, by simp [newVar]⟩
    return (vp ++ wp ++ [newProp], newTm)
  | .widthAdd v w => Id.run do
    let (vp, v') := Tm.removeSub getId v
    let (wp, w') := Tm.removeSub getId w
    let newTm := ⟨Tm.widthAdd v' w', by simp; exact ⟨v'.2, w'.2⟩⟩
    return (vp ++ wp, newTm)
  | .widthMin v w => Id.run do
    let (vp, v') := Tm.removeSub getId v
    let (wp, w') := Tm.removeSub getId w
    let newTm := ⟨Tm.widthMin v' w', by simp; exact ⟨v'.2, w'.2⟩⟩
    return (vp ++ wp, newTm)
  | .widthLit val => ([], ⟨.widthLit val, by simp⟩)
  | .widthAtom id => ([], ⟨.widthAtom id, by simp⟩)
  | .widthFVar id fvar => ([], ⟨.widthFVar id fvar, by simp⟩)

def Tm.toMask : WidthTmNoSub → BVExpr o
  | ⟨.widthLit val, _⟩ => .const (maskOfWidth o val)
  | ⟨.widthAtom id, _⟩
  | ⟨.widthFVar id _, _⟩ => .var id
  | ⟨.widthAdd v w, h⟩ => -- m_v <<< (m_w).cpop ||| m_w
    .bin (@.shiftLeft o o (Tm.toMask ⟨v, h.1⟩) (Tm.toMask ⟨w, h.2⟩)) .or (Tm.toMask ⟨w, h.2⟩)
  | ⟨.widthMin v w, h⟩ => -- m_v &&& m_w
    .bin (Tm.toMask ⟨v, h.1⟩) .and (Tm.toMask ⟨w, h.2⟩)

#eval Tm.denoteWidth (Tm.widthAdd (Tm.widthLit 3) (Tm.widthLit 4)) {}

theorem removeSub_sound (getId : Unit → Nat) (tm : WidthTm) (ρ : Env)
  (hp : ∀ c (hc : c ∈ (tm.removeSub getId).1), c.denoteProp ρ) :
    tm.denoteWidth ρ = (tm.removeSub getId).2.val.denoteWidth ρ := by
  unfold Tm.denoteWidth Tm.removeSub
  simp
