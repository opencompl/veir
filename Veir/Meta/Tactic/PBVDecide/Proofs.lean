import Veir.Meta.Tactic.PBVDecide.Basic
import Veir.Data.PBV
import Std.Tactic.BVDecide.Bitblast.BVExpr

namespace Veir.Meta.Tactic.PBVDecide

open Veir.Data.PBV

open Std.Tactic.BVDecide

structure Env where
  atom : Nat -> Nat

abbrev TmKind.Sem : TmKind → Type
  | .width => Nat
  | .prop  => Prop

def Tm.denote (self : Tm k) (ρ : Env) : k.Sem :=
  match self with
  | .widthLit val => val
  | .widthAtom id | .widthFVar id _ => ρ.atom id
  | .widthAdd a b => (a.denote ρ) + (b.denote ρ)
  | .widthSub a b => (a.denote ρ) - (b.denote ρ)
  | .widthMin a b => (a.denote ρ).min (b.denote ρ)
  | .widthLt  v w => (v.denote ρ) < (w.denote ρ)
  | .widthLe  v w => (v.denote ρ) ≤ (w.denote ρ)
  | .widthEq  v w => (v.denote ρ) = (w.denote ρ)
  | .and      v w => (v.denote ρ) ∧ (w.denote ρ)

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

theorem upperBound_correct (bound : Nat) (ρ : Env) (tm : WidthTm) (hρ : ∀ i, ρ.atom i ≤ bound) :
  tm.denote ρ ≤ tm.getUpperBound bound := by
  induction tm using Tm.width_induction with
  | lit val =>
    unfold Tm.denote Tm.getUpperBound
    simp
  | atom id
  | fvar id _ =>
    apply hρ
  | add v w vih wih =>
    apply Nat.add_le_add
    exact vih
    exact wih
  | sub v w vih wih =>
    unfold Tm.denote Tm.getUpperBound
    grind
  | min v w vih wih =>
    unfold Tm.denote Tm.getUpperBound
    grind

@[simp]
def NoSub : Tm k → Prop
  | .widthSub _ _ => False
  | .widthAdd a b | .widthMin a b => NoSub a ∧ NoSub b
  | _             => True

abbrev WidthTmNoSub := {t : Tm .width // NoSub t}

def Tm.removeSub (getId : Unit → Nat) (p : List WidthProp) : WidthTm → (List WidthProp × WidthTmNoSub)
  | .widthSub v w => Id.run do
    -- s = a - b iff a = s + min(a, b)
    let (vp, v') := Tm.removeSub getId [] v
    let (wp, w') := Tm.removeSub getId [] w
    let newVar := Tm.widthAtom (getId ())
    let newProp : WidthProp := .widthEq v' (.widthAdd newVar (.widthMin v' w'))
    let newTm : WidthTmNoSub := ⟨Tm.widthAdd v' w', by simp; exact ⟨v'.2, w'.2⟩⟩
    return (p ++ vp ++ wp ++ [newProp], newTm)
  | .widthAdd v w => Id.run do
    let (vp, v') := Tm.removeSub getId [] v
    let (wp, w') := Tm.removeSub getId [] w
    let newTm : WidthTmNoSub := ⟨Tm.widthAdd v' w', by simp; exact ⟨v'.2, w'.2⟩⟩
    return (p ++ vp ++ wp, newTm)
  | .widthMin v w => Id.run do
    let (vp, v') := Tm.removeSub getId [] v
    let (wp, w') := Tm.removeSub getId [] w
    let newTm : WidthTmNoSub := ⟨Tm.widthMin v' w', by simp; exact ⟨v'.2, w'.2⟩⟩
    return (p ++ vp ++ wp, newTm)
  | .widthLit val => (p, ⟨.widthLit val, by simp⟩)
  | .widthAtom id => (p, ⟨.widthAtom id, by simp⟩)
  | .widthFVar id fvar => (p, ⟨.widthFVar id fvar, by simp⟩)

def Tm.toMask : WidthTmNoSub → BVExpr o
  | ⟨.widthLit val, _⟩ => .const (maskOfWidth o val)
  | ⟨.widthAtom id, _⟩
  | ⟨.widthFVar id _, _⟩ => .var id
  | ⟨.widthAdd v w, h⟩ => -- m_v <<< (m_w).cpop ||| m_w
    .bin (@.shiftLeft o o (Tm.toMask ⟨v, h.1⟩) (Tm.toMask ⟨w, h.2⟩)) .or (Tm.toMask ⟨w, h.2⟩)
  | ⟨.widthMin v w, h⟩ => -- m_v &&& m_w
    .bin (Tm.toMask ⟨v, h.1⟩) .and (Tm.toMask ⟨w, h.2⟩)
