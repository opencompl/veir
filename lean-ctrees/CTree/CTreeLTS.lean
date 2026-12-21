module

public import CTree.Tower
public import CTree.LTS.Defs
public import CTree.Defs
public import CTree.UB
public import CTree.Iter
public import CTree.Interp

public section

/-!

## Building an LTS from a CTree

-/

namespace CTree
open Coinductive LTS Lean.Order

variable {EIn FIn CIn C'In DIn : Type u}
  {E : EIn → Type u} {F : FIn → Type u}
  {C : CIn → Type u} {C' : C'In → Type u} {D : DIn → Type u}
  {α β : Type u} (RR : α → β → Prop)


/--
The 3 observable events for CTrees seen as LTSs:
- an effect is emitted, the environment answers
- an effect with an empty result type is emitted, the environment does not answer
- a final value is returned
-/
inductive CTree.Obs : Type u where
| eff i (x : E i)
| effEmpty (i : EIn)
| val (r : α)

/--
The transition relation for CTrees seen as LTSs
-/
inductive CTree.Trans : label (@CTree.Obs _ E α) → CTree E C α → CTree E C α → Prop where
| tau : Trans .tau (.tauG i k) (k x)
| vis : Trans (.obs (.eff i x)) (.vis i k) (k x)
| visEmpty i k : (E i → False) → Trans (.obs (.effEmpty i)) (.vis i k) .empty
| ret : Trans (.obs (.val r)) (.ret r) .empty

/--
Build an LTS from a CTree
-/
@[expose, reducible]
def CTree.lts (EIn CIn : Type u) (E : EIn → Type u) (C : CIn → Type u) (α : Type u) : LTS :=
  ⟨@CTree.Obs _ E _, CTree E C α, CTree.Trans⟩

/--
Lift a relation between CTree return values to a relation between LTS labels
-/
inductive CTree.Robs (RR : α → β → Prop) : @Obs EIn E α → @Obs EIn E β → Prop where
| eff i (e : E i) : Robs RR (Obs.eff i e) (Obs.eff i e)
| effEmpty i : Robs RR (.effEmpty i) (.effEmpty i)
| val (r : α) (r' : β) : RR r r' → Robs RR (.val r) (.val r')

@[refl]
theorem CTree.Robs.refl (RR : α → α → Prop) [h : Std.Refl RR] :
    ∀ a, Robs (E := E) RR a a := by
  intros a
  cases a
  case eff =>
    constructor
  case val =>
    constructor
    apply h.refl
  case effEmpty i =>
    constructor

instance (α : Type u) (RR : α → α → Prop) [h : Std.Refl RR] :
    Std.Refl (CTree.Robs (E := E) RR) where
  refl := CTree.Robs.refl RR

@[expose]
def CTree.as_state (t : CTree E C α) : (CTree.lts EIn CIn E C α).state := t

@[expose]
def CTree.UB [UB : HasUB EIn] (t : CTree E C α) : Prop :=
  match t.unfold with
  | .vis e _ => UB.isUB e
  | _ => False

@[grind .]
theorem trans_empty : CTree.Trans l CTree.empty t' → False := by
  intros h
  generalize ht : CTree.empty = t at h
  cases h
  case tau i k x =>
    have ht := tauG_eq_tauG _ _ _ _ ht
    subst ht
    cases x
  case vis =>
    grind
  case ret =>
    grind
  case visEmpty =>
    grind

@[grind .]
theorem trans_ret : CTree.Trans l (CTree.ret r) t' → l = .obs (.val r) := by
  intros h
  generalize ht : CTree.ret r = t at h
  cases h <;> grind

@[grind .]
theorem trans_ret' : CTree.Trans l (CTree.ret r) t' → t' = CTree.empty := by
  intros h
  generalize ht : CTree.ret r = t at h
  cases h <;> grind

@[grind .]
theorem trans_tau : CTree.Trans l (CTree.tauG i k) t' → l = .tau := by
  intros h
  generalize ht : CTree.tauG i k = t at h
  cases h <;> grind

@[grind .]
theorem trans_tau' : CTree.Trans .tau (CTree.tauG i k) t' → exists o, t' = k o := by
  intros h
  generalize ht : CTree.tauG i k = t at h
  cases h
  case tau i k x =>
    have ht' := tauG_eq_tauG _ _ _ _ ht
    subst ht'
    have ht' := tauG_eq_tauG' _ _ _ ht
    rw [ht']
    exists x

@[grind .]
theorem trans_vis_empty i (k : E i → CTree E C α) l t'
  (hEmpty : E i → False) (htr : CTree.Trans l (CTree.vis i k) t') :
    l = .obs (.effEmpty i) ∧ t' = .empty := by
  generalize ht : CTree.vis i k = t at htr
  cases htr
  case tau =>
    grind
  case vis i x _ =>
    have ht := vis_eq_vis _ _ _ _ ht
    subst ht
    simp [hEmpty x]
  case ret =>
    grind
  case visEmpty i k h =>
    have ht := vis_eq_vis _ _ _ _ ht
    subst ht
    simp

@[grind .]
theorem trans_vis i (k : E i → CTree E C α) l t' [inh : Inhabited (E i)] :
    CTree.Trans l (CTree.vis i k) t' → exists o, l = .obs (.eff i o) := by
  intros h
  generalize ht : CTree.vis i k = t at h
  cases h
  case tau =>
    grind
  case vis i x k =>
    have ht := vis_eq_vis _ _ _ _ ht
    rw [ht]
    exists x
  case ret =>
    grind
  case visEmpty i k h =>
    have ht := vis_eq_vis _ _ _ _ ht
    subst ht
    have h := h inh.default
    contradiction

@[grind .]
theorem trans_vis' : CTree.Trans (.obs (.eff i o)) (CTree.vis i k) t' → t' = k o := by
  intros h
  generalize ht : CTree.vis i k = t at h
  cases h
  case vis i x k =>
    have ht'' := vis_eq_vis' _ _ _ ht
    subst ht''
    rfl

end CTree

