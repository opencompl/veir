-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

module

public import CTree.Defs
public import CTree.Iter
public import CTree.Interp
public import CTree.CodeAttr
import all CTree.Defs
import all Init.Internal.Order.Basic
import all CTree.Iter
import all CTree.Interp

/-!
# Running CTree programs fast: `Code`

Running a CTree by unfolding it is slow when the tree is built with `bind`, `iter`, `interp` and
`interp_mrec`: a left-nested `bind` is re-normalized at every step, and an event under `d`
nested `interp`s goes through `2^d` τ-nodes. This module gives such programs a second, syntactic
form that runs in amortized constant time per step, and proves that running it gives the same
result.

* `Code C E α` is a program as syntax: `ret`, `tau`, `vis`, `bind`, `iter`, `interp`,
  `interp_mrec`, and `lift`, which embeds an existing CTree as a leaf. `Code C E` is a `Monad`,
  and `Code.trigger`, `Code.choose`, `Code.iter`, `Code.interp`, `Code.interp_mrec` and
  `Code.mrec` mirror the CTree functions of the same names.
* `Code.den : Code C E α → CTree E C α` is its meaning, by structural recursion into the CTree
  functions of the same names, so `(Code.iter b i).den = CTree.iter (fun j => (b j).den) i`
  holds by `rfl`, and likewise for every constructor. The simp set `code_den` collects these.
* `CTree.run` runs a CTree: `tau1` is skipped, a choice is resolved by a handler, an event stops
  the run. It is a `partial_fixpoint` into any CCPO.
* `Code.run c = CTree.run c.den` by definition, and `@[csimp] Code.run_eq_runFast` makes the
  compiler run it on a CEK-style machine (`Code.runFast`) instead.

So a program written once as `Code` has a CTree meaning for proofs, `c.den`, and a fast
executable, `c.run`, with a proof that they agree.
-/

@[expose] public section

namespace CTree
open Lean.Order

/-! ## One-layer unfolding of `interp` and `interp_mrec` -/
section unfold
variable {EIn FIn E'In CIn X Y Z : Type u} {E : EIn → Type u} {F : FIn → Type u}
  {E' : E'In → Type u} {C : CIn → Type u}

theorem bind_bind (x : CTree E C X) (f : X → CTree E C Y) (g : Y → CTree E C Z) :
    CTree.bind (CTree.bind x f) g = CTree.bind x (fun v => CTree.bind (f v) g) :=
  CTree.bind_assoc x f g

theorem interp_ret (h : (i : EIn) → CTree F C (E i)) (r : X) :
    CTree.interp h (CTree.ret r : CTree E C X) = CTree.ret r := by
  rw [CTree.interp, CTree.iter]; simp <;> rfl

theorem interp_tauG (h : (i : EIn) → CTree F C (E i)) i (k : (C1 ⊕ₑ C) i → CTree E C X) :
    CTree.interp h (CTree.tauG i k) =
      CTree.tauG i (fun x => CTree.tau1 (CTree.interp h (k x))) := by
  rw [CTree.interp, CTree.iter]; simp <;> rfl

theorem interp_vis (h : (i : EIn) → CTree F C (E i)) i (k : E i → CTree E C X) :
    CTree.interp h (CTree.vis i k) =
      CTree.bind (h i) (fun o => CTree.tau1 (CTree.interp h (k o))) := by
  rw [CTree.interp, CTree.iter]; simp <;> rfl

theorem interp_mrec_ret (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)) (r : X) :
    CTree.interp_mrec h (CTree.ret r) = CTree.ret r := by
  rw [CTree.interp_mrec, CTree.iter]; simp <;> rfl

theorem interp_mrec_tauG (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)) i
    (k : (C1 ⊕ₑ C) i → CTree (E ⊕ₑ E') C X) :
    CTree.interp_mrec h (CTree.tauG i k) =
      CTree.tauG i (fun x => CTree.tau1 (CTree.interp_mrec h (k x))) := by
  rw [CTree.interp_mrec, CTree.iter]; simp <;> rfl

theorem interp_mrec_vis_inl (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)) i
    (k : E i → CTree (E ⊕ₑ E') C X) :
    CTree.interp_mrec h (CTree.vis (.inl i) k) =
      CTree.tau1 (CTree.interp_mrec h (CTree.bind (h i) k)) := by
  rw [CTree.interp_mrec, CTree.iter]; simp <;> rfl

theorem interp_mrec_vis_inr (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)) i
    (k : E' i → CTree (E ⊕ₑ E') C X) :
    CTree.interp_mrec h (CTree.vis (.inr i) k) =
      CTree.vis i (fun x => CTree.tau1 (CTree.interp_mrec h (k x))) := by
  rw [CTree.interp_mrec, CTree.iter]; simp <;> rfl

/-- `n` `tau1` nodes in front of `x`. -/
def taus (n : Nat) (x : CTree E C X) : CTree E C X :=
  match n with
  | 0 => x
  | n + 1 => CTree.tau1 (taus n x)

theorem taus_add (a b : Nat) (x : CTree E C X) : taus a (taus b x) = taus (b + a) x := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [taus, ih]; rfl

theorem interp_taus (h : (i : EIn) → CTree F C (E i)) (n : Nat) (x : CTree E C X) :
    CTree.interp h (taus n x) = taus (2 * n) (CTree.interp h x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    simp only [taus, CTree.tau1_def, interp_tauG, ih]

theorem interp_mrec_taus (h : (i : EIn) → CTree (E ⊕ₑ E') C (E i)) (n : Nat)
    (x : CTree (E ⊕ₑ E') C X) :
    CTree.interp_mrec h (taus n x) = taus (2 * n) (CTree.interp_mrec h x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    simp only [taus, CTree.tau1_def, interp_mrec_tauG, ih]

end unfold

/-! ## Programs as syntax -/

/--
A CTree program as syntax. The effects `E` are an index because `interp` and `interp_mrec`
change them; so is the choice family `C`, which no constructor changes.
-/
inductive Code {CIn : Type u} (C : CIn → Type u) : {EIn : Type u} → (EIn → Type u) →
    Type u → Type (u + 1) where
  | ret {EIn α : Type u} {E : EIn → Type u} (v : α) : Code C E α
  /-- `CTree.tauG`: `inl .c1` is a silent step, `inr c` a choice of `C c`. -/
  | tau {EIn α : Type u} {E : EIn → Type u} (i : C1In ⊕ CIn)
      (k : (C1 ⊕ₑ C) i → Code C E α) : Code C E α
  | vis {EIn α : Type u} {E : EIn → Type u} (i : EIn)
      (k : E i → Code C E α) : Code C E α
  | bind {EIn α β : Type u} {E : EIn → Type u} (c : Code C E β)
      (f : β → Code C E α) : Code C E α
  | iter {EIn α I : Type u} {E : EIn → Type u}
      (body : I → Code C E (I ⊕ α)) (i : I) : Code C E α
  | interp {EIn FIn α : Type u} {E : EIn → Type u} {F : FIn → Type u}
      (h : (i : EIn) → Code C F (E i)) (c : Code C E α) : Code C F α
  | interp_mrec {EIn E'In α : Type u} {E : EIn → Type u} {E' : E'In → Type u}
      (h : (i : EIn) → Code C (E ⊕ₑ E') (E i)) (c : Code C (E ⊕ₑ E') α) :
      Code C E' α
  /-- An existing CTree as a leaf; the machine unfolds it one node per step. -/
  | lift {EIn α : Type u} {E : EIn → Type u} (t : CTree E C α) :
      Code C E α

namespace Code
variable {EIn CIn α β : Type u} {E : EIn → Type u} {C : CIn → Type u}

instance : Monad (Code C E) where
  pure := .ret
  bind := .bind

/-- An existing CTree computation is a `Code` computation. -/
instance : MonadLift (CTree E C) (Code C E) where
  monadLift := .lift

/-- `CTree.tau1` -/
abbrev tau1 (c : Code C E α) : Code C E α := .tau (.inl .c1) (fun _ => c)

/-- `CTree.trigger` -/
abbrev trigger {SubEIn : Type u} {SubE : SubEIn → Type u} [SubE -< E] (i : SubEIn) :
    Code C E (SubE i) :=
  .vis (Subeffect.mapEff SubE E i) (fun x => .ret (Subeffect.mapCont SubE E i x))

/-- `CTree.choose` -/
abbrev choose {SubCIn : Type u} {SubC : SubCIn → Type u} [SubC -< C] (i : SubCIn) :
    Code C E (SubC i) :=
  .tau (.inr (Subeffect.mapEff SubC C i)) (fun x => .ret (Subeffect.mapCont SubC C i x))

/-- `CTree.mrec` -/
abbrev mrec {E'In : Type u} {E' : E'In → Type u} (h : (i : EIn) → Code C (E ⊕ₑ E') (E i))
    (i : EIn) : Code C E' (E i) :=
  .interp_mrec h (h i)

/-- The CTree a program denotes. -/
def den {CIn : Type u} {C : CIn → Type u} : {EIn : Type u} → {E : EIn → Type u} →
    {α : Type u} → Code C E α → CTree E C α
  | _, _, _, .ret v => CTree.ret v
  | _, _, _, .tau i k => CTree.tauG i (fun x => (k x).den)
  | _, _, _, .vis i k => CTree.vis i (fun x => (k x).den)
  | _, _, _, .bind c f => CTree.bind c.den (fun x => (f x).den)
  | _, _, _, .iter b i => CTree.iter (fun j => (b j).den) i
  | _, _, _, .interp h c => CTree.interp (fun i => (h i).den) c.den
  | _, _, _, .interp_mrec h c => CTree.interp_mrec (fun i => (h i).den) c.den
  | _, _, _, .lift t => t

/-! The meaning of each construct, all by `rfl`. -/

@[code_den] theorem den_ret (v : α) : (Code.ret v : Code C E α).den = CTree.ret v := rfl
@[code_den] theorem den_pure (v : α) : (pure v : Code C E α).den = pure v := rfl
@[code_den] theorem den_tau (i : C1In ⊕ CIn) (k : (C1 ⊕ₑ C) i → Code C E α) :
    (Code.tau i k).den = CTree.tauG i (fun x => (k x).den) := rfl
@[code_den] theorem den_vis (i : EIn) (k : E i → Code C E α) :
    (Code.vis i k).den = CTree.vis i (fun x => (k x).den) := rfl
@[code_den] theorem den_bind (c : Code C E β) (f : β → Code C E α) :
    (c >>= f).den = CTree.bind c.den (fun x => (f x).den) := rfl
@[code_den] theorem den_bind' (c : Code C E β) (f : β → Code C E α) :
    (Code.bind c f).den = CTree.bind c.den (fun x => (f x).den) := rfl
@[code_den] theorem den_iter {I : Type u} (b : I → Code C E (I ⊕ α)) (i : I) :
    (Code.iter b i).den = CTree.iter (fun j => (b j).den) i := rfl
@[code_den] theorem den_interp {FIn : Type u} {F : FIn → Type u} (h : (i : EIn) → Code C F (E i))
    (c : Code C E α) : (Code.interp h c).den = CTree.interp (fun i => (h i).den) c.den := rfl
@[code_den] theorem den_interp_mrec {E'In : Type u} {E' : E'In → Type u}
    (h : (i : EIn) → Code C (E ⊕ₑ E') (E i)) (c : Code C (E ⊕ₑ E') α) :
    (Code.interp_mrec h c).den = CTree.interp_mrec (fun i => (h i).den) c.den := rfl
@[code_den] theorem den_mrec {E'In : Type u} {E' : E'In → Type u}
    (h : (i : EIn) → Code C (E ⊕ₑ E') (E i)) (i : EIn) :
    (Code.mrec h i).den = CTree.mrec (fun i => (h i).den) i := by
  rw [CTree.mrec]; rfl
@[code_den] theorem den_lift (t : CTree E C α) : (Code.lift t).den = t := rfl
@[code_den] theorem den_monadLift (t : CTree E C α) : (monadLift t : Code C E α).den = t := rfl
@[code_den] theorem den_trigger {SubEIn : Type u} {SubE : SubEIn → Type u} [SubE -< E]
    (i : SubEIn) : (Code.trigger (C := C) (SubE := SubE) i : Code C E _).den = CTree.trigger i := by
  rw [CTree.trigger_def]; rfl
@[code_den] theorem den_choose {SubCIn : Type u} {SubC : SubCIn → Type u} [SubC -< C]
    (i : SubCIn) :
    (Code.choose (E := E) (SubC := SubC) i).den = CTree.choose (E := E) (C := C) i := by
  rw [CTree.choose_def, CTree.tau_def]; rfl
@[code_den] theorem den_tau1 (c : Code C E α) : (tau1 c).den = CTree.tau1 c.den := by
  rw [CTree.tau1_def]; rfl
@[code_den] theorem den_ite (p : Prop) [Decidable p] (a b : Code C E α) :
    (if p then a else b).den = if p then a.den else b.den := by
  split <;> rfl
@[code_den] theorem den_dite (p : Prop) [Decidable p] (a : p → Code C E α)
    (b : ¬ p → Code C E α) :
    (if h : p then a h else b h).den = if h : p then (a h).den else (b h).den := by
  split <;> rfl

/-- The continuation of one `iter` round. -/
def iterK {I : Type u} (b : I → Code C E (I ⊕ α)) : I ⊕ α → Code C E α
  | .inl j => tau1 (.iter b j)
  | .inr r => .ret r

end Code

/--
`code_den` rewrites `Code.den` of a program into the CTree it denotes: it pushes `den` through
every construct with the `code_den` simp set, and splits a `match` that `den` cannot pass. Such a
`match` usually appears on both sides of the goal, with `den` inside its branches on one side and
outside on the other, so it splits both and identifies the two scrutinee equations.
-/
macro "code_den" : tactic => `(tactic| (
  repeat (first
    | rfl
    | simp only [code_den]
    | simp only [*, code_den]
    | (split <;> split <;>
        (try (rename_i a ha b hb; cases ha.symm.trans hb)) <;> (try (simp_all; done)))
    | split)))

/-! ## The machine

A state is the current program, a segment of `bind` frames above the innermost handler, and the
rest of the stack: handlers (`interp`, `interp_mrec`), each followed by the segment of the
computation it is installed in. An event looks only at the first handler. -/

/-- A handler on the stack, turning `E` events into `F` computations. -/
inductive Delim {CIn : Type u} (C : CIn → Type u) : {EIn : Type u} → (EIn → Type u) →
    {FIn : Type u} → (FIn → Type u) → Type (u + 1) where
  | interp {EIn FIn : Type u} {E : EIn → Type u} {F : FIn → Type u}
      (h : (i : EIn) → Code C F (E i)) : Delim C E F
  | interp_mrec {EIn E'In : Type u} {E : EIn → Type u} {E' : E'In → Type u}
      (h : (i : EIn) → Code C (E ⊕ₑ E') (E i)) : Delim C (E ⊕ₑ E') E'

/--
Frames with the effects `E`, taking a value of type `α` to `β`. `resume` is the rest of a
handled event: on answer `o` it reinstalls the captured segment `s` under the handler `d` and
runs `kont o`.
-/
inductive Seg {CIn : Type u} (C : CIn → Type u) : {EIn : Type u} → (EIn → Type u) →
    Type u → Type u → Type (u + 1) where
  | nil {EIn α : Type u} {E : EIn → Type u} : Seg C E α α
  | bind {EIn α β γ : Type u} {E : EIn → Type u}
      (f : α → Code C E β) (k : Seg C E β γ) : Seg C E α γ
  | resume {EIn FIn α β γ δ : Type u} {E : EIn → Type u} {F : FIn → Type u}
      (kont : δ → Code C E α) (s : Seg C E α β) (d : Delim C E F)
      (k : Seg C F β γ) : Seg C F δ γ

/-- The stack below the top segment, ending in effects `T` and result type `t`. -/
inductive Rest {TIn CIn : Type u} (T : TIn → Type u) (C : CIn → Type u) (t : Type u) :
    {EIn : Type u} → (EIn → Type u) → Type u → Type (u + 1) where
  | nil : Rest T C t T t
  | cons {EIn FIn β γ : Type u} {E : EIn → Type u} {F : FIn → Type u}
      (d : Delim C E F) (s : Seg C F β γ)
      (k : Rest T C t F γ) : Rest T C t E β

/-- A machine state that ends with effects `T` and result type `t`. -/
structure St {TIn CIn : Type u} (T : TIn → Type u) (C : CIn → Type u) (t : Type u) where
  {EIn : Type u}
  {E : EIn → Type u}
  {α β : Type u}
  c : Code C E α
  s : Seg C E α β
  r : Rest T C t E β

/-- What one machine step shows: a result, a choice, an event, or silent steps. -/
inductive Out {TIn CIn : Type u} (T : TIn → Type u) (C : CIn → Type u) (t : Type u)
    (X : Type (u + 1)) where
  | ret (v : t)
  | tau (i : C1In ⊕ CIn) (k : (C1 ⊕ₑ C) i → X)
  | vis (i : TIn) (k : T i → X)
  /-- one or more `tau1` in the denotation -/
  | skip (x : X)

section machine
variable {TIn CIn t : Type u} {T : TIn → Type u} {C : CIn → Type u}

/-- One node of an embedded CTree. -/
def liftAdm {EIn α β : Type u} {E : EIn → Type u} (x : CTree E C α) (s : Seg C E α β)
    (r : Rest T C t E β) : Out T C t (St T C t) ⊕ St T C t :=
  match x.unfold with
  | .ret v => .inr ⟨.ret v, s, r⟩
  | .tau i k => .inl (.tau i (fun y => ⟨.lift (k y), s, r⟩))
  | .vis i k => .inr ⟨.vis i (fun y => .lift (k y)), s, r⟩

/-- One transition: an output, or an administrative step to another state. -/
def St.adm : St T C t → Out T C t (St T C t) ⊕ St T C t
  | ⟨.ret v, .nil, .nil⟩ => .inl (.ret v)
  | ⟨.ret v, .bind f s, r⟩ => .inr ⟨f v, s, r⟩
  | ⟨.ret v, .resume kont s0 d s, r⟩ => .inl (.skip ⟨kont v, s0, .cons d s r⟩)
  | ⟨.ret v, .nil, .cons _ s r⟩ => .inr ⟨.ret v, s, r⟩
  | ⟨.tau i k, s, r⟩ => .inl (.tau i (fun x => ⟨k x, s, r⟩))
  | ⟨.vis i k, s, .nil⟩ => .inl (.vis i (fun x => ⟨k x, s, .nil⟩))
  | ⟨.vis i k, s, .cons (.interp h) s' r⟩ => .inr ⟨h i, .resume k s (.interp h) s', r⟩
  | ⟨.vis i k, s, .cons (.interp_mrec h) s' r⟩ =>
      match i, k with
      | .inl i, k => .inl (.skip ⟨h i, .bind k s, .cons (.interp_mrec h) s' r⟩)
      | .inr i, k => .inr ⟨.vis i .ret, .resume k s (.interp_mrec h) s', r⟩
  | ⟨.bind c f, s, r⟩ => .inr ⟨c, .bind f s, r⟩
  | ⟨.iter b i, s, r⟩ => .inr ⟨b i, .bind (Code.iterK b) s, r⟩
  | ⟨.interp h c, s, r⟩ => .inr ⟨c, .nil, .cons (.interp h) s r⟩
  | ⟨.interp_mrec h c, s, r⟩ => .inr ⟨c, .nil, .cons (.interp_mrec h) s r⟩
  | ⟨.lift x, s, r⟩ => liftAdm x s r

/-! ### Administrative steps terminate -/

/-- `s'` follows `s` by one administrative step. -/
def Adm (s' s : St T C t) : Prop := s.adm = .inr s'

theorem acc_of_inl {s : St T C t} {o} (h : s.adm = .inl o) : Acc Adm s :=
  Acc.intro _ fun s' (h' : s.adm = .inr s') => by rw [h] at h'; cases h'

theorem acc_of_inr {s s' : St T C t} (h : s.adm = .inr s') (ha : Acc Adm s') : Acc Adm s :=
  Acc.intro _ fun s'' (h'' : s.adm = .inr s'') => by
    rw [h] at h''
    obtain rfl := Sum.inr.inj h''
    exact ha

/-- Every event raised above `r` reaches an output in finitely many administrative steps. -/
def VisOK {EIn β : Type u} {E : EIn → Type u} (r : Rest T C t E β) : Prop :=
  ∀ {α : Type u} (s : Seg C E α β) (i : EIn) (k : E i → Code C E α),
    Acc Adm (⟨.vis i k, s, r⟩ : St T C t)

def GoodS {EIn α β : Type u} {E : EIn → Type u} (s : Seg C E α β) (r : Rest T C t E β) : Prop :=
  (∀ v : α, Acc Adm (⟨.ret v, s, r⟩ : St T C t)) ∧ VisOK r

theorem acc_code {EIn α : Type u} {E : EIn → Type u} (c : Code C E α) :
    ∀ {β : Type u} (s : Seg C E α β) (r : Rest T C t E β), GoodS s r →
      Acc Adm (⟨c, s, r⟩ : St T C t) := by
  induction c with
  | ret v => intro β s r hg; exact hg.1 v
  | tau i k _ => intro β s r _; exact acc_of_inl rfl
  | vis i k _ => intro β s r hg; exact hg.2 s i k
  | bind c f ihc ihf =>
    intro β s r hg
    exact acc_of_inr rfl (ihc (.bind f s) r ⟨fun v => acc_of_inr rfl (ihf v s r hg), hg.2⟩)
  | iter b i ih =>
    intro β s r hg
    refine acc_of_inr rfl (ih i (.bind (Code.iterK b) s) r ⟨fun v => ?_, hg.2⟩)
    cases v with
    | inl j => exact acc_of_inr rfl (acc_of_inl rfl)
    | inr x => exact acc_of_inr rfl (hg.1 x)
  | interp h c ihh ihc =>
    intro β s r hg
    refine acc_of_inr rfl
      (ihc .nil (.cons (.interp h) s r) ⟨fun v => acc_of_inr rfl (hg.1 v), ?_⟩)
    intro α' s0 i k
    exact acc_of_inr rfl (ihh i (.resume k s0 (.interp h) s) r ⟨fun _ => acc_of_inl rfl, hg.2⟩)
  | interp_mrec h c _ ihc =>
    intro β s r hg
    refine acc_of_inr rfl
      (ihc .nil (.cons (.interp_mrec h) s r) ⟨fun v => acc_of_inr rfl (hg.1 v), ?_⟩)
    intro α' s0 i k
    cases i with
    | inl i => exact acc_of_inl rfl
    | inr i => exact acc_of_inr rfl (hg.2 _ i _)
  | lift x =>
    intro β s r hg
    have e : St.adm (⟨.lift x, s, r⟩ : St T C t) = liftAdm x s r := rfl
    unfold liftAdm at e
    split at e
    · exact acc_of_inr e (hg.1 _)
    · exact acc_of_inl e
    · exact acc_of_inr e (hg.2 _ _ _)

theorem visOK_all {EIn β : Type u} {E : EIn → Type u} : (r : Rest T C t E β) → VisOK r
  | .nil => fun _ _ _ => acc_of_inl rfl
  | .cons (.interp h) _ r' => fun _ i _ =>
      acc_of_inr rfl (acc_code (h i) _ r' ⟨fun _ => acc_of_inl rfl, visOK_all r'⟩)
  | .cons (.interp_mrec _) _ r' => fun _ i _ => by
      cases i with
      | inl i => exact acc_of_inl rfl
      | inr i => exact acc_of_inr rfl (visOK_all r' _ i _)

theorem accRet : {EIn α β : Type u} → {E : EIn → Type u} →
    (s : Seg C E α β) → (r : Rest T C t E β) → (v : α) → Acc Adm (⟨.ret v, s, r⟩ : St T C t)
  | _, _, _, _, .bind f k, r, v =>
    acc_of_inr rfl (acc_code (f v) k r ⟨fun w => accRet k r w, visOK_all r⟩)
  | _, _, _, _, .resume .., _, _ => acc_of_inl rfl
  | _, _, _, _, .nil, .nil, _ => acc_of_inl rfl
  | _, _, _, _, .nil, .cons _ s' r', v => acc_of_inr rfl (accRet s' r' v)
termination_by _ _ _ _ s r => (sizeOf r, sizeOf s)

theorem adm_wf : WellFounded (@Adm TIn CIn t T C) :=
  ⟨fun ⟨c, s, r⟩ => acc_code c s r ⟨accRet s r, visOK_all r⟩⟩

instance (priority := high) : WellFoundedRelation (St T C t) := ⟨Adm, adm_wf⟩

set_option linter.unusedVariables false in
/-- One observable step: finitely many administrative steps, then an output. -/
def St.step (s : St T C t) : Out T C t (St T C t) :=
  match h : s.adm with
  | .inl o => o
  | .inr s' => St.step s'
termination_by s
decreasing_by exact h

theorem St.step_inl {s : St T C t} {o} (h : s.adm = .inl o) : s.step = o := by
  rw [St.step]; split <;> simp_all
theorem St.step_inr {s s' : St T C t} (h : s.adm = .inr s') : s.step = s'.step := by
  rw [St.step]; split <;> simp_all

/-! ### What a state means -/

def Delim.sem {EIn FIn β : Type u} {E : EIn → Type u} {F : FIn → Type u} :
    Delim C E F → CTree E C β → CTree F C β
  | .interp h, x => CTree.interp (fun i => (h i).den) x
  | .interp_mrec h, x => CTree.interp_mrec (fun i => (h i).den) x

def Seg.sem {EIn α β : Type u} {E : EIn → Type u} : Seg C E α β → CTree E C α → CTree E C β
  | .nil, x => x
  | .bind f k, x => k.sem (CTree.bind x (fun v => (f v).den))
  | .resume kont s d k, x =>
      k.sem (CTree.bind x (fun o => CTree.tau1 (d.sem (s.sem (kont o).den))))

def Rest.sem {EIn β : Type u} {E : EIn → Type u} : Rest T C t E β → CTree E C β → CTree T C t
  | .nil, x => x
  | .cons d s k, x => k.sem (s.sem (d.sem x))

/-- How many `tau1` one `tau1` becomes below all the handlers: `2 ^ (number of handlers)`. -/
def Rest.mult {EIn β : Type u} {E : EIn → Type u} : Rest T C t E β → Nat
  | .nil => 1
  | .cons _ _ k => 2 * k.mult

def St.sem (s : St T C t) : CTree T C t := s.r.sem (s.s.sem s.c.den)

section semlemmas
variable {EIn FIn α β γ : Type u} {E : EIn → Type u} {F : FIn → Type u}

theorem Seg.sem_bind (s : Seg C E α β) (x : CTree E C γ) (f : γ → CTree E C α) :
    s.sem (CTree.bind x f) = CTree.bind x (fun v => s.sem (f v)) := by
  induction s generalizing γ with
  | nil => rfl
  | bind g k ih => simp only [Seg.sem, bind_bind, ih]
  | resume kont s0 d k _ ih => simp only [Seg.sem, bind_bind, ih]

theorem Seg.sem_tauG (s : Seg C E α β) i (K : (C1 ⊕ₑ C) i → CTree E C α) :
    s.sem (CTree.tauG i K) = CTree.tauG i (fun x => s.sem (K x)) := by
  induction s with
  | nil => rfl
  | bind g k ih => simp only [Seg.sem, CTree.CTree.bind_tau, ih]
  | resume kont s0 d k _ ih => simp only [Seg.sem, CTree.CTree.bind_tau, ih]

theorem Seg.sem_vis (s : Seg C E α β) i (K : E i → CTree E C α) :
    s.sem (CTree.vis i K) = CTree.vis i (fun x => s.sem (K x)) := by
  induction s with
  | nil => rfl
  | bind g k ih => simp only [Seg.sem, CTree.CTree.bind_vis, ih]
  | resume kont s0 d k _ ih => simp only [Seg.sem, CTree.CTree.bind_vis, ih]

theorem Seg.sem_taus (s : Seg C E α β) (n : Nat) (x : CTree E C α) :
    s.sem (taus n x) = taus n (s.sem x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [taus, CTree.tau1_def, Seg.sem_tauG, ih]

theorem Seg.sem_tau1 (s : Seg C E α β) (x : CTree E C α) :
    s.sem (CTree.tau1 x) = CTree.tau1 (s.sem x) := Seg.sem_taus s 1 x

theorem Delim.sem_ret (d : Delim C E F) (v : β) : d.sem (CTree.ret v) = CTree.ret v := by
  cases d <;> simp only [Delim.sem, interp_ret, interp_mrec_ret]

theorem Delim.sem_tauG (d : Delim C E F) i (K : (C1 ⊕ₑ C) i → CTree E C β) :
    d.sem (CTree.tauG i K) = CTree.tauG i (fun x => CTree.tau1 (d.sem (K x))) := by
  cases d <;> simp only [Delim.sem, interp_tauG, interp_mrec_tauG]

theorem Delim.sem_taus (d : Delim C E F) (n : Nat) (x : CTree E C β) :
    d.sem (taus n x) = taus (2 * n) (d.sem x) := by
  cases d <;> simp only [Delim.sem, interp_taus, interp_mrec_taus]

theorem Rest.mult_pos (r : Rest T C t E β) : 0 < r.mult := by
  induction r with
  | nil => simp [Rest.mult]
  | cons _ _ _ ih => simp only [Rest.mult]; omega

theorem Rest.sem_taus (r : Rest T C t E β) (n : Nat) (x : CTree E C β) :
    r.sem (taus n x) = taus (n * r.mult) (r.sem x) := by
  induction r generalizing n with
  | nil => simp [Rest.sem, Rest.mult]
  | cons d s k ih =>
    simp only [Rest.sem, Delim.sem_taus, Seg.sem_taus, ih, Rest.mult]
    congr 1
    rw [Nat.mul_left_comm, Nat.mul_assoc]

theorem Rest.sem_tauG (r : Rest T C t E β) i (K : (C1 ⊕ₑ C) i → CTree E C β) :
    r.sem (CTree.tauG i K) = CTree.tauG i (fun x => taus (r.mult - 1) (r.sem (K x))) := by
  induction r with
  | nil => rfl
  | cons d s k ih =>
    have hp := k.mult_pos
    simp only [Rest.sem, Delim.sem_tauG, Seg.sem_tauG, ih, Rest.mult]
    congr 1; funext x
    rw [show CTree.tau1 (d.sem (K x)) = taus 1 (d.sem (K x)) from rfl, Seg.sem_taus,
      Rest.sem_taus, taus_add]
    congr 1; omega

theorem Rest.sem_tau1 (r : Rest T C t E β) (x : CTree E C β) :
    r.sem (CTree.tau1 x) = taus (r.mult - 1 + 1) (r.sem x) := by
  have hp := r.mult_pos
  rw [show CTree.tau1 x = taus 1 x from rfl, Rest.sem_taus]
  congr 1; omega

end semlemmas

/-! ### Every step is sound for `St.sem` -/

/-- The denotation `x` of a state is explained by the output `o` of its step. -/
def OutRel (x : CTree T C t) : Out T C t (St T C t) → Prop
  | .ret v => x = CTree.ret v
  | .tau i k => ∃ m, x = CTree.tauG i (fun y => taus m (k y).sem)
  | .vis i k => x = CTree.vis i (fun y => (k y).sem)
  | .skip s' => ∃ m, x = taus (m + 1) s'.sem

def AdmSound (st : St T C t) : Prop :=
  match st.adm with
  | .inl o => OutRel st.sem o
  | .inr st' => st.sem = st'.sem

theorem adm_sound : (st : St T C t) → AdmSound st
  | ⟨.ret v, .nil, .nil⟩ => rfl
  | ⟨.ret v, .bind f s, r⟩ => by
      show St.sem _ = St.sem _
      simp only [St.sem, Seg.sem, Code.den, CTree.CTree.bind_ret]
  | ⟨.ret v, .resume kont s0 d s, r⟩ => by
      show ∃ m, _ = _
      refine ⟨r.mult - 1, ?_⟩
      simp only [St.sem, Seg.sem, Code.den, CTree.CTree.bind_ret, Rest.sem]
      rw [show CTree.tau1 (d.sem (s0.sem (kont v).den)) = taus 1 (d.sem (s0.sem (kont v).den))
        from rfl, Seg.sem_taus, ← Rest.sem_tau1]; rfl
  | ⟨.ret v, .nil, .cons d s r⟩ => by
      show St.sem _ = St.sem _
      simp only [St.sem, Seg.sem, Code.den, Rest.sem, Delim.sem_ret]
  | ⟨.tau i k, s, r⟩ => by
      show ∃ m, _ = _
      exact ⟨r.mult - 1, by simp only [St.sem, Code.den, Seg.sem_tauG, Rest.sem_tauG]⟩
  | ⟨.vis i k, s, .nil⟩ => by
      show _ = _
      simp only [St.sem, Code.den, Seg.sem_vis, Rest.sem]
  | ⟨.vis i k, s, .cons (.interp h) s' r⟩ => by
      show St.sem _ = St.sem _
      simp only [St.sem, Code.den, Seg.sem_vis, Rest.sem, Delim.sem, interp_vis, Seg.sem]
  | ⟨.vis i k, s, .cons (.interp_mrec h) s' r⟩ => by
      cases i with
      | inl i =>
        show ∃ m, _ = _
        refine ⟨(Rest.mult r) - 1, ?_⟩
        simp only [St.sem, Code.den, Rest.sem, Delim.sem, Seg.sem]
        rw [Seg.sem_vis]
        erw [interp_mrec_vis_inl]
        rw [← Rest.sem_tau1, Seg.sem_bind, Seg.sem_tau1]; rfl
      | inr i =>
        show St.sem _ = St.sem _
        simp only [St.sem, Code.den, Rest.sem, Delim.sem, Seg.sem,
          CTree.CTree.bind_vis, CTree.CTree.bind_ret]
        rw [Seg.sem_vis]
        erw [interp_mrec_vis_inr]
  | ⟨.bind c f, s, r⟩ => rfl
  | ⟨.iter b i, s, r⟩ => by
      show St.sem _ = St.sem _
      simp only [St.sem, Code.den, Seg.sem]
      rw [CTree.iter]
      congr 3; funext v
      cases v <;> simp only [Code.iterK, Code.den, CTree.tau1_def, CTree.ret_pure]
  | ⟨.interp h c, s, r⟩ => rfl
  | ⟨.interp_mrec h c, s, r⟩ => rfl
  | ⟨.lift x, s, r⟩ => by
      unfold AdmSound
      have e : St.adm (⟨.lift x, s, r⟩ : St T C t) = liftAdm x s r := rfl
      rw [e]; unfold liftAdm
      have hx := CTree.fold_unfold x
      generalize x.unfold = u at hx ⊢
      cases u with
      | ret v =>
        subst hx
        show St.sem _ = St.sem _
        simp only [St.sem, Code.den, CTree.ret]
      | tau i k => subst hx; exact ⟨r.mult - 1, by
          show r.sem (s.sem (CTree.fold (.tau i k))) = _
          rw [← CTree.tauG, Seg.sem_tauG, Rest.sem_tauG]; rfl⟩
      | vis i k =>
        subst hx
        show St.sem _ = St.sem _
        simp only [St.sem, Code.den, CTree.vis]

theorem step_sound (st : St T C t) : OutRel st.sem st.step := by
  induction st using WellFounded.induction adm_wf with
  | h st ih =>
    have hs := adm_sound st
    unfold AdmSound at hs
    split at hs
    · next o h => rw [St.step_inl h]; exact hs
    · next st' h => rw [St.step_inr h, hs]; exact ih st' h

end machine

/-! ## Running

Both runners are `partial_fixpoint`s into an arbitrary CCPO `γ`; they agree by antisymmetry, each
direction by fixpoint induction. -/

theorem admissible_le {γ : Type v} [CCPO γ] (y : γ) : admissible (fun x : γ => x ⊑ y) := by
  unfold admissible
  exact fun _ hc h => csup_le hc h

section run
variable {TIn CIn t : Type u} {T : TIn → Type u} {C : CIn → Type u}

local instance nonempty_of_ccpo {γ : Type v} [CCPO γ] : Nonempty γ := ⟨bot⟩

/--
Run a CTree: a silent step is skipped, a choice `c` is resolved by `fh c`, a result `r` gives
`onRet r`, and an event `i` stops the run with `onVis i`.

`@[nospecialize]`: a copy specialized in another module would refer to code private to this one,
which the compiler currently rejects for `module`s.
-/
@[nospecialize] def run {γ : Type v} [CCPO γ] (fh : (c : CIn) → C c) (onRet : t → γ)
    (onVis : TIn → γ) (x : CTree T C t) : γ :=
  match x.unfold with
  | .ret r => onRet r
  | .tau (.inl .c1) k => run fh onRet onVis (k PUnit.unit)
  | .tau (.inr c) k => run fh onRet onVis (k (fh c))
  | .vis i _ => onVis i
partial_fixpoint

/-- The machine's runner. -/
def runSt {γ : Type v} [CCPO γ] (fh : (c : CIn) → C c) (onRet : t → γ) (onVis : TIn → γ)
    (s : St T C t) : γ :=
  match s.step with
  | .ret v => onRet v
  | .tau (.inl .c1) k => runSt fh onRet onVis (k PUnit.unit)
  | .tau (.inr c) k => runSt fh onRet onVis (k (fh c))
  | .vis i _ => onVis i
  | .skip s' => runSt fh onRet onVis s'
partial_fixpoint

variable {γ : Type v} [CCPO γ] (fh : (c : CIn) → C c) (onRet : t → γ) (onVis : TIn → γ)

theorem run_tau1 (x : CTree T C t) : run fh onRet onVis (CTree.tau1 x) = run fh onRet onVis x := by
  conv => lhs; rw [run]
  simp only [CTree.unfold_tau1]

theorem run_taus (n : Nat) (x : CTree T C t) :
    run fh onRet onVis (taus n x) = run fh onRet onVis x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [taus, run_tau1, ih]

theorem run_le_runSt (st : St T C t) (m : Nat) :
    run fh onRet onVis (taus m st.sem) ⊑ runSt fh onRet onVis st := by
  refine (run.fixpoint_induct fh onRet onVis)
    (fun f => ∀ (st : St T C t) (m : Nat), f (taus m st.sem) ⊑ runSt fh onRet onVis st)
    ?adm ?step st m
  case adm =>
    apply admissible_pi; intro st; apply admissible_pi; intro m
    exact admissible_apply (fun _ y => y ⊑ runSt fh onRet onVis st) (taus m st.sem)
      (admissible_le _)
  case step =>
    intro f ih st m
    dsimp only
    cases m with
    | succ m =>
      simp only [taus, CTree.unfold_tau1]
      exact ih st m
    | zero =>
      have hs := step_sound st
      rw [runSt]
      simp only [taus]
      generalize st.step = o at hs ⊢
      cases o with
      | ret v => rw [hs]; simp only [CTree.unfold_ret]; exact PartialOrder.rel_refl
      | tau i k =>
        obtain ⟨m', hm⟩ := hs
        rw [hm]
        rcases i with ⟨⟨⟩⟩ | c
        · simp only [CTree.unfold_tauG]; exact ih _ _
        · simp only [CTree.unfold_tauG]; exact ih _ _
      | vis i k => rw [hs]; simp only [CTree.unfold_vis]; exact PartialOrder.rel_refl
      | skip s' =>
        obtain ⟨m', hm⟩ := hs
        rw [hm]
        simp only [taus, CTree.unfold_tau1]
        exact ih s' m'

theorem runSt_le_run (st : St T C t) :
    runSt fh onRet onVis st ⊑ run fh onRet onVis st.sem := by
  refine (runSt.fixpoint_induct fh onRet onVis)
    (fun g => ∀ st : St T C t, g st ⊑ run fh onRet onVis st.sem) ?adm ?step st
  case adm =>
    apply admissible_pi; intro st
    exact admissible_apply (fun st y => y ⊑ run fh onRet onVis st.sem) st (admissible_le _)
  case step =>
    intro g ih st
    dsimp only
    have hs := step_sound st
    generalize st.step = o at hs ⊢
    cases o with
    | ret v => rw [hs, run]; simp only [CTree.unfold_ret]; exact PartialOrder.rel_refl
    | tau i k =>
      obtain ⟨m, hm⟩ := hs
      rw [hm, run]
      rcases i with ⟨⟨⟩⟩ | c
      · simp only [CTree.unfold_tauG, run_taus]; exact ih _
      · simp only [CTree.unfold_tauG, run_taus]; exact ih _
    | vis i k => rw [hs, run]; simp only [CTree.unfold_vis]; exact PartialOrder.rel_refl
    | skip s' =>
      obtain ⟨m, hm⟩ := hs
      rw [hm, run_taus]
      exact ih s'

theorem run_sem (st : St T C t) : run fh onRet onVis st.sem = runSt fh onRet onVis st :=
  PartialOrder.rel_antisymm (run_le_runSt fh onRet onVis st 0) (runSt_le_run fh onRet onVis st)

end run

namespace Code
variable {TIn CIn t : Type u} {T : TIn → Type u} {C : CIn → Type u} {γ : Type v} [CCPO γ]

/-- Run a program: `CTree.run` of what it denotes. Compiled to `Code.runFast`. -/
def run (fh : (c : CIn) → C c) (onRet : t → γ) (onVis : TIn → γ) (c : Code C T t) : γ :=
  CTree.run fh onRet onVis c.den

/-- The machine. -/
def runFast (fh : (c : CIn) → C c) (onRet : t → γ) (onVis : TIn → γ) (c : Code C T t) : γ :=
  runSt fh onRet onVis (⟨c, .nil, .nil⟩ : St T C t)

theorem run_eq_runFast_apply (fh : (c : CIn) → C c) (onRet : t → γ) (onVis : TIn → γ)
    (c : Code C T t) : c.run fh onRet onVis = c.runFast fh onRet onVis :=
  run_sem fh onRet onVis ⟨c, .nil, .nil⟩

@[csimp] theorem run_eq_runFast : @Code.run = @Code.runFast := by
  funext TIn CIn t T C γ _ fh onRet onVis c
  exact run_eq_runFast_apply fh onRet onVis c

end Code

end CTree
