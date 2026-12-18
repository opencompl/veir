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
# `Code`: CTree programs that run fast

Running a CTree by unfolding it is slow when the tree is built with `bind`, `iter`, `interp` and
`interp_mrec`: a left-nested `bind` is re-normalized at every step, and an event under `d`
nested `interp`s goes through `2^d` τ-nodes. A program written as `Code` instead runs in
amortized constant time per step.

* `Code C E α` is a CTree program as syntax: `ret`, `tau`, `vis`, `bind`, `iter`, `interp`,
  `interp_mrec` and `lift`. `Code C E` is a `Monad`, and `Code.trigger`, `Code.iter`,
  `Code.interp`, `Code.interp_mrec` and `Code.mrec` mirror the CTree functions of the same names.
* `Code.den : Code C E α → CTree E C α` is the CTree a program means. It is structural, so
  `(Code.iter b i).den = CTree.iter (fun j => (b j).den) i` holds by `rfl`, and likewise for every
  constructor; the simp set `code_den` collects these equations.
* `Code.run` runs a program on a CEK-style machine (`St`, `St.step`): a result goes to `onRet`, a
  choice is resolved by the handler `fh`, an event stops the run with `onVis`.
* `CTree.run` runs a CTree directly, by unfolding, and is the version to reason about.
  `Code.run_den` says the two agree: `c.run … = CTree.run … c.den`.

`Code.run_den` is proved in four steps:

1. `St.sem` says which CTree a machine state stands for.
2. `adm_sound` checks each rule of the machine against `St.sem`: an administrative step leaves the
   tree unchanged, and a reported step explains its head node.
3. `adm_wf` says that only finitely many administrative steps separate two reported ones, which is
   what makes `St.step` definable at all.
4. `run_sem` lifts one step to a whole run, by induction on the fixpoints that define `CTree.run`
   and `runSt`.

`lean-ctrees/docs/machine.md` runs the machine on a small program, one figure per step, and
`lean-ctrees/docs/proof.md` shows each of the facts above on the same run.

## Adding a `Code` or `Handler` constructor

A new `Code` constructor needs an arm in `Code.den` (the tree it denotes), in `St.adm` (the machine
rule), in `adm_sound` (that rule against `St.sem`) and in `acc_code` (that the rule's successor is
accessible); all four are compiler errors. Two more things are not:

* a `@[code_den] theorem den_… := rfl` next to the others, without which `UnitTest/CTreeCode.lean`
  silently stops seeing through the new constructor;
* the choice the new `St.adm` rule has to make between `.inr` and `.inl (.skip _)`, which is the
  invariant of the whole proof — see `Out.skip`.

A new `Handler` constructor needs an arm in `St.adm`, `Handler.sem`, `Handler.sem_ret`,
`Handler.sem_tauG`, `adm_sound` and `visAcc_all` (all six are compiler errors), a `Handler.sem_vis…`
lemma of its own, and, if it does not double τ-nodes, a change to `Rest.extraTaus`, which assumes
that every handler does.
-/

@[expose] public section

namespace CTree
open Lean.Order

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
  /--
  An existing CTree as a leaf, which the machine runs by unfolding one node per step.

  A lifted tree runs at CTree speed, so lift only trees whose size is bounded, such as the tree of
  a single operation.
  -/
  | lift {EIn α : Type u} {E : EIn → Type u} (t : CTree E C α) :
      Code C E α

namespace Code
variable {EIn CIn α β : Type u} {E : EIn → Type u} {C : CIn → Type u}

instance : Monad (Code C E) where
  pure := .ret
  bind := .bind

/-- `CTree.tau1` -/
abbrev tau1 (c : Code C E α) : Code C E α := .tau (.inl .c1) (fun _ => c)

/-- `CTree.trigger` -/
abbrev trigger {SubEIn : Type u} {SubE : SubEIn → Type u} [SubE -< E] (i : SubEIn) :
    Code C E (SubE i) :=
  .vis (Subeffect.mapEff SubE E i) (fun x => .ret (Subeffect.mapCont SubE E i x))

/-- `CTree.mrec` -/
abbrev mrec {E'In : Type u} {E' : E'In → Type u} (h : (i : EIn) → Code C (E ⊕ₑ E') (E i))
    (i : EIn) : Code C E' (E i) :=
  .interp_mrec h (h i)

/-- The CTree a program denotes. -/
def den {CIn : Type u} {C : CIn → Type u} {EIn : Type u} {E : EIn → Type u} {α : Type u}
    (c : Code C E α) : CTree E C α :=
  match c with
  | .ret v => CTree.ret v
  | .tau i k => CTree.tauG i (fun x => (k x).den)
  | .vis i k => CTree.vis i (fun x => (k x).den)
  | .bind c f => CTree.bind c.den (fun x => (f x).den)
  | .iter b i => CTree.iter (fun j => (b j).den) i
  | .interp h c => CTree.interp (fun i => (h i).den) c.den
  | .interp_mrec h c => CTree.interp_mrec (fun i => (h i).den) c.den
  | .lift t => t

/-! The meaning of each construct, all by `rfl`. -/

@[code_den] theorem den_ret (v : α) : (Code.ret v : Code C E α).den = CTree.ret v := rfl
@[code_den] theorem den_pure (v : α) : (pure v : Code C E α).den = pure v := rfl
@[code_den] theorem den_tau (i : C1In ⊕ CIn) (k : (C1 ⊕ₑ C) i → Code C E α) :
    (Code.tau i k).den = CTree.tauG i (fun x => (k x).den) := rfl
@[code_den] theorem den_vis (i : EIn) (k : E i → Code C E α) :
    (Code.vis i k).den = CTree.vis i (fun x => (k x).den) := rfl
@[code_den] theorem den_bind (c : Code C E β) (f : β → Code C E α) :
    (c >>= f).den = CTree.bind c.den (fun x => (f x).den) := rfl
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
@[code_den] theorem den_trigger {SubEIn : Type u} {SubE : SubEIn → Type u} [SubE -< E]
    (i : SubEIn) : (Code.trigger (C := C) (SubE := SubE) i : Code C E _).den = CTree.trigger i := by
  rw [CTree.trigger_def]; rfl
@[code_den] theorem den_ite (p : Prop) [Decidable p] (a b : Code C E α) :
    (if p then a else b).den = if p then a.den else b.den := by
  split <;> rfl
@[code_den] theorem den_dite (p : Prop) [Decidable p] (a : p → Code C E α)
    (b : ¬ p → Code C E α) :
    (if h : p then a h else b h).den = if h : p then (a h).den else (b h).den := by
  split <;> rfl

/-- The continuation of one `iter` round: go round again, or return. -/
def iterK {I : Type u} (b : I → Code C E (I ⊕ α)) : I ⊕ α → Code C E α
  | .inl j => tau1 (.iter b j)
  | .inr r => .ret r

/-- One round of `iter` is its body followed by `iterK`, which is how the machine runs `iter`. -/
theorem den_iter_round {I : Type u} (b : I → Code C E (I ⊕ α)) (i : I) :
    (Code.iter b i).den = CTree.bind (b i).den (fun v => (iterK b v).den) := by
  rw [den_iter, CTree.iter]
  congr 1
  funext v
  cases v <;> rfl

/-- The head node of a CTree, as a program: this is how the machine unfolds a lifted tree. -/
def ofNode {EIn α : Type u} {E : EIn → Type u} :
    CTreeF E C α (CTree E C α) → Code C E α
  | .ret v => .ret v
  | .tau i k => .tau i (fun y => .lift (k y))
  | .vis i k => .vis i (fun y => .lift (k y))

theorem den_ofNode (n : CTreeF E C α (CTree E C α)) : (ofNode n).den = CTree.fold n := by
  cases n <;> rfl

end Code

/--
`code_den` rewrites `Code.den` of a program into the CTree it denotes: it pushes `den` through
every construct with the `code_den` simp set, and splits a `match` that `den` cannot pass. Such a
`match` usually appears on both sides of the goal, with `den` inside its branches on one side and
outside on the other, so it splits both and identifies the two scrutinee equations.

Every alternative below is load-bearing; a comment says what each is for, in the order they are
tried.
-/
macro "code_den" : tactic => `(tactic| (
  repeat (first
    -- The goal already holds by reduction. `den` is structural, so this closes most of them.
    | rfl
    -- Push `den` one construct inwards.
    | simp only [code_den]
    -- The same, also rewriting with hypotheses, which is how the equations a `split` below left
    -- behind get used.
    | simp only [*, code_den]
    -- A `match` that `den` cannot pass, on both sides of the goal: split both, then identify the
    -- two scrutinee equations `ha : x = a`, `hb : x = b` the two splits introduced, and close what
    -- is then the same on both sides. Each `try` keeps the alternative alive for a `match` whose
    -- shape it does not fit, leaving the goal to the alternative below.
    | (split <;> split <;>
        (try (rename_i a ha b hb; cases ha.symm.trans hb)) <;> (try (simp_all; done)))
    -- A `match` on one side only: split it and go round again.
    | split)))

/-! ## The machine

A state (`St`) is a program together with the stack it runs under. The stack comes in two pieces,
because an event has to reach the innermost handler in one step:

* `Seg`, the frames *above* the innermost handler. They apply to the value the program returns, so
  a node of the program passes through them unchanged.
* `Rest`, everything below: a handler (`Handler`) together with the frames it is installed in,
  repeatedly, down to the effects `T` and the result type `t` that the whole run ends with.

`St.adm` takes one step: either an output (`Out`) — a result, a choice, an event, or a τ that the
denotation gained and a runner still has to skip — or the next state.

A rule returns the next state (`.inr st'`) exactly when it leaves the denotation alone:
`st.sem = st'.sem`, on the nose. A step after which the denotation has gained leading τ-nodes
reports `.inl (.skip st')` instead, so that a runner skips them. That is the one rule a new machine
rule has to get right; see `Out.skip`.

`St.step` takes administrative steps until an output. -/

/-- A handler on the stack: it turns an `E` event into a computation with the effects `F`. -/
inductive Handler {CIn : Type u} (C : CIn → Type u) : {EIn : Type u} → (EIn → Type u) →
    {FIn : Type u} → (FIn → Type u) → Type (u + 1) where
  | interp {EIn FIn : Type u} {E : EIn → Type u} {F : FIn → Type u}
      (h : (i : EIn) → Code C F (E i)) : Handler C E F
  | interp_mrec {EIn E'In : Type u} {E : EIn → Type u} {E' : E'In → Type u}
      (h : (i : EIn) → Code C (E ⊕ₑ E') (E i)) : Handler C (E ⊕ₑ E') E'

/--
The frames above the innermost handler, with the effects `E`, taking a value of type `α` to one of
type `β`.

`bind f k` is the continuation of a `bind`. `resume kont s d k` is the rest of a handled event: the
handler's own program is running one level down, and on its answer `o` the machine goes back up to
`kont o`, with the frames `s` reinstalled under the handler `d`.
-/
inductive Seg {CIn : Type u} (C : CIn → Type u) : {EIn : Type u} → (EIn → Type u) →
    Type u → Type u → Type (u + 1) where
  | nil {EIn α : Type u} {E : EIn → Type u} : Seg C E α α
  | bind {EIn α β γ : Type u} {E : EIn → Type u}
      (f : α → Code C E β) (k : Seg C E β γ) : Seg C E α γ
  | resume {EIn FIn α β γ δ : Type u} {E : EIn → Type u} {F : FIn → Type u}
      (kont : δ → Code C E α) (s : Seg C E α β) (d : Handler C E F)
      (k : Seg C F β γ) : Seg C F δ γ

/-- The stack below the innermost handler, ending in effects `T` and result type `t`. -/
inductive Rest {TIn CIn : Type u} (T : TIn → Type u) (C : CIn → Type u) (t : Type u) :
    {EIn : Type u} → (EIn → Type u) → Type u → Type (u + 1) where
  | nil : Rest T C t T t
  | cons {EIn FIn β γ : Type u} {E : EIn → Type u} {F : FIn → Type u}
      (d : Handler C E F) (s : Seg C F β γ)
      (k : Rest T C t F γ) : Rest T C t E β

/-- A machine state that ends with effects `T` and result type `t`. -/
structure St {TIn CIn : Type u} (T : TIn → Type u) (C : CIn → Type u) (t : Type u) where
  {EIn : Type u}
  {E : EIn → Type u}
  {α β : Type u}
  c : Code C E α
  s : Seg C E α β
  r : Rest T C t E β

/-- What one machine step shows: a result, a choice, an event, or a τ the denotation gained. -/
inductive Out {TIn CIn : Type u} (T : TIn → Type u) (C : CIn → Type u) (t : Type u) where
  | ret (v : t)
  | tau (i : C1In ⊕ CIn) (k : (C1 ⊕ₑ C) i → St T C t)
  | vis (i : TIn) (k : T i → St T C t)
  /--
  The step is silent, but the tree the state stands for has gained leading `tau1` nodes:
  `∃ m, st.sem = taus (m + 1) st'.sem` (`Out.Denotes`), which a runner then skips (`run_taus`).

  `.skip st'` and `.inr st'` are the two ways a rule of `St.adm` says "nothing observable
  happened", and which one is right is not a matter of taste: `.inr st'` claims
  `st.sem = st'.sem` exactly, and a rule that gained τ-nodes has to report `.skip st'` instead.
  Choosing wrong fails in `adm_sound`.
  -/
  | skip (st : St T C t)

section machine
variable {TIn CIn t : Type u} {T : TIn → Type u} {C : CIn → Type u}

/-- One transition: an output, or an administrative step to the next state. -/
def St.adm : St T C t → Out T C t ⊕ St T C t
  -- A result, handed to the frames above it.
  | ⟨.ret v, .nil, .nil⟩ => .inl (.ret v)                             -- the whole run is done
  | ⟨.ret v, .bind f s, r⟩ => .inr ⟨f v, s, r⟩                        -- pop a `bind` frame
  | ⟨.ret v, .resume kont s0 d s, r⟩ =>                               -- the handler answered `v`
      .inl (.skip ⟨kont v, s0, .cons d s r⟩)
  | ⟨.ret v, .nil, .cons _ s r⟩ => .inr ⟨.ret v, s, r⟩                -- leave a handler
  -- A node of the program.
  | ⟨.tau i k, s, r⟩ => .inl (.tau i (fun x => ⟨k x, s, r⟩))          -- a τ is reported as is
  | ⟨.vis i k, s, .nil⟩ => .inl (.vis i (fun x => ⟨k x, s, .nil⟩))    -- no handler left: report it
  | ⟨.vis i k, s, .cons (.interp h) s' r⟩ =>                          -- run `h i` one level down
      .inr ⟨h i, .resume k s (.interp h) s', r⟩
  | ⟨.vis i k, s, .cons (.interp_mrec h) s' r⟩ =>
      match i, k with
      | .inl i, k =>                                                  -- `h i` under this handler
          .inl (.skip ⟨h i, .bind k s, .cons (.interp_mrec h) s' r⟩)
      | .inr i, k =>                                                  -- not ours: pass it down
          .inr ⟨.vis i .ret, .resume k s (.interp_mrec h) s', r⟩
  -- A construct: push what it needs onto the stack and go on with its body.
  | ⟨.bind c f, s, r⟩ => .inr ⟨c, .bind f s, r⟩
  | ⟨.iter b i, s, r⟩ => .inr ⟨b i, .bind (Code.iterK b) s, r⟩
  | ⟨.interp h c, s, r⟩ => .inr ⟨c, .nil, .cons (.interp h) s r⟩
  | ⟨.interp_mrec h c, s, r⟩ => .inr ⟨c, .nil, .cons (.interp_mrec h) s r⟩
  | ⟨.lift x, s, r⟩ => .inr ⟨.ofNode x.unfold, s, r⟩                  -- unfold one node

/-! ### What a state means -/

/-- `d.sem x` is the tree `x` with the handler `d` applied to it. -/
def Handler.sem {EIn FIn β : Type u} {E : EIn → Type u} {F : FIn → Type u} :
    Handler C E F → CTree E C β → CTree F C β
  | .interp h, x => CTree.interp (fun i => (h i).den) x
  | .interp_mrec h, x => CTree.interp_mrec (fun i => (h i).den) x

/-- `s.sem x` is the tree `x` followed by the frames of `s`. -/
def Seg.sem {EIn α β : Type u} {E : EIn → Type u} : Seg C E α β → CTree E C α → CTree E C β
  | .nil, x => x
  | .bind f k, x => k.sem (CTree.bind x (fun v => (f v).den))
  | .resume kont s d k, x =>
      k.sem (CTree.bind x (fun o => CTree.tau1 (d.sem (s.sem (kont o).den))))

/-- `r.sem x` is the tree `x` under every handler and frame of `r`. -/
def Rest.sem {EIn β : Type u} {E : EIn → Type u} : Rest T C t E β → CTree E C β → CTree T C t
  | .nil, x => x
  | .cons d s k, x => k.sem (s.sem (d.sem x))

/-- The CTree a machine state stands for. -/
def St.sem (st : St T C t) : CTree T C t := st.r.sem (st.s.sem st.c.den)

/-! ### A handler, applied to one node

These are the equations of `CTree.interp` and `CTree.interp_mrec`, one per shape of node. The
`tau1` on the right of each is why a handler doubles the τ-nodes below it. -/

section handler
variable {EIn FIn β : Type u} {E : EIn → Type u} {F : FIn → Type u}

/-- A handler passes a result through. -/
theorem Handler.sem_ret (d : Handler C E F) (v : β) : d.sem (CTree.ret v) = CTree.ret v := by
  cases d with
  | interp h =>
    rw [Handler.sem, CTree.interp, CTree.iter]
    simp only [CTree.ret_pure, unfold_pure, bind_pure_comp, pure_bind]
  | interp_mrec h =>
    rw [Handler.sem, CTree.interp_mrec, CTree.iter]
    simp only [CTree.ret_pure, unfold_pure, SumE.eq_inl, SumE.eq_inr, pure_bind]

/-- A handler keeps a choice and adds a τ under it. -/
theorem Handler.sem_tauG (d : Handler C E F) i (K : (C1 ⊕ₑ C) i → CTree E C β) :
    d.sem (CTree.tauG i K) = CTree.tauG i (fun x => CTree.tau1 (d.sem (K x))) := by
  cases d with
  | interp h =>
    rw [Handler.sem, CTree.interp, CTree.iter]
    simp only [unfold_tauG, bind_pure_comp, bind_tau, pure_bind]
    rfl
  | interp_mrec h =>
    rw [Handler.sem, CTree.interp_mrec, CTree.iter]
    simp only [unfold_tauG, SumE.eq_inl, SumE.eq_inr, bind_tau, pure_bind]
    rfl

/-- One τ under a handler is two. `Rest.extraTaus` counts on this holding for *every* handler; see
its docstring. -/
theorem Handler.sem_tau1 (d : Handler C E F) (x : CTree E C β) :
    d.sem (CTree.tau1 x) = CTree.tau1 (CTree.tau1 (d.sem x)) := by
  rw [CTree.tau1_def, Handler.sem_tauG]; rfl

/-- `interp` replaces an event by the handler's program, and adds a τ before going back up. -/
theorem Handler.sem_vis (h : (i : EIn) → Code C F (E i)) i (K : E i → CTree E C β) :
    (Handler.interp h).sem (CTree.vis i K) =
      CTree.bind (h i).den (fun o => CTree.tau1 ((Handler.interp h).sem (K o))) := by
  rw [Handler.sem, CTree.interp, CTree.iter]
  simp only [unfold_vis, bind_pure_comp, bind_map_left]
  rfl

/-- `interp_mrec` runs its own event under itself, after a τ. -/
theorem Handler.sem_vis_inl {E'In : Type u} {E' : E'In → Type u}
    (h : (i : EIn) → Code C (E ⊕ₑ E') (E i)) i (K : E i → CTree (E ⊕ₑ E') C β) :
    (Handler.interp_mrec h).sem (CTree.vis (.inl i) K) =
      CTree.tau1 ((Handler.interp_mrec h).sem (CTree.bind (h i).den K)) := by
  rw [Handler.sem, CTree.interp_mrec, CTree.iter]
  simp only [unfold_vis, SumE.eq_inl, SumE.eq_inr, pure_bind]
  rfl

/-- An event `interp_mrec` does not handle escapes one level, with a τ after it. -/
theorem Handler.sem_vis_inr {E'In : Type u} {E' : E'In → Type u}
    (h : (i : EIn) → Code C (E ⊕ₑ E') (E i)) i (K : E' i → CTree (E ⊕ₑ E') C β) :
    (Handler.interp_mrec h).sem (CTree.vis (.inr i) K) =
      CTree.vis i (fun x => CTree.tau1 ((Handler.interp_mrec h).sem (K x))) := by
  rw [Handler.sem, CTree.interp_mrec, CTree.iter]
  simp only [unfold_vis, SumE.eq_inl, SumE.eq_inr, bind_vis, pure_bind]
  rfl

end handler

/-! ### τ-prefixes

A handler turns one τ-node into two, so the tree a machine state stands for and the tree its
successor stands for differ by a number of leading τ-nodes. `taus` counts them; `Rest.extraTaus`
below says how many a whole stack of handlers contributes. -/

section taus
variable {EIn X : Type u} {E : EIn → Type u}

/-- `n` `tau1` nodes in front of `x`. -/
def taus (n : Nat) (x : CTree E C X) : CTree E C X :=
  match n with
  | 0 => x
  | n + 1 => CTree.tau1 (taus n x)

/-- `taus (b + a)`, not `taus (a + b)`: this is the form `Rest.sem_tau1` and `Rest.sem_tauG`
consume. -/
theorem taus_add (a b : Nat) (x : CTree E C X) : taus a (taus b x) = taus (b + a) x := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [taus, ih]; rfl

end taus

/-! ### Frames are transparent, handlers multiply τ-nodes

A `Seg` binds the value the current tree returns, so the head node of that tree — a choice or an
event — passes through unchanged. A `Rest` wraps the current tree in handlers, so its head node
survives but picks up `Rest.extraTaus` τ-nodes behind it. -/

section stack
variable {EIn FIn α β γ : Type u} {E : EIn → Type u} {F : FIn → Type u}

/-- `CTree.bind_assoc`, spelled with `CTree.bind` instead of `>>=`, as `Code.den` produces it. -/
theorem bind_bind {X : Type u} (x : CTree E C X) (f : X → CTree E C α) (g : α → CTree E C β) :
    CTree.bind (CTree.bind x f) g = CTree.bind x (fun v => CTree.bind (f v) g) :=
  CTree.bind_assoc x f g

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

theorem Seg.sem_tau1 (s : Seg C E α β) (x : CTree E C α) :
    s.sem (CTree.tau1 x) = CTree.tau1 (s.sem x) := by
  rw [CTree.tau1_def, Seg.sem_tauG]; rfl

/--
The τ-nodes one τ-node picks up on its way down through the handlers of `r`, each of which doubles
it: `2 ^ (number of handlers) - 1`.

The `2 *` is `Handler.sem_tau1`, which holds for every handler, which is why this does not match on
`d`. A handler that does not double τ-nodes still type-checks here and then fails in the `omega` of
`Rest.sem_tau1` / `Rest.sem_tauG`; the fix would be to match on `d` and ask it for its own factor.
`CTree/Interp.lean` carries a TODO to stop `interp` duplicating τ-nodes, which is exactly that
change: it breaks `Handler.sem_tau1`, this definition, `Rest.sem_tau1`, `Rest.sem_tauG`,
`Out.Denotes` and the `taus` lemmas above.
-/
def Rest.extraTaus {EIn β : Type u} {E : EIn → Type u} : Rest T C t E β → Nat
  | .nil => 0
  | .cons _ _ k => 2 * k.extraTaus + 1

theorem Rest.sem_tau1 (r : Rest T C t E β) (x : CTree E C β) :
    r.sem (CTree.tau1 x) = taus (r.extraTaus + 1) (r.sem x) := by
  induction r with
  | nil => rfl
  | cons d s k ih =>
    simp only [Rest.sem]
    rw [Handler.sem_tau1, Seg.sem_tau1, Seg.sem_tau1, ih, ih, taus_add]
    simp only [Rest.extraTaus]
    congr 1
    omega

theorem Rest.sem_tauG (r : Rest T C t E β) i (K : (C1 ⊕ₑ C) i → CTree E C β) :
    r.sem (CTree.tauG i K) = CTree.tauG i (fun x => taus r.extraTaus (r.sem (K x))) := by
  induction r with
  | nil => rfl
  | cons d s k ih =>
    simp only [Rest.sem, Handler.sem_tauG, Seg.sem_tauG, ih]
    congr 1
    funext x
    rw [Seg.sem_tau1, Rest.sem_tau1, taus_add]
    simp only [Rest.extraTaus]
    congr 1
    omega

end stack

/-! ### Every rule of the machine is sound

`St.sem` is the invariant: an administrative step leaves it unchanged, and an output explains its
head node. -/

/-- What the output of a step says about the tree `x` that the state stands for. -/
def Out.Denotes : Out T C t → CTree T C t → Prop
  | .ret v, x => x = CTree.ret v
  | .tau i k, x => ∃ m, x = CTree.tauG i (fun y => taus m (k y).sem)
  | .vis i k, x => x = CTree.vis i (fun y => (k y).sem)
  | .skip st', x => ∃ m, x = taus (m + 1) st'.sem

theorem adm_sound : (st : St T C t) →
    match st.adm with
    | .inl o => o.Denotes st.sem
    | .inr st' => st.sem = st'.sem
  | ⟨.ret v, .nil, .nil⟩ => rfl
  | ⟨.ret v, .bind f s, r⟩ => by
      show St.sem _ = St.sem _
      simp only [St.sem, Seg.sem, Code.den, CTree.CTree.bind_ret]
  | ⟨.ret v, .resume kont s0 d s, r⟩ => by
      show ∃ m, _ = _
      refine ⟨r.extraTaus, ?_⟩
      simp only [St.sem, Seg.sem, Code.den, CTree.CTree.bind_ret, Rest.sem]
      rw [Seg.sem_tau1, ← Rest.sem_tau1]
  | ⟨.ret v, .nil, .cons d s r⟩ => by
      show St.sem _ = St.sem _
      simp only [St.sem, Seg.sem, Code.den, Rest.sem, Handler.sem_ret]
  | ⟨.tau i k, s, r⟩ => by
      show ∃ m, _ = _
      exact ⟨r.extraTaus, by simp only [St.sem, Code.den, Seg.sem_tauG, Rest.sem_tauG]⟩
  | ⟨.vis i k, s, .nil⟩ => by
      show _ = _
      simp only [St.sem, Code.den, Seg.sem_vis, Rest.sem]
  | ⟨.vis i k, s, .cons (.interp h) s' r⟩ => by
      show St.sem _ = St.sem _
      simp only [St.sem, Code.den, Seg.sem_vis, Rest.sem, Handler.sem_vis, Seg.sem]
  | ⟨.vis i k, s, .cons (.interp_mrec h) s' r⟩ => by
      cases i with
      | inl i =>
        show ∃ m, _ = _
        refine ⟨r.extraTaus, ?_⟩
        simp only [St.sem, Code.den, Rest.sem, Seg.sem, Seg.sem_vis, Handler.sem_vis_inl]
        rw [← Rest.sem_tau1, Seg.sem_bind, Seg.sem_tau1]
        rfl
      | inr i =>
        show St.sem _ = St.sem _
        simp only [St.sem, Code.den, Rest.sem, Seg.sem, Seg.sem_vis, Handler.sem_vis_inr,
          CTree.CTree.bind_vis, CTree.CTree.bind_ret]
  | ⟨.bind c f, s, r⟩ => rfl
  | ⟨.iter b i, s, r⟩ => by
      show St.sem _ = St.sem _
      simp only [St.sem, Seg.sem, Code.den_iter_round]
  | ⟨.interp h c, s, r⟩ => rfl
  | ⟨.interp_mrec h c, s, r⟩ => rfl
  | ⟨.lift x, s, r⟩ => by
      show St.sem _ = St.sem _
      simp only [St.sem, Code.den, Code.den_ofNode, CTree.fold_unfold]

/-! ### The administrative steps terminate

`St.step` runs administrative steps until an output, so it needs that no state starts an infinite
chain of them: `adm_wf`. The program alone is no measure, because `iter` and a handled event
install a program that is no part of the current one. Instead the proof is an induction on the
program (`acc_code`) that assumes two facts about the stack under it (`StackAcc`):

* a result handed to the frames `s` reaches an output, and
* an event raised above the rest of the stack `r` reaches an output.

Both hold for every stack — `acc_ret` by induction on the size of the stack, `visAcc_all` by
induction on the handlers — but their proofs call `acc_code` back on a *smaller* stack, which is
why `acc_code` has to take them as a hypothesis instead of using them. -/

/-- `st'` follows `st` by one administrative step. -/
def Adm (st' st : St T C t) : Prop := st.adm = .inr st'

/-- A state that shows an output has no successor, so it is accessible. -/
theorem acc_of_out {st : St T C t} {o} (h : st.adm = .inl o) : Acc Adm st :=
  Acc.intro _ fun st' (h' : st.adm = .inr st') => by rw [h] at h'; cases h'

/-- A state whose only successor is accessible is accessible. -/
theorem acc_of_adm {st st' : St T C t} (h : st.adm = .inr st') (ha : Acc Adm st') : Acc Adm st :=
  Acc.intro _ fun st'' (h'' : st.adm = .inr st'') => by
    rw [h] at h''
    obtain rfl := Sum.inr.inj h''
    exact ha

/-- Every event raised above `r` reaches an output in finitely many administrative steps. -/
def VisAcc {EIn β : Type u} {E : EIn → Type u} (r : Rest T C t E β) : Prop :=
  ∀ {α : Type u} (s : Seg C E α β) (i : EIn) (k : E i → Code C E α),
    Acc Adm (⟨.vis i k, s, r⟩ : St T C t)

/-- A result handed to `s`, and an event raised above `r`, both reach an output. -/
def StackAcc {EIn α β : Type u} {E : EIn → Type u} (s : Seg C E α β) (r : Rest T C t E β) : Prop :=
  (∀ v : α, Acc Adm (⟨.ret v, s, r⟩ : St T C t)) ∧ VisAcc r

/-- Induction on the program: every state whose stack is `StackAcc` is accessible. -/
theorem acc_code {EIn α : Type u} {E : EIn → Type u} (c : Code C E α) :
    ∀ {β : Type u} (s : Seg C E α β) (r : Rest T C t E β), StackAcc s r →
      Acc Adm (⟨c, s, r⟩ : St T C t) := by
  induction c with
  | ret v => intro β s r hok; exact hok.1 v
  | tau i k _ => intro β s r _; exact acc_of_out rfl
  | vis i k _ => intro β s r hok; exact hok.2 s i k
  | bind c f ihc ihf =>
    intro β s r hok
    exact acc_of_adm rfl (ihc (.bind f s) r ⟨fun v => acc_of_adm rfl (ihf v s r hok), hok.2⟩)
  | iter b i ih =>
    intro β s r hok
    refine acc_of_adm rfl (ih i (.bind (Code.iterK b) s) r ⟨fun v => ?_, hok.2⟩)
    cases v with
    | inl j => exact acc_of_adm rfl (acc_of_out rfl)
    | inr x => exact acc_of_adm rfl (hok.1 x)
  | interp h c ihh ihc =>
    intro β s r hok
    refine acc_of_adm rfl
      (ihc .nil (.cons (.interp h) s r) ⟨fun v => acc_of_adm rfl (hok.1 v), ?_⟩)
    intro α' s0 i k
    exact acc_of_adm rfl (ihh i (.resume k s0 (.interp h) s) r ⟨fun _ => acc_of_out rfl, hok.2⟩)
  | interp_mrec h c _ ihc =>
    intro β s r hok
    refine acc_of_adm rfl
      (ihc .nil (.cons (.interp_mrec h) s r) ⟨fun v => acc_of_adm rfl (hok.1 v), ?_⟩)
    intro α' s0 i k
    cases i with
    | inl i => exact acc_of_out rfl
    | inr i => exact acc_of_adm rfl (hok.2 _ i _)
  | lift x =>
    intro β s r hok
    refine acc_of_adm (st' := ⟨.ofNode x.unfold, s, r⟩) rfl ?_
    cases x.unfold with
    | ret v => exact hok.1 v
    | tau i k => exact acc_of_out rfl
    | vis i k => exact hok.2 _ _ _

/-- Induction on the handlers: an event runs the innermost handler's program, whose own events see
one handler less. -/
theorem visAcc_all {EIn β : Type u} {E : EIn → Type u} : (r : Rest T C t E β) → VisAcc r
  | .nil => fun _ _ _ => acc_of_out rfl
  | .cons (.interp h) _ r' => fun _ i _ =>
      acc_of_adm rfl (acc_code (h i) _ r' ⟨fun _ => acc_of_out rfl, visAcc_all r'⟩)
  | .cons (.interp_mrec _) _ r' => fun _ i _ => by
      cases i with
      | inl i => exact acc_of_out rfl
      | inr i => exact acc_of_adm rfl (visAcc_all r' _ i _)

/-- Induction on the size of the stack: a result pops one frame, and a `resume` frame is reported
right away. -/
theorem acc_ret : {EIn α β : Type u} → {E : EIn → Type u} →
    (s : Seg C E α β) → (r : Rest T C t E β) → (v : α) → Acc Adm (⟨.ret v, s, r⟩ : St T C t)
  | _, _, _, _, .bind f k, r, v =>
    acc_of_adm rfl (acc_code (f v) k r ⟨fun w => acc_ret k r w, visAcc_all r⟩)
  | _, _, _, _, .resume .., _, _ => acc_of_out rfl
  | _, _, _, _, .nil, .nil, _ => acc_of_out rfl
  | _, _, _, _, .nil, .cons _ s' r', v => acc_of_adm rfl (acc_ret s' r' v)
termination_by _ _ _ _ s r => (sizeOf r, sizeOf s)

theorem adm_wf : WellFounded (@Adm TIn CIn t T C) :=
  ⟨fun ⟨c, s, r⟩ => acc_code c s r ⟨acc_ret s r, visAcc_all r⟩⟩

instance : WellFoundedRelation (St T C t) := ⟨Adm, adm_wf⟩

-- `match h : st.adm` binds `h` for `decreasing_by`, which the linter does not count as a use. Keep
-- the name: renaming it to `_h` breaks the termination proof.
set_option linter.unusedVariables false in
/-- One observable step: finitely many administrative steps, then an output. -/
def St.step (st : St T C t) : Out T C t :=
  match h : st.adm with
  | .inl o => o
  | .inr st' => St.step st'
termination_by st
decreasing_by exact h

/-- A state that shows an output steps to it. -/
theorem St.step_out {st : St T C t} {o} (h : st.adm = .inl o) : st.step = o := by
  rw [St.step]; split <;> simp_all
/-- A state that takes an administrative step shows what the next state shows. -/
theorem St.step_adm {st st' : St T C t} (h : st.adm = .inr st') : st.step = st'.step := by
  rw [St.step]; split <;> simp_all

theorem step_sound (st : St T C t) : st.step.Denotes st.sem := by
  induction st using WellFounded.induction adm_wf with
  | h st ih =>
    have hs := adm_sound st
    split at hs
    · next o h => rw [St.step_out h]; exact hs
    · next st' h => rw [St.step_adm h, hs]; exact ih st' h

end machine

/-! ## Running

Both runners are `partial_fixpoint`s into an arbitrary CCPO `γ`; they agree by antisymmetry, each
direction by fixpoint induction. -/

theorem admissible_le {γ : Type v} [CCPO γ] (y : γ) : admissible (fun x : γ => x ⊑ y) := by
  unfold admissible
  exact fun _ hc h => csup_le hc h

section run
variable {TIn CIn t : Type u} {T : TIn → Type u} {C : CIn → Type u}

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

/-- Run a machine state: like `run`, with the steps taken by the machine. -/
def runSt {γ : Type v} [CCPO γ] (fh : (c : CIn) → C c) (onRet : t → γ) (onVis : TIn → γ)
    (st : St T C t) : γ :=
  match st.step with
  | .ret v => onRet v
  | .tau (.inl .c1) k => runSt fh onRet onVis (k PUnit.unit)
  | .tau (.inr c) k => runSt fh onRet onVis (k (fh c))
  | .vis i _ => onVis i
  | .skip st' => runSt fh onRet onVis st'
partial_fixpoint

variable {γ : Type v} [CCPO γ] (fh : (c : CIn) → C c) (onRet : t → γ) (onVis : TIn → γ)

/-- `run` skips the τ-nodes `taus` counts. -/
theorem run_taus (n : Nat) (x : CTree T C t) :
    run fh onRet onVis (taus n x) = run fh onRet onVis x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv => lhs; rw [run]
    simp only [taus, CTree.unfold_tau1, ih]

/--
`m` is the number of leading τ-nodes that `run` still has to skip; each of them costs one
unfolding of the fixpoint, which is why it is a parameter of the induction and not a `taus` on
both sides.
-/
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
        rcases i with ⟨⟨⟩⟩ | c <;> (simp only [CTree.unfold_tauG]; exact ih _ _)
      | vis i k => rw [hs]; simp only [CTree.unfold_vis]; exact PartialOrder.rel_refl
      | skip st' =>
        obtain ⟨m', hm⟩ := hs
        rw [hm]
        simp only [taus, CTree.unfold_tau1]
        exact ih st' m'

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
      rcases i with ⟨⟨⟩⟩ | c <;> (simp only [CTree.unfold_tauG, run_taus]; exact ih _)
    | vis i k => rw [hs, run]; simp only [CTree.unfold_vis]; exact PartialOrder.rel_refl
    | skip st' =>
      obtain ⟨m, hm⟩ := hs
      rw [hm, run_taus]
      exact ih st'

theorem run_sem (st : St T C t) : run fh onRet onVis st.sem = runSt fh onRet onVis st :=
  PartialOrder.rel_antisymm (run_le_runSt fh onRet onVis st 0) (runSt_le_run fh onRet onVis st)

end run

namespace Code
variable {TIn CIn t : Type u} {T : TIn → Type u} {C : CIn → Type u} {γ : Type v} [CCPO γ]

/-- Run a program on the machine, starting with an empty stack. -/
def run (fh : (c : CIn) → C c) (onRet : t → γ) (onVis : TIn → γ) (c : Code C T t) : γ :=
  runSt fh onRet onVis (⟨c, .nil, .nil⟩ : St T C t)

/-- Running a program is running the CTree it denotes. -/
theorem run_den (fh : (c : CIn) → C c) (onRet : t → γ) (onVis : TIn → γ) (c : Code C T t) :
    c.run fh onRet onVis = CTree.run fh onRet onVis c.den :=
  (run_sem fh onRet onVis ⟨c, .nil, .nil⟩).symm

end Code

end CTree
