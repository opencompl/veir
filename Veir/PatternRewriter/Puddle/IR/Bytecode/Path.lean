module

import all Veir.PatternRewriter.Puddle.IR.Bytecode.Basic
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.IR.Basic
import all Veir.IR.OpCode

namespace Veir.Puddle.Bytecode
open Scoped Many Execution

/-! A register caches the pointer as well as the immutable producer record.
Matching only records would lose the identity of otherwise identical SSA
producers when a rule uses a captured result in its replacement. -/

private def occurrence (layout : Layout) (p : Path) : Option Nat :=
  layout.findIdx? fun
    | some (q, _) => q == p
    | none => false

/-- Start at the closest recorded ancestor. Paths are stored in reverse. -/
private def ancestor (layout : Layout) : Path → Address
  | [] => ⟨0, []⟩
  | edge :: tail =>
    match occurrence layout (edge :: tail) with
    | some j => ⟨j, []⟩
    | none =>
      let a := ancestor layout tail
      ⟨a.base, edge :: a.path⟩

def address (layout : Layout) : Path → Address
  | [] => ⟨0, []⟩
  | edge :: tail =>
    let a := ancestor layout tail
    ⟨a.base, edge :: a.path⟩

@[inline] private def parent (ctx : Context) (base : Op) (p : Path) : Option Op :=
  if p.isEmpty then some base else Many.read ctx base p

@[inline] private def resolve (ctx : Context) (base : Op) (p : Path) :
    Option (OperationPtr × Op) := do
  let (i, k) :: tail := p | none
  let op ← parent ctx base tail
  let arg ← op.operands[i]?
  let .opResult r := arg.value | none
  guard (r.index == k)
  return (r.op, r.op.get! ctx)

@[inline] def fetch (ctx : Context) (regs : Matches) (a : Address) :
    Option (OperationPtr × Op) :=
  resolve ctx regs[a.base]!.2 a.path

private theorem parent_eq (ctx : Context) (base : Op) (p : Path) :
    parent ctx base p = Many.read ctx base p := by
  cases p <;> rfl

private theorem resolve_eq (ctx : Context) (base : Op) (p : Path) (hp : p ≠ []) :
    (resolve ctx base p).map Prod.snd = Many.read ctx base p := by
  match p with
  | [] => contradiction
  | (i, k) :: tail =>
    simp only [resolve, parent_eq, Many.read, followEdge]
    cases Many.read ctx base tail with
    | none => rfl
    | some op =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases op.operands[i]? with
      | none => rfl
      | some arg =>
        simp only [Option.bind_some]
        cases arg.value with
        | blockArgument => rfl
        | opResult r => by_cases h : r.index = k <;> simp [guard, h, failure]

structure Valid (ctx : Context) (o : OperationPtr) (layout : Layout) (regs : Matches) : Prop where
  size : regs.size = layout.size
  pos : 0 < layout.size
  root : regs[0]! = (o, o.get! ctx)
  stored : ∀ (j : Nat) p s, layout[j]? = some (some (p, s)) →
    ∃ v, regs[j]? = some v ∧ resolve ctx (o.get! ctx) p = some v ∧ shape v.2 = s

theorem valid_start (ctx : Context) (o : OperationPtr) :
    Valid ctx o #[none] #[(o, o.get! ctx)] := by
  refine ⟨rfl, by decide, by simp, ?_⟩
  intro j p s h
  cases j <;> simp at h

variable {ctx : Context} {o : OperationPtr} {layout : Layout} {regs : Matches}

private theorem Valid.ancestor_eq (h : Valid ctx o layout regs) (p : Path) :
    Many.read ctx regs[(ancestor layout p).base]!.2 (ancestor layout p).path =
      Many.read ctx (o.get! ctx) p := by
  induction p with
  | nil => simp [ancestor, h.root]
  | cons edge tail ih =>
    rw [ancestor]
    split
    next j found =>
      obtain ⟨hj, test, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
      have mem : ∃ s, layout[j]? = some (some (edge :: tail, s)) := by
        rw [Array.getElem?_eq_getElem hj]
        cases e : layout[j] with
        | none => simp [e] at test
        | some pair =>
          obtain ⟨q, s⟩ := pair
          simp [e] at test
          exact ⟨s, by simp [test]⟩
      obtain ⟨s, mem⟩ := mem
      obtain ⟨v, hv, resolved, _⟩ := h.stored _ _ _ mem
      obtain ⟨lt, rfl⟩ := Array.getElem?_eq_some_iff.mp hv
      rw [← resolve_eq ctx (o.get! ctx) (edge :: tail) (by simp), resolved]
      simp [Many.read, getElem!_pos regs j lt]
    next =>
      cases edge
      simp only [Many.read, ih]

private theorem Valid.fetch_resolve (h : Valid ctx o layout regs) (p : Path) :
    fetch ctx regs (address layout p) = resolve ctx (o.get! ctx) p := by
  match p with
  | [] => rfl
  | (i, k) :: tail =>
    simp only [fetch, address, resolve, parent_eq, h.ancestor_eq]

theorem Valid.fetch_eq (h : Valid ctx o layout regs) (p : Path) (hp : p ≠ []) :
    (fetch ctx regs (address layout p)).map Prod.snd = Many.read ctx (o.get! ctx) p := by
  rw [h.fetch_resolve, resolve_eq _ _ _ hp]

theorem Valid.push (h : Valid ctx o layout regs) (p : Path) (v : OperationPtr × Op)
    (hv : fetch ctx regs (address layout p) = some v) :
    Valid ctx o (layout.push (some (p, shape v.2))) (regs.push v) := by
  rw [h.fetch_resolve] at hv
  refine ⟨by simp [h.size], by simp, ?_, ?_⟩
  · have lt : 0 < regs.size := h.size.symm ▸ h.pos
    rw [getElem!_pos _ _ (by simp), Array.getElem_push_lt lt, ← getElem!_pos regs 0 lt, h.root]
  intro j q s hj
  by_cases eq : j = layout.size
  · subst j
    simp at hj
    obtain ⟨rfl, rfl⟩ := hj
    exact ⟨v, by simp [← h.size], hv, rfl⟩
  · simp only [Array.getElem?_push, h.size, eq, ↓reduceIte] at hj ⊢
    exact h.stored j q s hj

/-! Thread the same slot information as the discriminator through the
residual matcher. Substitute a register only when path and shape agree.
The operation's property test still has to run on every candidate. -/

private def advance (slots : Slots) : Step → Slots
  | .follow src k _ _ m _ => slots.push ((extend slots src k).map (·, m))
  | .load .. => slots.push none
  | _ => slots

private def annotate (layout : Layout) (slots : Slots) : Step → Cached
  | .follow src k c n m test =>
    match (extend slots src k).bind (fun p => layout.findIdx? (· == some (p, ⟨c,n,m⟩))) with
    | some j => .cached j c test
    | none => .step (.follow src k c n m test)
  | s => .step s

private def cacheFrom (layout : Layout) : Slots → List Step → List Cached
  | _, [] => []
  | slots, s :: ss => annotate layout slots s :: cacheFrom layout (advance slots s) ss

def cache (layout : Layout) (m : Nat) (ss : List Step) : List Cached :=
  cacheFrom layout #[some ([], m)] ss

private theorem annotate_bound {slots s j c t}
    (e : annotate layout slots s = .cached j c t) : j < layout.size := by
  cases s <;> simp only [annotate] at e <;> try contradiction
  split at e
  next i found =>
    cases e
    obtain ⟨p, _, idx⟩ := Option.bind_eq_some_iff.mp found
    exact (Array.findIdx?_eq_some_iff_getElem.mp idx).choose
  next => contradiction

theorem cache_bound (layout : Layout) (m : Nat) (ss : List Step) :
    ∀ j c t, Cached.cached j c t ∈ cache layout m ss → j < layout.size := by
  unfold cache
  generalize #[some ([], m)] = slots
  induction ss generalizing slots with
  | nil => simp [cacheFrom]
  | cons s ss ih =>
    intro j c t mem
    rw [cacheFrom] at mem
    rcases List.mem_cons.mp mem with e | mem
    · exact annotate_bound e.symm
    · exact ih _ j c t mem

private theorem advance_tracks {slots ops ys root}
    (h : Tracks ctx root slots ops) (s : Step) (ok : s.run ctx ops = some ys) :
    Tracks ctx root (advance slots s) ys := by
  cases s with
  | load src c n m test =>
    simp only [Step.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨o, _, ho⟩ := ok
    rw [(capture_ok ho).1]
    exact h.push _ none (by simp)
  | follow src k c n m test =>
    simp only [Step.run] at ok
    cases e : src.read ops with
    | blockArgument => simp [e] at ok
    | opResult r =>
      have hidx : r.index = k := by
        by_cases eq : r.index = k
        · exact eq
        · simp [e, guard, eq, failure] at ok
      subst k
      simp [e, guard] at ok
      obtain ⟨rfl, he⟩ := capture_ok ok
      rw [advance]
      refine h.push _ _ ?_
      intro p n hp
      cases eq : extend slots src r.index with
      | none => simp [eq] at hp
      | some q =>
        simp [eq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨h.follow src r e q eq, congrArg Many.Shape.inputs he⟩
  | reject => simp [Step.run] at ok
  | _ =>
    simp only [Step.run] at ok
    split at ok
    · cases ok
      exact h
    · contradiction

private theorem found_source {slots ops src k p v}
    (ht : Tracks ctx (o.get! ctx) slots ops) (hp : extend slots src k = some p)
    (hf : resolve ctx (o.get! ctx) p = some v) :
    ∃ r, src.read ops = .opResult r ∧ r.index = k ∧ v = (r.op, r.op.get! ctx) := by
  cases src with
  | result => simp [extend] at hp
  | operand j i =>
    simp only [extend, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨_ | ⟨q,m⟩, hj, hp⟩ := hp
    · contradiction
    have him : i < m := by
      by_cases lt : i < m
      · exact lt
      · simp [guard, lt, failure] at hp
    simp [guard, him] at hp
    subst p
    obtain ⟨_, hv, he, hm⟩ := ht.2 j q m hj
    obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp hv
    have hi : i < ops[j].2.operands.size := by simpa only [hm] using him
    simp only [Source.read, getElem!_pos ops j hj, getElem!_pos ops[j].2.operands i hi]
    simp only [resolve, parent_eq, he, Array.getElem?_eq_getElem hi,
      Option.bind_eq_bind, Option.bind_some] at hf
    cases tag : ops[j].2.operands[i].value with
    | blockArgument => simp [tag] at hf
    | opResult r =>
      by_cases hr : r.index = k
      · simp [tag, guard, hr] at hf
        exact ⟨r, rfl, hr, hf.symm⟩
      · simp [tag, guard, hr, failure] at hf

private theorem Valid.annotate_eq {slots ops} (h : Valid ctx o layout regs)
    (ht : Tracks ctx (o.get! ctx) slots ops) (s : Step) :
    (annotate layout slots s).run ctx regs ops = s.run ctx ops := by
  cases s <;> try rfl
  case follow src k c n m t =>
    rw [annotate]
    split
    next j found =>
      obtain ⟨p, hp, idx⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨hj, test, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp idx
      have hl : layout[j]? = some (some (p, ⟨c,n,m⟩)) := by
        rw [Array.getElem?_eq_getElem hj, beq_iff_eq.mp test]
      obtain ⟨v, hv, hf, hs⟩ := h.stored _ _ _ hl
      obtain ⟨r, er, hi, rfl⟩ := found_source ht hp hf
      have reg : regs[j]! = (r.op, r.op.get! ctx) := by
        obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp hv
        rw [getElem!_pos regs j lt, eq]
      simp only [shape, Many.Shape.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      rw [Cached.run]
      dsimp only
      rw [reg]
      simp [Step.run, er, hi, guard, capture, failure]
      split <;> rfl
    next => rfl

private theorem Valid.cacheFrom_eq {slots ops} (h : Valid ctx o layout regs)
    (ht : Tracks ctx (o.get! ctx) slots ops) (ss : List Step) :
    (cacheFrom layout slots ss).foldlM (Cached.run ctx regs) ops =
      ss.foldlM (Step.run ctx) ops := by
  induction ss generalizing ops slots with
  | nil => rfl
  | cons s ss ih =>
    simp only [cacheFrom, List.foldlM_cons, h.annotate_eq ht]
    cases ok : s.run ctx ops with
    | none => rfl
    | some ys => exact ih (advance_tracks ht s ok)

theorem Valid.cache_eq (h : Valid ctx o layout regs) (m : Nat)
    (hm : (o.get! ctx).operands.size = m) (ss : List Step) :
    (cache layout m ss).foldlM (Cached.run ctx regs) #[regs[0]!] =
      ss.foldlM (Step.run ctx) #[(o, o.get! ctx)] := by
  unfold cache
  rw [h.root]
  apply h.cacheFrom_eq
  refine ⟨rfl, ?_⟩
  intro j p n hj
  cases j <;> simp at hj
  obtain ⟨rfl, rfl⟩ := hj
  exact ⟨(o, o.get! ctx), by simp, rfl, hm⟩

end Veir.Puddle.Bytecode
