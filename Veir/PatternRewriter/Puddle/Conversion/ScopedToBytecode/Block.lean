module

import all Veir.PatternRewriter.Puddle.IR.Bytecode.Basic
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Puddle.Execution.Projections
import all Veir.IR.Basic
import all Veir.IR.OpCode

/-! # Register allocation for a matching block

The ordinary interpreter appends a copy of each cached producer to private
captures. A fused block maps its logical slot back to the live register.
Only fresh loads increase the physical register count. The same map rewrites
all entry projections used by later checks and the creation program. -/

namespace Veir.Puddle.Bytecode
open Scoped Execution

private def typeSlot : TypeSource → Nat
  | .result j _ => j
  | .ofValue s => s.slot

private def entrySlot : Entry → Nat
  | .op j | .property _ j => j
  | .value s => s.slot
  | .type t => typeSlot t

private def fits (n : Nat) : Step → Bool
  | .sameType a b => typeSlot a < n && typeSlot b < n
  | .sameValue a b => a.slot < n && b.slot < n
  | .compare a b => entrySlot a < n && entrySlot b < n
  | .typeTest s _ => typeSlot s < n
  | .load (.known j) .. => j < n
  | .load (.follow s) .. | .follow s .. => s.slot < n
  | .load .missing .. | .reject => true

private def source (map : Array Nat) : Source → Source
  | .operand i k => .operand map[i]! k
  | .result i k => .result map[i]! k

private def ty (map : Array Nat) : TypeSource → TypeSource
  | .result i k => .result map[i]! k
  | .ofValue s => .ofValue (source map s)

private def entry (map : Array Nat) : Entry → Entry
  | .op i => .op map[i]!
  | .property c i => .property c map[i]!
  | .value s => .value (source map s)
  | .type t => .type (ty map t)

private def pick (map : Array Nat) : Pick → Pick
  | .known i => .known map[i]!
  | .follow s => .follow (source map s)
  | .missing => .missing

private def renumber (map : Array Nat) : Step → Step
  | .sameType a b => .sameType (ty map a) (ty map b)
  | .sameValue a b => .sameValue (source map a) (source map b)
  | .compare a b => .compare (entry map a) (entry map b)
  | .typeTest s t => .typeTest (ty map s) t
  | .reject => .reject
  | .load s c n m t => .load (pick map s) c n m t
  | .follow s k c n m t => .follow (source map s) k c n m t

private def advance (map : Array Nat) (next : Nat) : Step → Array Nat
  | .load .. | .follow .. => map.push next
  | _ => map

private def lower (map : Array Nat) (next : Nat) : List Cached →
    Option (Array Nat × List Cached)
  | [] => some (map, [])
  | .cached j c t :: ss => do
    let (out, cs) ← lower (map.push j) next ss
    return (out, .cached j c t :: cs)
  | .step s :: ss => do
    guard (fits map.size s)
    let instr := renumber map s
    let (out, cs) ← lower (advance map next s) (s.next next) ss
    return (out, .step instr :: cs)

structure Block where
  checks : Array Cached
  private map : Option (Array Nat)
  private capacity : Nat

def lowerBlock (fused : Bool) (live : Nat) (ss : List Cached) (plan : Execution.Plan) : Block :=
  let plain : Block := ⟨ss.toArray, none, plan.count⟩
  if fused then
    match lower #[0] live ss with
    | none => plain
    | some (map, checks) =>
      if plan.origins.toList.all (fun e => entrySlot e.2 < map.size) then
        ⟨checks.toArray, some map, plan.count⟩
      else plain
  else plain

def Block.project (b : Block) (e : Entry) : Entry :=
  match b.map with
  | some map => entry map e
  | none => e

@[inline] private def fusedRun (ctx : Context) (ops : Matches) : Cached → Option Matches
  | .step s => s.run ctx ops
  | .cached j c t => do
    let v := ops[j]!
    if h : v.2.opType = c then
      guard (t (h ▸ v.2.properties))
      return ops
    else none

def Block.run (b : Block) (ctx : Context) (regs : Matches) : Option Matches :=
  match b.map with
  | some _ => b.checks.foldlM (fusedRun ctx) regs
  | none =>
    let init := (Array.emptyWithCapacity b.capacity).push regs[0]!
    b.checks.foldlM (Cached.run ctx regs) init

private structure Rel (regs ops ys : Matches) (map : Array Nat) (next : Nat) : Prop where
  fresh : next = ys.size
  logical : map.size = ops.size
  prefix_size : regs.size ≤ ys.size
  unchanged : ∀ j, j < regs.size → ys[j]! = regs[j]!
  projected : ∀ i, i < map.size → map[i]! < ys.size ∧ ys[map[i]!]! = ops[i]!

private theorem startRel (regs : Matches) (h : 0 < regs.size) :
    Rel regs #[regs[0]!] regs #[0] regs.size := by
  refine ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, ?_⟩
  intro i hi
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  exact ⟨h, rfl⟩

private theorem getPush (a : Array α) [Inhabited α] (v : α) (i : Nat) (h : i < a.size) :
    (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos a i h, Array.getElem_push_lt h]

private theorem getLast (a : Array α) [Inhabited α] (v : α) :
    (a.push v)[a.size]! = v := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq]

private theorem Rel.cached (h : Rel regs ops ys map next) (j : Nat) (hj : j < regs.size) :
    Rel regs (ops.push regs[j]!) ys (map.push j) next := by
  refine ⟨h.fresh, by simp [h.logical], h.prefix_size, h.unchanged, ?_⟩
  intro i hi
  rw [Array.size_push] at hi
  by_cases he : i = map.size
  · subst i
    rw [getLast]
    have e : (ops.push regs[j]!)[map.size]! = regs[j]! := h.logical ▸ getLast ops _
    exact ⟨Nat.lt_of_lt_of_le hj h.prefix_size, (h.unchanged j hj).trans e.symm⟩
  · have lt : i < map.size := by omega
    rw [getPush _ _ i lt, getPush _ _ i (h.logical ▸ lt)]
    exact h.projected i lt

private theorem Rel.push (h : Rel regs ops ys map next) (v : OperationPtr × Op) :
    Rel regs (ops.push v) (ys.push v) (map.push next) (next + 1) := by
  have nr := h.prefix_size
  refine ⟨by simp [h.fresh], by simp [h.logical], by simp; omega, ?_, ?_⟩
  · intro j hj
    rw [getPush _ _ _ (by omega), h.unchanged j hj]
  · intro i hi
    rw [Array.size_push] at hi
    by_cases he : i = map.size
    · subst i
      rw [getLast, h.fresh, getLast, h.logical, getLast, Array.size_push]
      simp
    · have lt : i < map.size := by omega
      obtain ⟨b, eq⟩ := h.projected i lt
      rw [getPush _ _ i lt, getPush _ _ i (h.logical ▸ lt), getPush _ _ _ b, eq, Array.size_push]
      exact ⟨by omega, rfl⟩

private theorem Rel.src (h : Rel regs ops ys map next)
    (s : Source) (ok : s.slot < map.size) :
    (source map s).read ys = s.read ops := by
  cases s <;> simp [Source.slot] at ok <;>
    simp only [source, Source.read, (h.projected _ ok).2]

private theorem Rel.tp (h : Rel regs ops ys map next)
    (s : TypeSource) (ok : typeSlot s < map.size) :
    (ty map s).read ctx ys = s.read ctx ops := by
  cases s with
  | result j i => simp only [ty, TypeSource.read, (h.projected j ok).2]
  | ofValue s => simp only [ty, TypeSource.read, h.src s ok]

private theorem Rel.project (h : Rel regs ops ys map next)
    (e : Entry) (ok : entrySlot e < map.size) :
    (entry map e).eval ctx ys = e.eval ctx ops := by
  cases e with
  | value s => simp only [entry, Entry.eval, h.src s ok]
  | type t => simp only [entry, Entry.eval, h.tp t ok]
  | op i | property _ i =>
    simp only [entry, Entry.eval, (h.projected i ok).2]

private def Sim (regs : Matches) (map : Array Nat) (next : Nat) (x y : Option Matches) : Prop :=
  match x with
  | none => y = none
  | some ops => ∃ ys, y = some ys ∧ Rel regs ops ys map next

private theorem Rel.capture_eq (h : Rel regs ops ys map next)
    (o : OperationPtr) (c : OpCode) (n m : Nat) (t : PropertyMatcher c) :
    Sim regs (map.push next) (next + 1) (capture ctx ops o c n m t) (capture ctx ys o c n m t) := by
  simp only [capture]
  split
  · split
    · exact ⟨_, rfl, h.push _⟩
    · rfl
  · rfl

private theorem Rel.step (h : Rel regs ops ys map next) (s : Step) (ok : fits map.size s = true) :
    Sim regs (advance map next s) (s.next next) (s.run ctx ops) ((renumber map s).run ctx ys) := by
  cases s with
  | sameType a b =>
    simp [fits] at ok
    simp only [renumber, Step.run, advance, Step.next, h.tp a ok.1, h.tp b ok.2]
    split
    · exact ⟨_, rfl, h⟩
    · rfl
  | sameValue a b =>
    simp [fits] at ok
    simp only [renumber, Step.run, advance, Step.next, h.src a ok.1, h.src b ok.2]
    split
    · exact ⟨_, rfl, h⟩
    · rfl
  | compare a b =>
    simp [fits] at ok
    simp only [renumber, Step.run, advance, Step.next, h.project a ok.1, h.project b ok.2]
    split
    · exact ⟨_, rfl, h⟩
    · rfl
  | typeTest s t =>
    simp [fits] at ok
    simp only [renumber, Step.run, advance, Step.next, h.tp s ok]
    split
    · exact ⟨_, rfl, h⟩
    · rfl
  | reject => rfl
  | load p c n m t =>
    have eq : (pick map p).read ys = p.read ops := by
      cases p with
      | known i => simp [fits] at ok; simp only [pick, Pick.read, (h.projected _ ok).2]
      | follow s => simp [fits] at ok; simp only [pick, Pick.read, h.src s ok]
      | missing => rfl
    simp only [Step.run, renumber, eq, advance, Step.next]
    cases p.read ops with
    | none => rfl
    | some o => exact h.capture_eq o c n m t
  | follow s k c n m t =>
    simp [fits] at ok
    simp only [Step.run, renumber, advance, Step.next, h.src s ok]
    cases s.read ops with
    | opResult r =>
      by_cases e : r.index = k
      · simp [e, guard]; exact h.capture_eq _ _ _ _ _
      · simp [e, guard, failure, Sim]
    | _ => rfl

private theorem Rel.cacheStep (h : Rel regs ops ys map next) (j : Nat)
    (c : OpCode) (t : PropertyMatcher c) (hj : j < regs.size) :
    Sim regs (map.push j) next (Cached.run ctx regs ops (.cached j c t))
      (fusedRun ctx ys (.cached j c t)) := by
  simp only [Cached.run, fusedRun, guard]
  rw [h.unchanged j hj]
  split
  · split
    · exact ⟨_, rfl, h.cached j hj⟩
    · rfl
  · rfl

private theorem Sim.bind (h : Sim regs mp n u v)
    (f g : Matches → Option Matches)
    (step : ∀ ops ys, Rel regs ops ys mp n → Sim regs mp' n' (f ops) (g ys)) :
    Sim regs mp' n' (u.bind f) (v.bind g) := by
  cases u with
  | none => change v = none at h; subst v; rfl
  | some x => obtain ⟨y,rfl,r⟩ := h; exact step x y r

private def endSlot (next : Nat) : List Cached → Nat
  | [] => next
  | .cached .. :: ss => endSlot next ss
  | .step s :: ss => endSlot (s.next next) ss

private theorem lower_eq (ctx : Context) (regs : Matches) (ss : List Cached)
    (slots : ∀ j c t, Cached.cached j c t ∈ ss → j < regs.size)
    (ok : lower map next ss = some (out, cs)) (h : Rel regs ops ys map next) :
    Sim regs out (endSlot next ss)
      (ss.foldlM (Cached.run ctx regs) ops)
      (cs.foldlM (fusedRun ctx) ys) := by
  induction ss generalizing cs ops ys map next with
  | nil =>
    simp only [lower, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨_, rfl, h⟩
  | cons s ss ih =>
    have slots' := fun j c t hj => slots j c t (List.mem_cons_of_mem s hj)
    cases s with
    | cached j c t =>
      cases e : lower (map.push j) next ss with
      | none => simp [lower, e] at ok
      | some u =>
        obtain ⟨out', cs'⟩ := u
        simp [lower, e] at ok
        obtain ⟨rfl, rfl⟩ := ok
        rw [List.foldlM_cons, List.foldlM_cons, endSlot]
        apply Sim.bind (h.cacheStep j c t (slots j c t (by simp)))
        intro ops ys rel
        exact ih slots' e rel
    | step s =>
      by_cases fit : fits map.size s = true
      · cases e : lower (advance map next s) (s.next next) ss with
        | none => simp [lower, e, fit, guard] at ok
        | some u =>
          obtain ⟨out', cs'⟩ := u
          simp [lower, e, fit, guard] at ok
          obtain ⟨rfl, rfl⟩ := ok
          rw [List.foldlM_cons, List.foldlM_cons, endSlot]
          apply Sim.bind (h.step s fit)
          intro ops ys rel
          exact ih slots' e rel
      · simp [lower, fit, guard, failure] at ok

/-- The fused and private evaluators reject the same blocks. On success their
capture files agree on every entry the residual program can observe. -/
theorem lowerBlock_eq (fused : Bool) (live : Nat) (ss : List Cached) (plan : Execution.Plan)
    (ctx : Context) (regs : Matches) (h : regs.size = live) (pos : 0 < live)
    (slots : ∀ j c t, Cached.cached j c t ∈ ss → j < live) :
    let b := lowerBlock fused live ss plan
    match ss.foldlM (Cached.run ctx regs) #[regs[0]!] with
    | none => b.run ctx regs = none
    | some ops => ∃ ys, b.run ctx regs = some ys ∧
        ∀ (i : Nat) e, plan.origins[i]? = some e → (b.project e).eval ctx ys = e.eval ctx ops := by
  subst live
  have plain :
      let b : Block := ⟨ss.toArray, none, plan.count⟩
      match ss.foldlM (Cached.run ctx regs) #[regs[0]!] with
      | none => b.run ctx regs = none
      | some ops => ∃ ys, b.run ctx regs = some ys ∧
          ∀ (i : Nat) e, plan.origins[i]? = some e → (b.project e).eval ctx ys = e.eval ctx ops := by
    simp only [Block.run, Block.project, List.foldlM_toArray]
    have hinit : (Array.emptyWithCapacity plan.count).push regs[0]! = #[regs[0]!] := by simp
    rw [hinit]
    cases ss.foldlM (Cached.run ctx regs) #[regs[0]!]
    · rfl
    · exact ⟨_, rfl, fun _ _ _ => rfl⟩
  simp only [lowerBlock]
  by_cases f : fused = true
  · rw [ite_eq_left f]
    cases e : lower #[0] regs.size ss with
    | none => exact plain
    | some u =>
      obtain ⟨map, checks⟩ := u
      simp only
      by_cases ok : plan.origins.toList.all (fun p => entrySlot p.2 < map.size) = true
      · rw [ite_eq_left ok]
        have sim := lower_eq ctx regs ss slots e (startRel regs pos)
        simp only [Block.run, Block.project, List.foldlM_toArray]
        cases hf : ss.foldlM (Cached.run ctx regs) #[regs[0]!] with
        | none => rw [hf] at sim; exact sim
        | some ops =>
          rw [hf] at sim
          obtain ⟨ys, heq, hrel⟩ := sim
          refine ⟨ys, heq, ?_⟩
          intro i e hget
          apply hrel.project
          simp only [List.all_eq_true, decide_eq_true_eq] at ok
          exact ok (i, e) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget)
      · rw [ite_eq_right ok]; exact plain
  · rw [ite_eq_right f]; exact plain

end Veir.Puddle.Bytecode
