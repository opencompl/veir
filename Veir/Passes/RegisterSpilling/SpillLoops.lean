module

import Std.Tactic.Do
import all Veir.Passes.RegisterSpilling.SpillShape

/-!
# Register spilling: the pass produces the right shape, proved with loop invariants

`SpillShape.lean` proves that `RegisterSpilling.spillBlock` produces a block of the shape `Spilled`
by unfolding every loop of the pass by hand. This file proves the same with `vcgen`, Lean's
verification condition generator. Every function of the pass gets a Hoare triple `⦃ P ⦄ f ⦃ Q ⦄`,
and every `for` loop an invariant. `vcgen` turns a triple into verification conditions, and `grind`
proves them from one lemma per action of the pass.

The invariant is `Inv'` from `SpillShape.lean`. `Inv' ctx₀ block done rest A ctx st` says that the
pass has walked the operations `done` of the original block and still has `rest` to do, that the
block in `ctx` has the shape `Spilled` so far, and that the bookkeeping `st` of the pass is true.
-/

open Std.WP

set_option experimental.vcgen true

/-! ## Hoare triples about programs that can fail -/

namespace Std.WP.Triple

/-- A triple says what a successful run returns. -/
theorem ok {ε α : Type} {prog : Except ε α} {P : Prop} {Q : α → Prop} {a : α}
    (h : ⦃ P ⦄ prog ⦃ Q; fun _ => True ⦄) (hP : P) (hRun : prog = .ok a) : Q a := by
  subst hRun
  exact h.le_wp hP

/-- To prove a triple, it is enough to look at the successful runs. -/
theorem of_ok {ε α : Type} {prog : Except ε α} {P : Prop} {Q : α → Prop}
    (h : P → ∀ a, prog = .ok a → Q a) : ⦃ P ⦄ prog ⦃ Q; fun _ => True ⦄ :=
  ⟨fun hP => match prog, h with
    | .ok a, h => h hP a rfl
    | .error _, _ => trivial⟩

end Std.WP.Triple

namespace Veir.RegisterSpilling

variable {ctx₀ ctx ctx' : WfIRContext OpCode} {block : BlockPtr} {op newOp : OperationPtr}
  {done rest : List OperationPtr} {A : ValuePtr → Prop} {st : SpillState} {v slot r : ValuePtr}

/-! ## What each action of the pass does to the invariant -/

/-- Forgetting that a value is in a register keeps the invariant. -/
theorem Inv'.forget (h : Inv' ctx₀ block done rest A ctx st) :
    Inv' ctx₀ block done rest A ctx { st with loadedValues := st.loadedValues.erase v } :=
  let ⟨_, _, hI, hB⟩ := h
  ⟨_, _, hI, fun w hw => hB.loaded w (Array.mem_of_mem_erase hw), hB.slots, hB.current⟩

/-- Putting an available value in a register keeps the invariant. -/
theorem Inv'.load (h : Inv' ctx₀ block done rest A ctx st) (hAv : A v) :
    Inv' ctx₀ block done rest A ctx { st with loadedValues := st.loadedValues.push v } :=
  let ⟨_, _, hI, hB⟩ := h
  ⟨_, _, hI, fun w hw => (Array.mem_push.mp hw).elim (hB.loaded w) (· ▸ hAv), hB.slots,
    hB.current⟩

/-- Spilling an available value before `op` keeps the invariant. -/
theorem Inv'.spill (h : Inv' ctx₀ block done (op :: rest) A ctx st) (hAv : A v)
    (hCreate : WfRewriter.createOp! ctx Riscv_RegAlloc.spill
      #[(RegisterType.mk .stack none : TypeAttr)] #[v] #[] #[] () (some (.before op)) =
        some (ctx', newOp)) :
    Inv' ctx₀ block done (op :: rest) A ctx'
      { st with loadedValues := st.loadedValues.erase v,
                slots := st.slots.insert v (newOp.getResult 0) } :=
  let ⟨_, _, hI, hB⟩ := h
  ⟨_, _, hI.insertCopy (by simp) hCreate hAv (.inl rfl),
    fun w hw => hB.loaded w (Array.mem_of_mem_erase hw),
    fun w s h => (getElem?_insert_cases h).imp_left (hB.slots w s),
    fun w r h => .inl (hB.current w r h)⟩

/-- Reloading a spilled value before `op` keeps the invariant. -/
theorem Inv'.reload (h : Inv' ctx₀ block done (op :: rest) A ctx st)
    (hSlot : st.slots[v]? = some slot)
    (hCreate : WfRewriter.createOp! ctx Riscv_RegAlloc.reload
      #[(RegisterType.mk : TypeAttr)] #[slot] #[] #[] () (some (.before op)) = some (ctx', newOp)) :
    Inv' ctx₀ block done (op :: rest) A ctx'
      { st with loadedValues := st.loadedValues.push v,
                current := st.current.insert v (newOp.getResult 0) } :=
  let ⟨_, _, hI, hB⟩ := h
  have hC := hB.slots v slot hSlot
  have hAv := (hI.copy _ _ hC).2.2
  ⟨_, _, hI.insertCopy (by simp) hCreate hAv (.inr hC),
    fun w hw => (Array.mem_push.mp hw).elim (hB.loaded w) (· ▸ hAv),
    fun w s h => .inl (hB.slots w s h),
    fun w r h => (getElem?_insert_cases h).imp_left (hB.current w r)⟩

/-- Pointing an operand of `op` at its reloaded copy keeps the invariant. -/
theorem Inv'.redirect (h : Inv' ctx₀ block done (op :: rest) A ctx st)
    (hi : i < op.getNumOperands! ctx.raw) (hr : st.current[op.getOperand! ctx.raw i]? = some r) :
    Inv' ctx₀ block done (op :: rest) A (WfRewriter.replaceOperand! ctx (op.getOpOperand i) r)
      st :=
  let ⟨_, _, hI, hB⟩ := h
  ⟨_, _, hI.replaceOperand hi (hB.current _ _ hr), hB⟩

/-- Once the pass is done with `op`, the results of `op` are available. -/
theorem Inv'.advance (h : Inv' ctx₀ block done (op :: rest) A ctx st) :
    Inv' ctx₀ block (done ++ [op]) rest (fun w => A w ∨ w ∈ op.getResults! ctx₀.raw) ctx st :=
  let ⟨_, _, hI, hB⟩ := h
  ⟨_, _, hI.advance, fun w hw => .inl (hB.loaded w hw), hB.slots, hB.current⟩

/-! ## What the invariant knows -/

/-- A value in a register is available. -/
@[grind →] theorem Inv'.loaded (h : Inv' ctx₀ block done rest A ctx st)
    (hv : v ∈ st.loadedValues) : A v :=
  let ⟨_, _, _, hB⟩ := h
  hB.loaded v hv

/-- The pass does not change the number of operands of `op`. -/
@[grind →] theorem Inv'.numOperands (h : Inv' ctx₀ block done (op :: rest) A ctx st) :
    op.getNumOperands! ctx.raw = op.getNumOperands! ctx₀.raw :=
  let ⟨_, _, hI, _⟩ := h
  (hI.kept op (by simp)).numOperands

/-- The pass does not change the results of `op`. -/
@[grind →] theorem Inv'.results (h : Inv' ctx₀ block done (op :: rest) A ctx st) :
    op.getResults! ctx.raw = op.getResults! ctx₀.raw :=
  let ⟨_, _, hI, _⟩ := h
  (hI.kept op (by simp)).getResults!_eq

/-- The operation after `op` is the next one to do. -/
@[grind →] theorem Inv'.nextOp (h : Inv' ctx₀ block done (op :: rest) A ctx st) :
    op.getNextOp! ctx.raw = rest.head? :=
  let ⟨_, _, hI, _⟩ := h
  getNextOp!_of_operationList hI.blockIn hI.ops

/-- At the start, the pass has done nothing, and the arguments of the block are available. -/
theorem Inv'.start (blockIn : block.InBounds ctx.raw)
    (hLoaded : ∀ w ∈ loadedValues, w ∈ block.getArguments! ctx.raw) :
    Inv' ctx block [] (block.operationList ctx.raw).toList (· ∈ block.getArguments! ctx.raw) ctx
      { loadedValues } :=
  ⟨[], fun _ _ => False,
    { blockIn₀ := blockIn
      blockIn := blockIn
      ops₀ := by simp
      ops := by simp
      spilled := .nil
      mono := fun _ h => h
      kept := fun o ho => .refl (inBounds_of_mem_operationList blockIn ho)
      copy := fun _ _ h => h.elim
      availIn := fun _ => inBounds_of_mem_getArguments!
      restNew := by
        rintro o _ r hr hArg
        obtain ⟨i, _, rfl⟩ := OperationPtr.getResults!.mem_iff_exists_index.mp hr
        obtain ⟨j, _, hEq⟩ := BlockPtr.getArguments!.mem_iff_exists_index.mp hArg
        cases hEq },
    hLoaded, by simp, by simp⟩

theorem mem_getArguments! {i : Nat} (h : i < block.getNumArguments! ctx.raw) :
    ValuePtr.blockArgument { block, index := i } ∈ block.getArguments! ctx.raw :=
  BlockPtr.getArguments!.mem_iff_exists_index.mpr ⟨i, h, rfl⟩

/-! ## What a loop body knows -/

/-- A `for` loop over `xs` only visits elements of `xs`. -/
theorem mem_of_visit {ρ α : Type} [Membership α ρ] [ForIn Id ρ α]
    [Std.Internal.LawfulMemForInId ρ α] {xs : ρ} {pref suff : List α} {cur : α}
    (h : ForIn.toList xs = pref ++ cur :: suff) : cur ∈ xs :=
  Std.Internal.LawfulMemForInId.mem_toList_iff.mp (by simp [h])

-- `vcgen` tells a loop body where it is with `ForIn.toList xs = pref ++ cur :: suff`.
grind_pattern mem_of_visit => ForIn.toList xs, pref ++ cur :: suff

@[grind →] theorem mem_of_mem_extract {α : Type} {xs : Array α} {n : Nat} {a : α}
    (h : a ∈ xs.extract 0 n) : a ∈ xs :=
  mem_of_mem_take h

@[grind →] theorem lt_of_mem_range {i n : Nat} (h : i ∈ [:n]) : i < n := h.2.1

/-! ## The functions of the pass -/

/-- Evicting keeps the invariant: it spills only values that are in a register. -/
theorem evict_spec (ctx₀ : WfIRContext OpCode) (block : BlockPtr) (op : OperationPtr)
    (done rest : List OperationPtr) (A : ValuePtr → Prop) :
    ⦃ Inv' ctx₀ block done (op :: rest) A ctx st ⦄
    evict ctx st op needed numRegisters
    ⦃ fun r => Inv' ctx₀ block done (op :: rest) A r.1 r.2; fun _ => True ⦄ := by
  vcgen [evict, evictValue, insertSpill] invariants
  · fun _ _ s => Inv' ctx₀ block done (op :: rest) A s.1 s.2
  all_goals grind [Inv'.forget, Inv'.spill]

/-- `spillOp` moves the walk past `op`: its results become available, and the next operation is
the first one of `rest`. -/
theorem spillOp_spec (ctx₀ : WfIRContext OpCode) (block : BlockPtr)
    (done rest : List OperationPtr) (A : ValuePtr → Prop) :
    ⦃ Inv' ctx₀ block done (op :: rest) A ctx st ⦄
    spillOp ctx st lastUses numRegisters op
    ⦃ fun r => Inv' ctx₀ block (done ++ [op]) rest (fun w => A w ∨ w ∈ op.getResults! ctx₀.raw)
        r.1 r.2 ∧ op.getNextOp! r.1.raw = rest.head?; fun _ => True ⦄ := by
  vcgen [spillOp, insertReload, evict_spec ctx₀ block op done rest A] invariants
  -- reload the operands that are not in a register
  | inv1 => fun _ _ s => Inv' ctx₀ block done (op :: rest) A s.1 s.2
  -- point the operands at their reloaded copies; `st₂` is the state after reloading
  | inv2 _ st₂ _ => fun _ _ c => Inv' ctx₀ block done (op :: rest) A c st₂
  -- free the operands that die here; `ctx₃` is the context after redirecting
  | inv3 ctx₃ _ => fun _ _ s => Inv' ctx₀ block done (op :: rest) A ctx₃ s
  -- put the results that are used in registers: `op` is done
  | inv4 => fun _ _ s =>
      Inv' ctx₀ block (done ++ [op]) rest (fun w => A w ∨ w ∈ op.getResults! ctx₀.raw) ctx s
  all_goals grind [Inv'.forget, Inv'.load, Inv'.reload, Inv'.redirect, Inv'.advance]

/-- `spillOps`, started at the first operation of `rest`, walks to the end of the block. -/
theorem spillOps_spec (ctx₀ : WfIRContext OpCode) (block : BlockPtr)
    (hNext : next = rest.head?) :
    ⦃ Inv' ctx₀ block done rest A ctx st ⦄
    spillOps ctx st lastUses numRegisters fuel next
    ⦃ fun r => ∃ A', Inv' ctx₀ block (done ++ rest) [] A' r.1 r.2; fun _ => True ⦄ := by
  subst hNext
  induction rest generalizing fuel done A ctx st with
  | nil => cases fuel <;> simp only [List.head?_nil] <;> vcgen [spillOps] <;> grind
  | cons op rest ih =>
    cases fuel
    · simp only [List.head?_cons]
      vcgen [spillOps]
    · refine Triple.of_ok fun h r hRun => ?_
      simp only [List.head?_cons, spillOps] at hRun
      obtain ⟨⟨c, s⟩, hOp, hRun⟩ := Except.bind_eq_ok.mp hRun
      obtain ⟨h, hNext⟩ := (spillOp_spec ctx₀ block done rest A).ok h hOp
      rw [hNext] at hRun
      simpa using ih.ok h hRun

/-- `spillBlock` walks the whole block, starting with the arguments of the block in registers. -/
theorem spillBlock_spec (blockIn : block.InBounds ctx.raw) :
    ⦃ True ⦄
    spillBlock ctx block numRegisters
    ⦃ fun r => ∃ A st, Inv' ctx block (block.operationList ctx.raw).toList [] A r.1 st;
      fun _ => True ⦄ := by
  vcgen [spillBlock, spillOps_spec ctx block (done := []) (A := (· ∈ block.getArguments! ctx.raw))
    (getFirstOp!_of_operationList blockIn)] invariants
  · fun _ _ values => ∀ w ∈ values, w ∈ block.getArguments! ctx.raw
  all_goals grind [Inv'.start, mem_getArguments!]

/-! ## The pass preserves semantics -/

attribute [local grind →] inBounds_of_mem_operationList

variable {newCtx : WfIRContext OpCode} {root : OperationPtr} {mapping : ValueMapping ctx newCtx}
  {state : InterpreterState ctx} {state' : InterpreterState newCtx}

/-- `spillBlock_isRefinedBy` of `SpillShape.lean`, proved with the triples of this file. -/
theorem spillBlock_isRefinedBy' (hVerif : newCtx.Verified root)
    (blockIn : block.InBounds ctx.raw) (blockIn' : block.InBounds newCtx.raw)
    (hspill : spillBlock ctx block numRegisters = .ok (newCtx, slots))
    (hmapping : ∀ value, (mapping value).val = value.val)
    (hstate : state.isRefinedBy state' mapping)
    (hargs : ∀ arg ∈ block.getArguments! ctx.raw, (state.variables.getVar? arg).isSome) :
    Interp.isRefinedBy
      (fun r r' => r.1.isRefinedBy r'.1 mapping ∧ ControlFlowAction.optionIsRefinedBy r.2 r'.2)
      (interpretOpList (block.operationList ctx.raw).toList state)
      (interpretOpList (block.operationList newCtx.raw).toList state') := by
  obtain ⟨A₁, st, doneT, C₁, hEnd, -⟩ := (spillBlock_spec blockIn).ok trivial hspill
  have hSpilled := hEnd.spilled
  have hOps : (block.operationList newCtx.raw).toList = doneT := by simpa using hEnd.ops
  rw [← hOps] at hSpilled
  exact hSpilled.interpretOpList_isRefinedBy hVerif _ _ hmapping (fun _ _ h => h.elim)
    (fun _ => inBounds_of_mem_getArguments!) hstate (fun _ _ h => h.elim) hargs

end Veir.RegisterSpilling
