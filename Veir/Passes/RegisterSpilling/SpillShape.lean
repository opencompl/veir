module

import Veir.Passes.RegisterSpilling.SpillRefinement
import all Veir.Passes.RegisterSpilling.RegisterSpilling
import Veir.Rewriter.WfRewriter.GetSet
import Veir.Rewriter.WfRewriter.InBounds
import all Veir.Rewriter.WfRewriter.Basic
import all Veir.GlobalOpInfo
import all Veir.IR.OpCode
import all Veir.IR.Basic

namespace Veir

/-!
# Register spilling: the pass produces the right shape

`Veir.Passes.RegisterSpilling.SpillRefinement` proves that a block of the shape `Spilled` refines
the original block. This file proves that `RegisterSpilling.spillBlock` produces that shape
(`spillBlock_spilled`), and combines the two into the statement about the pass
(`spillBlock_isRefinedBy`).

The theorems here are private to this module, because the functions of the pass are private to
theirs.
-/

namespace RegisterSpilling

variable {ctx₀ ctx ctx' : WfIRContext OpCode} {block : BlockPtr} {op o newOp : OperationPtr}
  {done rest doneT pre post : List OperationPtr} {A : ValuePtr → Prop}
  {C : ValuePtr → ValuePtr → Prop} {st st' : SpillState} {x v r : ValuePtr}
  {use : OpOperandPtr} {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpCode Dialect]
  {opType : Dialect} {properties : propertiesOf opType}

/-! ## The block's list of operations -/

/-- An operation of a block's list is in bounds. -/
theorem inBounds_of_mem_operationList (blockIn : block.InBounds ctx.raw)
    (h : o ∈ (block.operationList ctx.raw).toList) : o.InBounds ctx.raw := by
  have := BlockPtr.operationListWF ctx.raw block blockIn ctx.wellFormed
  grind [BlockPtr.OpChain]

/-- The operations of a block are pairwise different. -/
theorem nodup_operationList (blockIn : block.InBounds ctx.raw) :
    (block.operationList ctx.raw).toList.Nodup :=
  BlockPtr.OpChain_array_toList_Nodup
    (BlockPtr.operationListWF ctx.raw block blockIn ctx.wellFormed)

/-- The operation after `op` in its block is the next one in the block's list. -/
theorem getNextOp!_of_operationList (blockIn : block.InBounds ctx.raw)
    (h : (block.operationList ctx.raw).toList = pre ++ op :: post) :
    op.getNextOp! ctx.raw = post.head? := by
  have hChain := BlockPtr.operationListWF ctx.raw block blockIn ctx.wellFormed
  generalize block.operationList ctx.raw _ _ = array at h hChain
  obtain rfl : array = (pre ++ op :: post).toArray := by simp [← h]
  have hIdx : (pre ++ op :: post)[pre.length + 1]? = post[0]? := by
    rw [List.getElem?_append_right (by omega)]
    simp
  simpa [List.head?_eq_getElem?, hIdx] using hChain.next (i := pre.length) (by simp)

/-- The first operation of a block is the head of the block's list. -/
theorem getFirstOp!_of_operationList (blockIn : block.InBounds ctx.raw) :
    block.getFirstOp! ctx.raw = (block.operationList ctx.raw).toList.head? := by
  rw [(BlockPtr.operationListWF ctx.raw block blockIn ctx.wellFormed).first]
  simp [List.head?_eq_getElem?]

/-! ## What the two edits of the pass do to the context -/

/-- A successful `createOp!` at an insertion point is a successful `createOp`. -/
theorem createOp!_eq_some
    (h : WfRewriter.createOp! ctx opType resultTypes operands #[] #[] properties (some ip) =
      some (ctx', newOp)) :
    ∃ hoper hblock hregions hins,
      WfRewriter.createOp ctx opType resultTypes operands #[] #[] properties (some ip)
        hoper hblock hregions hins = some (ctx', newOp) := by
  simp only [WfRewriter.createOp!] at h
  repeat' split at h
  all_goals first
    | (refine ⟨by assumption, by assumption, by assumption, by grind, ?_⟩; simp_all; done)
    | exact absurd h (by simp [panicWithPosWithDecl, panic, panicCore])

/-- Inserting at the length of a prefix puts the new element right after that prefix. -/
theorem List.insertIdx_length_append {α : Type} (pre l : List α) (a : α) :
    (pre ++ l).insertIdx pre.length a = pre ++ a :: l := by
  induction pre <;> simp_all [List.insertIdx_succ_cons]

/-- Inserting at the position of `a` puts the new element right in front of `a`. -/
theorem toList_insertIdx_idxOf {α : Type} [DecidableEq α] {array : Array α} {a new : α}
    {pre post : List α} (hList : array.toList = pre ++ a :: post) (hNotMem : a ∉ pre)
    (h : array.idxOf a ≤ array.size) :
    (array.insertIdx (array.idxOf a) new h).toList = pre ++ new :: a :: post := by
  obtain ⟨list⟩ := array
  subst hList
  simp [List.idxOf_append, hNotMem, List.insertIdx_length_append]

/-- Creating an operation before `op` puts it right in front of `op` in the block's list. -/
theorem operationList_createOp_before {hoper hblock hregions hins}
    (h : WfRewriter.createOp ctx opType resultTypes operands #[] #[] properties
      (some (.before op)) hoper hblock hregions hins = some (ctx', newOp))
    (blockIn : block.InBounds ctx.raw) (blockIn' : block.InBounds ctx'.raw)
    (hParent : op.getParent! ctx.raw = some block)
    (hList : (block.operationList ctx.raw).toList = pre ++ op :: post) (hNotMem : op ∉ pre) :
    (block.operationList ctx'.raw).toList = pre ++ newOp :: op :: post := by
  simp only [WfRewriter.createOp] at h
  split at h
  · simp at h
  rename_i rawCtx newOp' hRaw
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hOps := BlockPtr.operationList_rewriter_createOp (block := block) (blockIn := blockIn')
    (newCtxWf := Rewriter.createOp_WellFormed ctx.wellFormed hRaw) hRaw ctx.wellFormed
  simp only [InsertPoint.block!_before_eq, hParent, ↓reduceDIte,
    InsertPoint.idxIn_before_eq] at hOps
  simp only [hOps]
  exact toList_insertIdx_idxOf hList hNotMem _

/-- Creating an operation leaves every other operation as it was. -/
theorem kept_createOp {hoper hblock hregions hins}
    (h : WfRewriter.createOp ctx opType resultTypes operands #[] #[] properties ip
      hoper hblock hregions hins = some (ctx', newOp)) (oIn : o.InBounds ctx.raw)
    (hne : o ≠ newOp) : Kept ctx ctx' (fun _ _ => False) o :=
  ⟨oIn, WfRewriter.createOp_inBounds_mono (ptr := .operation o) h oIn, by grind,
    fun _ => by grind, by grind, by grind, by grind, by grind, fun _ _ => .inl (by grind)⟩

/-- The raw context after `replaceOperand!`, when the use and the new value are in bounds. -/
theorem replaceOperand!_raw (useIn : use.InBounds ctx.raw) (valueIn : v.InBounds ctx.raw) :
    (WfRewriter.replaceOperand! ctx use v).raw =
      Rewriter.replaceUse ctx.raw use v useIn valueIn (by grind) := by
  simp [WfRewriter.replaceOperand!, useIn, valueIn, WfRewriter.replaceOperand]

/-- Replacing an operand does not change the result types of any operation. -/
theorem getResultTypes!_replaceUse {ctx : IRContext OpCode} {useIn valueIn ctxIn} :
    o.getResultTypes! (Rewriter.replaceUse ctx use v useIn valueIn ctxIn) =
      o.getResultTypes! ctx := by
  apply Array.ext
  · simp [OperationPtr.getResultTypes!.size_eq_getNumResults!]
  · intro i h₁ h₂
    simp only [OperationPtr.getResultTypes!.getElem_eq]
    have := ValuePtr.getType!_replaceUse (ctx := ctx) (use := use) (value' := v)
      (useIn := useIn) (newValueInBounds := valueIn) (ctxIn := ctxIn)
      (v := .opResult (o.getResult i))
    grind

/-- Replacing operand `i` of `op` by `r` changes that operand, and nothing else. -/
theorem kept_replaceOperand! (useIn : (op.getOpOperand i).InBounds ctx.raw)
    (rIn : r.InBounds ctx.raw) (oIn : o.InBounds ctx.raw) :
    Kept ctx (WfRewriter.replaceOperand! ctx (op.getOpOperand i) r)
      (fun x v => o = op ∧ x = r ∧ v = op.getOperand! ctx.raw i) o := by
  have hRaw := replaceOperand!_raw useIn rIn
  refine ⟨oIn, by rw [hRaw]; grind, by simp [hRaw], fun _ => by simp [hRaw],
    by rw [hRaw, getResultTypes!_replaceUse], by simp [hRaw], by simp [hRaw], by simp [hRaw],
    fun j _ => ?_⟩
  rw [hRaw, OperationPtr.getOperand!_eq_OpOperandPtr_get!, OpOperandPtr.getValue!_replaceUse]
  split
  · next hEq =>
    obtain ⟨rfl, rfl⟩ : op = o ∧ i = j := by simpa [OperationPtr.getOpOperand_def] using hEq
    exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl OperationPtr.getOperand!_eq_OpOperandPtr_get!.symm

/-! ## Loops that can throw, and the data structures of the pass -/

theorem pure_eq_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

/-- An invariant of the body of a `for` loop over a list holds after the loop. -/
theorem forIn_list_except_invariant {α β ε : Type} {l : List α} {init : β}
    {f : α → β → Except ε (ForInStep β)} {P : β → Prop} {res : β}
    (h : forIn l init f = .ok res) (h0 : P init)
    (hstep : ∀ a, a ∈ l → ∀ b r, P b → f a b = .ok r → P r.value) : P res := by
  induction l generalizing init with
  | nil => exact pure_eq_ok.mp h ▸ h0
  | cons a l ih =>
    simp only [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := Except.bind_eq_ok.mp h
    have hP := hstep a (by simp) init r h0 hr
    cases r with
    | done b => exact pure_eq_ok.mp h ▸ hP
    | yield b => exact ih h hP fun a' ha' => hstep a' (by simp [ha'])

/-- An invariant of the body of a `for` loop over an array holds after the loop. -/
theorem forIn_array_except_invariant {α β ε : Type} {array : Array α} {init : β}
    {f : α → β → Except ε (ForInStep β)} {P : β → Prop} {res : β}
    (h : forIn array init f = .ok res) (h0 : P init)
    (hstep : ∀ a, a ∈ array → ∀ b r, P b → f a b = .ok r → P r.value) : P res := by
  rw [← Array.forIn_toList] at h
  exact forIn_list_except_invariant h h0 fun a ha => hstep a (by simpa using ha)

/-- An element of a prefix of an array is an element of the array. -/
theorem mem_of_mem_take {α : Type} {array : Array α} {n : Nat} {a : α}
    (h : a ∈ array.take n) : a ∈ array := by
  simp only [Array.take_eq_extract, Array.mem_iff_getElem, Array.size_extract,
    Array.getElem_extract] at h
  obtain ⟨i, hi, rfl⟩ := h
  simp

/-- A lookup after an insertion finds the old entry or the inserted one. -/
theorem getElem?_insert_cases {m : Std.HashMap ValuePtr ValuePtr} {k a w s : ValuePtr}
    (h : (m.insert k a)[w]? = some s) : m[w]? = some s ∨ (s = a ∧ w = k) := by
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · next hEq => exact .inr ⟨(Option.some.inj h).symm, (beq_iff_eq.mp hEq).symm⟩
  · exact .inl h

/-! ## The invariant

While the pass walks a block, the block of the current context `ctx` is `doneT ++ rest`. `rest`
are the original operations still to do, of which only the first one may have had operands
redirected. `doneT` is everything in front of them, already related to the original operations
`done`. `ctx₀` is the original context, and `A` and `C` are the bookkeeping of `Spilled`.
-/

/-- The arguments of a block are values of its context. -/
theorem inBounds_of_mem_getArguments! (h : v ∈ block.getArguments! ctx.raw) :
    v.InBounds ctx.raw := by
  obtain ⟨index, hIndex, rfl⟩ := BlockPtr.getArguments!.mem_iff_exists_index.mp h
  grind

structure Inv (ctx₀ : WfIRContext OpCode) (block : BlockPtr) (done rest : List OperationPtr)
    (A : ValuePtr → Prop) (ctx : WfIRContext OpCode) (doneT : List OperationPtr)
    (C : ValuePtr → ValuePtr → Prop) : Prop where
  blockIn₀ : block.InBounds ctx₀.raw
  blockIn : block.InBounds ctx.raw
  ops₀ : (block.operationList ctx₀.raw).toList = done ++ rest
  ops : (block.operationList ctx.raw).toList = doneT ++ rest
  spilled : Spilled ctx₀ ctx (fun _ _ => False) (· ∈ block.getArguments! ctx₀.raw) done doneT C A
  mono : ∀ o : OperationPtr, o.InBounds ctx₀.raw → o.InBounds ctx.raw
  kept : ∀ o, o ∈ rest → Kept ctx₀ ctx C o
  copy : ∀ y w, C y w → y.InBounds ctx.raw ∧ ¬ y.InBounds ctx₀.raw ∧ A w
  availIn : ∀ w, A w → w.InBounds ctx₀.raw
  restNew : ∀ o, o ∈ rest → ∀ r, r ∈ o.getResults! ctx₀.raw → ¬ A r

/-- What the pass remembers is true: loaded values are available, slots and reloads are copies. -/
structure Books (A : ValuePtr → Prop) (C : ValuePtr → ValuePtr → Prop) (st : SpillState) :
    Prop where
  loaded : ∀ w, w ∈ st.loadedValues → A w
  slots : ∀ w s, st.slots[w]? = some s → C s w
  current : ∀ w r, st.current[w]? = some r → C r w

/-- The invariant for the context and the state of the pass, with the bookkeeping hidden. -/
def Inv' (ctx₀ : WfIRContext OpCode) (block : BlockPtr) (done rest : List OperationPtr)
    (A : ValuePtr → Prop) (ctx : WfIRContext OpCode) (st : SpillState) : Prop :=
  ∃ doneT C, Inv ctx₀ block done rest A ctx doneT C ∧ Books A C st

theorem Inv.disjoint (hInv : Inv ctx₀ block done rest A ctx doneT C) :
    ∀ a ∈ doneT, ∀ b ∈ rest, a ≠ b := by
  have := nodup_operationList hInv.blockIn
  rw [hInv.ops, List.nodup_append] at this
  exact this.2.2

/-- Inserting a spill or reload before `op` keeps the invariant, with one more copy. -/
theorem Inv.insertCopy (hInv : Inv ctx₀ block done (op :: rest) A ctx doneT C)
    {k : Riscv_RegAlloc} {properties : propertiesOf k} {resultTypes : Array TypeAttr}
    (hRes : 0 < resultTypes.size)
    (hCreate : WfRewriter.createOp! ctx k resultTypes #[x] #[] #[] properties
      (some (.before op)) = some (ctx', newOp))
    (hAv : A v) (hOrig : x = v ∨ C x v) :
    Inv ctx₀ block done (op :: rest) A ctx' (doneT ++ [newOp])
      (fun y w => C y w ∨ (y = newOp.getResult 0 ∧ w = v)) := by
  obtain ⟨hoper, hblock, hregions, hins, hCreate'⟩ := createOp!_eq_some hCreate
  have hFresh : ¬ newOp.InBounds ctx.raw := WfRewriter.createOp_new_not_inBounds _ hCreate'
  have hMono : ∀ ptr : GenericPtr, ptr.InBounds ctx.raw → ptr.InBounds ctx'.raw :=
    fun ptr => WfRewriter.createOp_inBounds_mono hCreate'
  have hIn : ∀ o, o ∈ doneT ++ op :: rest → o.InBounds ctx.raw := fun o ho =>
    inBounds_of_mem_operationList hInv.blockIn (by rw [hInv.ops]; exact ho)
  -- Every operation of the block is different from the new one, so it is left alone.
  have hSame : ∀ o, o ∈ doneT ++ op :: rest → Kept ctx ctx' (fun _ _ => False) o := fun o ho =>
    kept_createOp hCreate' (hIn o ho) fun hEq => hFresh (hEq ▸ hIn o ho)
  have hParent : op.getParent! ctx.raw = some block :=
    (BlockPtr.operationList.mem (hctx := ctx.wellFormed) (hblock := hInv.blockIn)
      (hIn op (by simp))).mpr (by simp [← Array.mem_toList_iff, hInv.ops])
  have blockIn' : block.InBounds ctx'.raw := hMono (.block block) hInv.blockIn
  have hResNotIn : ¬ (ValuePtr.opResult (newOp.getResult 0)).InBounds ctx.raw :=
    fun hIn => hFresh (by grind)
  have hc : IsCopyOf ctx' newOp x :=
    ⟨WfRewriter.createOp_new_inBounds _ hCreate', ⟨k, by
      rw [OperationPtr.getOpType!_WfRewriter_createOp hCreate']
      simp only [↓reduceIte]
      rfl⟩, by grind, by grind⟩
  exact
    { hInv with
      blockIn := blockIn'
      ops := by
        simpa using operationList_createOp_before hCreate' hInv.blockIn blockIn' hParent
          hInv.ops fun h => hInv.disjoint op h op (by simp) rfl
      spilled := by
        simpa using (hInv.spilled.of_kept fun o ho => hSame o (List.mem_append_left _ ho)).append
          (.copy hc (fun h => hFresh (hInv.mono _ h))
            (fun y w hyw hEq => hResNotIn (hEq ▸ (hInv.copy y w hyw).1)) hAv hOrig .nil)
      mono := fun o h => hMono (.operation o) (hInv.mono o h)
      kept := fun o ho => ((hInv.kept o ho).trans (hSame o (List.mem_append_right _ ho))
        fun _ _ _ h => h.elim).mono fun _ _ => .inl
      copy := by
        rintro y w (hyw | ⟨rfl, rfl⟩)
        · exact ⟨hMono (.value y) (hInv.copy y w hyw).1, (hInv.copy y w hyw).2⟩
        · have : newOp.getNumResults! ctx'.raw = resultTypes.size := by grind
          exact ⟨by grind, fun hIn => hFresh (hInv.mono _ (by grind)), hAv⟩ }

/-- Redirecting an operand of `op` to a copy of it keeps the invariant. -/
theorem Inv.replaceOperand (hInv : Inv ctx₀ block done (op :: rest) A ctx doneT C)
    (hi : i < op.getNumOperands! ctx.raw) (hCr : C r (op.getOperand! ctx.raw i)) :
    Inv ctx₀ block done (op :: rest) A
      (WfRewriter.replaceOperand! ctx (op.getOpOperand i) r) doneT C := by
  have rIn : r.InBounds ctx.raw := (hInv.copy _ _ hCr).1
  have useIn : (op.getOpOperand i).InBounds ctx.raw := by
    have := (hInv.kept op (by simp)).inBounds'
    grind
  have hStep : ∀ o, o ∈ doneT ++ op :: rest → Kept ctx _ _ o := fun o ho =>
    kept_replaceOperand! useIn rIn
      (inBounds_of_mem_operationList hInv.blockIn (by rw [hInv.ops]; exact ho))
  have hInIff : ∀ ptr : GenericPtr,
      ptr.InBounds (WfRewriter.replaceOperand! ctx (op.getOpOperand i) r).raw ↔
        ptr.InBounds ctx.raw := fun ptr => by
    rw [replaceOperand!_raw useIn rIn]
    grind
  have blockIn' := (hInIff (.block block)).mpr hInv.blockIn
  exact
    { hInv with
      blockIn := blockIn'
      ops := by
        have h := BlockPtr.opChain_rewriter_replaceUse (use := op.getOpOperand i) (newValue := r)
          (useIn := useIn) (newIn := rIn) (ctxIn := by grind)
          (BlockPtr.operationList_iff_BlockPtr_OpChain.mpr (rfl : block.operationList ctx.raw = _))
        rw [← replaceOperand!_raw useIn rIn] at h
        rw [BlockPtr.operationList_iff_BlockPtr_OpChain.mp h, hInv.ops]
      spilled := hInv.spilled.of_kept fun o ho => (hStep o (List.mem_append_left _ ho)).mono
        fun _ _ h => (hInv.disjoint o ho op (by simp) h.1).elim
      mono := fun o h => (hInIff (.operation o)).mpr (hInv.mono o h)
      -- The operand that is replaced is still the original one: it has a copy, so it is no copy.
      kept := fun o ho => (hInv.kept o ho).trans (hStep o (List.mem_append_right _ ho))
        fun j hj x ⟨hEq, hx, hv⟩ => by
          subst hEq hx
          rcases (hInv.kept o ho).operands j hj with h | h
          · rw [← h, hv]
            exact hCr
          · exact absurd (hv ▸ hInv.availIn _ (hInv.copy _ _ hCr).2.2) (hInv.copy _ _ h).2.1
      copy := fun y w hyw =>
        ⟨(hInIff (.value y)).mpr (hInv.copy y w hyw).1, (hInv.copy y w hyw).2⟩ }

/-- Once `spillOp` is done with `op`, the invariant moves past it. -/
theorem Inv.advance (hInv : Inv ctx₀ block done (op :: rest) A ctx doneT C) :
    Inv ctx₀ block (done ++ [op]) rest (fun w => A w ∨ w ∈ op.getResults! ctx₀.raw) ctx
      (doneT ++ [op]) C := by
  have hNodup₀ := nodup_operationList hInv.blockIn₀
  rw [hInv.ops₀, List.nodup_append] at hNodup₀
  exact
    { hInv with
      ops₀ := by simp [hInv.ops₀]
      ops := by simp [hInv.ops]
      spilled := hInv.spilled.append
        (.keep (hInv.kept op (by simp)) (hInv.restNew op (by simp)) .nil)
      kept := fun o ho => hInv.kept o (by simp [ho])
      copy := fun y w hyw =>
        ⟨(hInv.copy y w hyw).1, (hInv.copy y w hyw).2.1, .inl (hInv.copy y w hyw).2.2⟩
      availIn := fun w hw => hw.elim (hInv.availIn w) OperationPtr.inBounds_of_mem_getResults!
      restNew := by
        rintro o ho r hr (hA | hOp)
        · exact hInv.restNew o (by simp [ho]) r hr hA
        · obtain ⟨i, _, rfl⟩ := OperationPtr.getResults!.mem_iff_exists_index.mp hr
          obtain ⟨j, _, hEq⟩ := OperationPtr.getResults!.mem_iff_exists_index.mp hOp
          obtain rfl : o = op := by grind [OperationPtr.getResult_def]
          exact (List.nodup_cons.mp hNodup₀.2.1).1 ho }

/-! ## The functions of the pass keep the invariant -/

/-- Evicting an available value keeps the invariant. -/
theorem Inv'.evictValue (hInv : Inv' ctx₀ block done (op :: rest) A ctx st) (hAv : A v)
    (h : evictValue ctx st op v = .ok (ctx', st')) :
    Inv' ctx₀ block done (op :: rest) A ctx' st' := by
  obtain ⟨doneT, C, hInv, hB⟩ := hInv
  have hLoaded : ∀ w, w ∈ st.loadedValues.erase v → A w :=
    fun w hw => hB.loaded w (Array.mem_of_mem_erase hw)
  unfold RegisterSpilling.evictValue at h
  simp only at h
  split at h
  · cases pure_eq_ok.mp h
    exact ⟨doneT, C, hInv, hLoaded, hB.slots, hB.current⟩
  obtain ⟨⟨ctx₂, slot⟩, hSpill, h⟩ := Except.bind_eq_ok.mp h
  cases pure_eq_ok.mp h
  simp only [insertSpill] at hSpill
  split at hSpill
  · next ctx₃ newOp hCreate =>
    cases pure_eq_ok.mp hSpill
    exact ⟨_, _, hInv.insertCopy (by simp) hCreate hAv (.inl rfl), hLoaded,
      fun w s h => (getElem?_insert_cases h).imp_left (hB.slots w s),
      fun w r h => .inl (hB.current w r h)⟩
  · cases hSpill

/-- The eviction loop keeps the invariant. -/
theorem Inv'.evict (hInv : Inv' ctx₀ block done (op :: rest) A ctx st)
    (h : evict ctx st op needed numRegisters = .ok (ctx', st')) :
    Inv' ctx₀ block done (op :: rest) A ctx' st' := by
  have hLoaded := hInv.elim fun _ h => h.elim fun _ h => h.2.loaded
  simp only [RegisterSpilling.evict] at h
  split at h
  · cases h
  obtain ⟨⟨ctx₂, st₂⟩, hLoop, h⟩ := Except.bind_eq_ok.mp h
  cases pure_eq_ok.mp h
  refine forIn_array_except_invariant
    (P := fun s => Inv' ctx₀ block done (op :: rest) A s.1 s.2) hLoop hInv ?_
  intro value hValue b r hb hr
  obtain ⟨_, hx, hr⟩ := Except.bind_eq_ok.mp hr
  cases pure_eq_ok.mp hr
  exact hb.evictValue (hLoaded value (Array.mem_filter.mp (mem_of_mem_take hValue)).1) hx

/-- `spillOp` keeps the invariant, and the results of `op` that it loads become available. -/
theorem Inv'.spillOp (hInv : Inv' ctx₀ block done (op :: rest) A ctx st)
    (h : spillOp ctx st lastUses numRegisters op = .ok (ctx', st')) :
    ∃ doneT C, Inv ctx₀ block done (op :: rest) A ctx' doneT C ∧
      Books (fun w => A w ∨ w ∈ op.getResults! ctx₀.raw) C st' := by
  simp only [RegisterSpilling.spillOp] at h
  -- 1. Evict to make room for the operands.
  obtain ⟨⟨ctx₁, st₁⟩, hEvict₁, h⟩ := Except.bind_eq_ok.mp h
  -- 2. Reload the operands that are not in a register.
  obtain ⟨⟨ctx₂, st₂⟩, hReload, h⟩ := Except.bind_eq_ok.mp h
  have hInv₂ : Inv' ctx₀ block done (op :: rest) A ctx₂ st₂ := by
    refine forIn_array_except_invariant
      (P := fun s => Inv' ctx₀ block done (op :: rest) A s.1 s.2) hReload (hInv.evict hEvict₁) ?_
    intro value _ b r ⟨doneT, C, hb, hB⟩ hr
    split at hr
    · cases pure_eq_ok.mp hr
      exact ⟨doneT, C, hb, hB⟩
    split at hr
    · next slot hSlot =>
      obtain ⟨⟨ctx₃, reloaded⟩, hIns, hr⟩ := Except.bind_eq_ok.mp hr
      cases pure_eq_ok.mp hr
      simp only [insertReload] at hIns
      split at hIns
      · next ctx₄ newOp hCreate =>
        cases pure_eq_ok.mp hIns
        have hCslot := hB.slots value slot hSlot
        have hAv := (hb.copy _ _ hCslot).2.2
        exact ⟨_, _, hb.insertCopy (by simp) hCreate hAv (.inr hCslot),
          fun w hw => (Array.mem_push.mp hw).elim (hB.loaded w) (· ▸ hAv),
          fun w s h => .inl (hB.slots w s h),
          fun w r h => (getElem?_insert_cases h).imp_left (hB.current w r)⟩
      · cases hIns
    · cases hr
  -- 3. Point the operands of `op` at their reloaded copies.
  obtain ⟨ctx₃, hReplace, h⟩ := Except.bind_eq_ok.mp h
  have hNum₂ : op.getNumOperands! ctx₂.raw = op.getNumOperands! ctx₀.raw :=
    hInv₂.elim fun _ h => h.elim fun _ h => (h.1.kept op (by simp)).numOperands
  have hInv₃ : Inv' ctx₀ block done (op :: rest) A ctx₃ st₂ := by
    simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at hReplace
    refine forIn_list_except_invariant
      (P := fun c => Inv' ctx₀ block done (op :: rest) A c st₂) hReplace hInv₂ ?_
    intro i hi b r ⟨doneT, C, hb, hB⟩ hr
    have hi' : i < op.getNumOperands! b.raw := by
      simp [Std.Legacy.Range.size] at hi
      rw [(hb.kept op (by simp)).numOperands, ← hNum₂]
      omega
    split at hr <;> cases pure_eq_ok.mp hr
    · next reloaded hCur => exact ⟨doneT, C, hb.replaceOperand hi' (hB.current _ _ hCur), hB⟩
    · exact ⟨doneT, C, hb, hB⟩
  have hRes : op.getResults! ctx₃.raw = op.getResults! ctx₀.raw :=
    hInv₃.elim fun _ h => h.elim fun _ h => (h.1.kept op (by simp)).getResults!_eq
  -- 4. Operands used for the last time free their registers.
  obtain ⟨st₄, hLast, h⟩ := Except.bind_eq_ok.mp h
  rw [Std.HashSet.forIn_eq_forIn_toList] at hLast
  have hInv₄ := forIn_list_except_invariant
    (P := Inv' ctx₀ block done (op :: rest) A ctx₃) hLast hInv₃ fun value _ b r hb hr => by
      obtain ⟨doneT, C, hb, hB⟩ := hb
      cases pure_eq_ok.mp hr
      exact ⟨doneT, C, hb, fun w hw => hB.loaded w (Array.mem_of_mem_erase hw), hB.slots,
        hB.current⟩
  -- 5. Evict to make room for the results.
  obtain ⟨⟨ctx₅, st₅⟩, hEvict₂, h⟩ := Except.bind_eq_ok.mp h
  obtain ⟨doneT, C, hI, hB⟩ := hInv₄.evict hEvict₂
  -- 6. The results that are used become loaded.
  obtain ⟨st₆, hResults, h⟩ := Except.bind_eq_ok.mp h
  have hB₆ := forIn_array_except_invariant
    (P := Books (fun w => A w ∨ w ∈ op.getResults! ctx₀.raw) C) hResults
    ⟨fun w hw => .inl (hB.loaded w hw), hB.slots, hB.current⟩ fun result hResult b r hb hr => by
      split at hr <;> cases pure_eq_ok.mp hr
      · exact ⟨fun w hw => (Array.mem_push.mp hw).elim (hb.loaded w)
          (· ▸ .inr (hRes ▸ (Array.mem_filter.mp hResult).1)), hb.slots, hb.current⟩
      · exact hb
  cases pure_eq_ok.mp h
  exact ⟨doneT, C, hI, hB₆⟩

/-- Walking the rest of the block with `spillOps` finishes the invariant. -/
theorem Inv'.spillOps (hInv : Inv' ctx₀ block done rest A ctx st)
    (h : spillOps ctx st lastUses numRegisters fuel rest.head? = .ok (ctx', st')) :
    ∃ A', Inv' ctx₀ block (done ++ rest) [] A' ctx' st' := by
  induction rest generalizing fuel done A ctx st with
  | nil =>
    cases fuel <;>
    · simp only [List.head?_nil, RegisterSpilling.spillOps] at h
      cases pure_eq_ok.mp h
      exact ⟨A, by simpa using hInv⟩
  | cons op rest ih =>
    cases fuel with
    | zero => cases h
    | succ fuel =>
      simp only [List.head?_cons, RegisterSpilling.spillOps] at h
      obtain ⟨⟨ctx₁, st₁⟩, hOp, h⟩ := Except.bind_eq_ok.mp h
      obtain ⟨doneT, C, hMid, hB⟩ := hInv.spillOp hOp
      rw [getNextOp!_of_operationList hMid.blockIn hMid.ops] at h
      obtain ⟨A', hEnd⟩ := ih ⟨_, _, hMid.advance, hB⟩ h
      exact ⟨A', by simpa using hEnd⟩

/--
The block that `spillBlock` returns has the shape `Spilled`. At the start no value is a copy,
and the available values are the arguments of the block.
-/
theorem spillBlock_spilled {newCtx : WfIRContext OpCode}
    (blockIn : block.InBounds ctx.raw) (blockIn' : block.InBounds newCtx.raw)
    (hspill : spillBlock ctx block numRegisters = .ok (newCtx, slots)) :
    ∃ (C₁ : ValuePtr → ValuePtr → Prop) (A₁ : ValuePtr → Prop),
      Spilled ctx newCtx (fun _ _ => False) (· ∈ block.getArguments! ctx.raw)
        (block.operationList ctx.raw).toList (block.operationList newCtx.raw).toList C₁ A₁ := by
  simp only [RegisterSpilling.spillBlock] at hspill
  -- The values loaded at the start are arguments of the block.
  obtain ⟨loadedValues, hArgs, hspill⟩ := Except.bind_eq_ok.mp hspill
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at hArgs
  have hLoaded := forIn_list_except_invariant
    (P := fun values => ∀ w, w ∈ values → w ∈ block.getArguments! ctx.raw) hArgs (by simp)
    fun i hi b r hb hr => by
      have hi' : i < block.getNumArguments! ctx.raw := by
        simp [Std.Legacy.Range.size] at hi
        omega
      split at hr <;> cases pure_eq_ok.mp hr
      · exact fun w hw => (Array.mem_push.mp hw).elim (hb w)
          (· ▸ BlockPtr.getArguments!.mem_iff_exists_index.mpr ⟨i, hi', rfl⟩)
      · exact hb
  obtain ⟨⟨ctx', st'⟩, hOps, hspill⟩ := Except.bind_eq_ok.mp hspill
  cases pure_eq_ok.mp hspill
  -- The invariant holds before the first operation, and `spillOps` carries it to the end.
  have hStart : Inv ctx block [] (block.operationList ctx.raw).toList
      (· ∈ block.getArguments! ctx.raw) ctx [] (fun _ _ => False) :=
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
        cases hEq }
  rw [getFirstOp!_of_operationList blockIn] at hOps
  obtain ⟨A₁, doneT, C₁, hEnd, -⟩ :=
    Inv'.spillOps ⟨_, _, hStart, hLoaded, by simp, by simp⟩ hOps
  have hSpilled := hEnd.spilled
  have hList := hEnd.ops
  simp only [List.nil_append, List.append_nil] at hSpilled hList
  exact ⟨C₁, A₁, hList ▸ hSpilled⟩

/-! ## The pass preserves semantics -/

attribute [local grind →] inBounds_of_mem_operationList

variable {newCtx : WfIRContext OpCode} {root : OperationPtr} {mapping : ValueMapping ctx newCtx}
  {state : InterpreterState ctx} {state' : InterpreterState newCtx}

/--
Spilling a block preserves its semantics: interpreting the operations of `block` is refined by
interpreting the operations of the spilled block.

The two runs start from related states (`hstate`) and end in related states with the same
control flow action. `mapping` keeps every value under its name (`hmapping`): spilling only adds
operations. The arguments of the block must be defined at the start (`hargs`), because the pass
may spill one before any operation of the block uses it.
-/
theorem spillBlock_isRefinedBy (hVerif : newCtx.Verified root)
    (blockIn : block.InBounds ctx.raw) (blockIn' : block.InBounds newCtx.raw)
    (hspill : spillBlock ctx block numRegisters = .ok (newCtx, slots))
    (hmapping : ∀ value, (mapping value).val = value.val)
    (hstate : state.isRefinedBy state' mapping)
    (hargs : ∀ arg ∈ block.getArguments! ctx.raw, (state.variables.getVar? arg).isSome) :
    Interp.isRefinedBy
      (fun r r' => r.1.isRefinedBy r'.1 mapping ∧ ControlFlowAction.optionIsRefinedBy r.2 r'.2)
      (interpretOpList (block.operationList ctx.raw).toList state)
      (interpretOpList (block.operationList newCtx.raw).toList state') := by
  obtain ⟨C₁, A₁, hSpilled⟩ := spillBlock_spilled blockIn blockIn' hspill
  exact hSpilled.interpretOpList_isRefinedBy hVerif _ _ hmapping (fun _ _ h => h.elim)
    (fun _ => inBounds_of_mem_getArguments!) hstate (fun _ _ h => h.elim) hargs

end RegisterSpilling

end Veir
