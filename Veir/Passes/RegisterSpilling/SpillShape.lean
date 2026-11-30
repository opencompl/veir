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
# Register spilling: the invariant of the walk

`Veir.Passes.RegisterSpilling.SpillRefinement` proves that a block of the shape `Spilled` refines
the original block. This file defines the invariant that the spilling pass keeps while it walks a
block (`Inv'`), and proves that the two edits of the pass keep it: inserting a spill or reload
(`Inv.insertCopy`) and redirecting an operand to a reloaded copy (`Inv'.redirect`).
`Veir.Passes.RegisterSpilling.SpillLoops` then follows the pass through its loops.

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
  simpa [List.head?_eq_getElem?, List.getElem?_append_right] using
    hChain.next (i := pre.length) (by simp)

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
    (hList : (block.operationList ctx.raw).toList = pre ++ op :: post) :
    (block.operationList ctx'.raw).toList = pre ++ newOp :: op :: post := by
  have hNodup := hList ▸ nodup_operationList blockIn
  have hParent : op.getParent! ctx.raw = some block :=
    (BlockPtr.operationListWF ctx.raw block blockIn ctx.wellFormed).opParent
      (by simp [← Array.mem_toList_iff, hList])
  simp only [WfRewriter.createOp] at h
  split at h <;> simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  rename_i rawCtx newOp' hRaw
  obtain ⟨rfl, rfl⟩ := h
  have hOps := BlockPtr.operationList_rewriter_createOp (block := block) (blockIn := blockIn')
    (newCtxWf := Rewriter.createOp_WellFormed ctx.wellFormed hRaw) hRaw ctx.wellFormed
  simp only [InsertPoint.block!_before_eq, hParent, ↓reduceDIte,
    InsertPoint.idxIn_before_eq] at hOps
  simp only [hOps]
  exact toList_insertIdx_idxOf hList (by grind) _

/-- Creating an operation leaves every other operation as it was. -/
theorem kept_createOp {hoper hblock hregions hins}
    (h : WfRewriter.createOp ctx opType resultTypes operands #[] #[] properties ip
      hoper hblock hregions hins = some (ctx', newOp)) (oIn : o.InBounds ctx.raw) :
    Kept ctx ctx' (fun _ _ => False) o := by
  have := WfRewriter.createOp_inBounds_mono (ptr := .operation o) h oIn
  constructor <;> grind

/-- `replaceOperand!` is `replaceOperand` when the use and the new value are in bounds. -/
theorem replaceOperand!_eq (useIn : use.InBounds ctx.raw) (valueIn : v.InBounds ctx.raw) :
    WfRewriter.replaceOperand! ctx use v = WfRewriter.replaceOperand ctx use v useIn valueIn := by
  simp [WfRewriter.replaceOperand!, useIn, valueIn]

/-- Replacing an operand does not change the result types of any operation. -/
theorem getResultTypes!_replaceUse {ctx : IRContext OpCode} {useIn valueIn ctxIn} :
    o.getResultTypes! (Rewriter.replaceUse ctx use v useIn valueIn ctxIn) =
      o.getResultTypes! ctx := by
  ext i hi hi'
  · grind
  · have := ValuePtr.getType!_replaceUse (ctx := ctx) (use := use) (value' := v) (useIn := useIn)
      (newValueInBounds := valueIn) (ctxIn := ctxIn) (v := .opResult (o.getResult i))
    grind

/-- Replacing operand `i` of `op` by `r` changes that operand, and nothing else. -/
theorem kept_replaceOperand {useIn : (op.getOpOperand i).InBounds ctx.raw}
    {rIn : r.InBounds ctx.raw} (oIn : o.InBounds ctx.raw) :
    Kept ctx (WfRewriter.replaceOperand ctx (op.getOpOperand i) r useIn rIn)
      (fun x v => o = op ∧ x = r ∧ v = op.getOperand! ctx.raw i) o := by
  refine ⟨oIn, by grind, ?_, fun _ => ?_, getResultTypes!_replaceUse, ?_, ?_, ?_, fun j _ => ?_⟩
    <;> simp only [WfRewriter.replaceOperand] <;> grind [OperationPtr.getOpOperand_def]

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

/-- The invariant of the walk over `block`, between the original context `ctx₀` and `ctx`. -/
structure Inv (ctx₀ : WfIRContext OpCode) (block : BlockPtr) (done rest : List OperationPtr)
    (A : ValuePtr → Prop) (ctx : WfIRContext OpCode) (doneT : List OperationPtr)
    (C : ValuePtr → ValuePtr → Prop) : Prop where
  blockIn₀ : block.InBounds ctx₀.raw
  blockIn : block.InBounds ctx.raw
  /-- The original block is `done ++ rest`. -/
  ops₀ : (block.operationList ctx₀.raw).toList = done ++ rest
  /-- The current block is `doneT ++ rest`. -/
  ops : (block.operationList ctx.raw).toList = doneT ++ rest
  /-- `doneT` is `done` with spills and reloads added. -/
  spilled : Spilled ctx₀ ctx (fun _ _ => False) (· ∈ block.getArguments! ctx₀.raw) done doneT C A
  /-- The pass only adds operations. -/
  mono : ∀ o : OperationPtr, o.InBounds ctx₀.raw → o.InBounds ctx.raw
  /-- The operations still to do are the original ones, up to operands redirected to copies. -/
  kept : ∀ o, o ∈ rest → Kept ctx₀ ctx C o
  /-- A copy is a new value, and it copies an available value. -/
  copy : ∀ y w, C y w → y.InBounds ctx.raw ∧ ¬ y.InBounds ctx₀.raw ∧ A w
  /-- Available values are original values. -/
  availIn : ∀ w, A w → w.InBounds ctx₀.raw
  /-- The results of the operations still to do are not available yet. -/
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

/-- At the start, the pass has done nothing, and the arguments of the block are available. -/
theorem Inv'.start (blockIn : block.InBounds ctx.raw)
    (hLoaded : ∀ w ∈ loadedValues, w ∈ block.getArguments! ctx.raw) :
    Inv' ctx block [] (block.operationList ctx.raw).toList (· ∈ block.getArguments! ctx.raw) ctx
      { loadedValues } :=
  ⟨[], fun _ _ => False,
    { blockIn₀ := blockIn, blockIn := blockIn, ops₀ := by simp, ops := by simp, spilled := .nil
      mono := fun _ h => h, copy := nofun, availIn := fun _ => inBounds_of_mem_getArguments!
      kept := fun o ho => .refl (inBounds_of_mem_operationList blockIn ho)
      restNew := by
        grind [OperationPtr.getResults!.mem_iff_exists_index,
          BlockPtr.getArguments!.mem_iff_exists_index] },
    hLoaded, by simp, by simp⟩

/-! ## What the invariant knows -/

/-- A value in a register is available. -/
@[grind →] theorem Inv'.loaded (h : Inv' ctx₀ block done rest A ctx st)
    (hv : v ∈ st.loadedValues) : A v :=
  let ⟨_, _, _, hB⟩ := h; hB.loaded v hv

/-- For `op`, the next operation to do: the pass has not changed its number of operands or its
results, and the operation after it is the first one of `rest`. -/
@[grind →] theorem Inv'.head (h : Inv' ctx₀ block done (op :: rest) A ctx st) :
    op.getNumOperands! ctx.raw = op.getNumOperands! ctx₀.raw ∧
    op.getResults! ctx.raw = op.getResults! ctx₀.raw ∧ op.getNextOp! ctx.raw = rest.head? :=
  let ⟨_, _, hI, _⟩ := h
  ⟨(hI.kept op (by simp)).numOperands, (hI.kept op (by simp)).getResults!_eq,
    getNextOp!_of_operationList hI.blockIn hI.ops⟩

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
  ⟨_, _, hI, by cases hB; constructor <;> grind⟩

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
  have hMono := fun ptr : GenericPtr => WfRewriter.createOp_inBounds_mono (ptr := ptr) hCreate'
  -- Every operation of the block is different from the new one, so it is left alone.
  have hSame : ∀ o, o ∈ doneT ++ op :: rest → Kept ctx ctx' (fun _ _ => False) o := fun o ho =>
    kept_createOp hCreate' (inBounds_of_mem_operationList hInv.blockIn (hInv.ops ▸ ho))
  have blockIn' : block.InBounds ctx'.raw := hMono (.block block) hInv.blockIn
  have hc : IsCopyOf ctx' newOp x :=
    ⟨by grind, ⟨k, by simp [OperationPtr.getOpType!_WfRewriter_createOp hCreate']; rfl⟩, by grind,
      by grind⟩
  exact
    { hInv with
      blockIn := blockIn'
      ops := by simpa using operationList_createOp_before hCreate' hInv.blockIn blockIn' hInv.ops
      spilled := by
        simpa using (hInv.spilled.of_kept fun o ho => hSame o (List.mem_append_left _ ho)).append
          (.copy hc (fun h => hFresh (hInv.mono _ h))
            (fun y w hyw => by have := (hInv.copy y w hyw).1; grind) hAv hOrig .nil)
      mono := fun o h => hMono (.operation o) (hInv.mono o h)
      kept := fun o ho => ((hInv.kept o ho).trans (hSame o (List.mem_append_right _ ho))
        fun _ _ _ h => h.elim).mono fun _ _ => .inl
      copy := by grind [hInv.copy, hInv.mono] }

/-- Spilling an available value before `op` keeps the invariant. -/
theorem Inv'.spill (h : Inv' ctx₀ block done (op :: rest) A ctx st) (hAv : A v)
    (hCreate : WfRewriter.createOp! ctx Riscv_RegAlloc.spill
      #[(RegisterType.mk .stack none : TypeAttr)] #[v] #[] #[] () (some (.before op)) =
        some (ctx', newOp)) :
    Inv' ctx₀ block done (op :: rest) A ctx'
      { st with loadedValues := st.loadedValues.erase v,
                slots := st.slots.insert v (newOp.getResult 0) } :=
  let ⟨_, _, hI, hB⟩ := h
  ⟨_, _, hI.insertCopy (by simp) hCreate hAv (.inl rfl), by cases hB; constructor <;> grind⟩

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
  ⟨_, _, hI.insertCopy (by simp) hCreate hAv (.inr hC), by cases hB; constructor <;> grind⟩

/-- Pointing an operand of `op` at its reloaded copy keeps the invariant. -/
theorem Inv'.redirect (h : Inv' ctx₀ block done (op :: rest) A ctx st)
    (hi : i < op.getNumOperands! ctx.raw) (hr : st.current[op.getOperand! ctx.raw i]? = some r) :
    Inv' ctx₀ block done (op :: rest) A (WfRewriter.replaceOperand! ctx (op.getOpOperand i) r)
      st := by
  obtain ⟨doneT, C, hInv, hB⟩ := h
  have hCr := hB.current _ _ hr
  have rIn : r.InBounds ctx.raw := (hInv.copy _ _ hCr).1
  have useIn : (op.getOpOperand i).InBounds ctx.raw := by
    grind [(hInv.kept op (by simp)).inBounds']
  rw [replaceOperand!_eq useIn rIn]
  have hStep : ∀ o, o ∈ doneT ++ op :: rest → Kept ctx _ _ o := fun o ho =>
    kept_replaceOperand (useIn := useIn) (rIn := rIn)
      (inBounds_of_mem_operationList hInv.blockIn (hInv.ops ▸ ho))
  exact ⟨doneT, C,
    { hInv with
      blockIn := by grind [hInv.blockIn]
      ops := (congrArg Array.toList
        (BlockPtr.operationList_rewriter_replaceUse ctx.wellFormed rfl)).trans hInv.ops
      spilled := hInv.spilled.of_kept fun o ho => (hStep o (List.mem_append_left _ ho)).mono
        fun _ _ h => by grind [hInv.ops ▸ nodup_operationList hInv.blockIn]
      mono := fun o h => by grind [hInv.mono o h]
      -- The operand that is replaced is still the original one: it has a copy, so it is no copy.
      kept := fun o ho => (hInv.kept o ho).trans (hStep o (List.mem_append_right _ ho))
        fun j hj x ⟨hEq, hx, hv⟩ => by
          grind [(hInv.kept o ho).operands j hj, hInv.copy, hInv.availIn]
      copy := fun y w hyw => by grind [hInv.copy y w hyw] }, hB⟩

/-- Once the pass is done with `op`, the results of `op` are available. -/
theorem Inv'.advance (h : Inv' ctx₀ block done (op :: rest) A ctx st) :
    Inv' ctx₀ block (done ++ [op]) rest (fun w => A w ∨ w ∈ op.getResults! ctx₀.raw) ctx st := by
  obtain ⟨doneT, C, hInv, hB⟩ := h
  have hNodup₀ := List.nodup_append.mp (hInv.ops₀ ▸ nodup_operationList hInv.blockIn₀)
  exact ⟨doneT ++ [op], C,
    { hInv with
      ops₀ := by simp [hInv.ops₀]
      ops := by simp [hInv.ops]
      spilled := hInv.spilled.append
        (.keep (hInv.kept op (by simp)) (hInv.restNew op (by simp)) .nil)
      kept := fun o ho => hInv.kept o (by simp [ho])
      copy := fun y w hyw => (hInv.copy y w hyw).imp id (.imp id .inl)
      availIn := fun w hw => hw.elim (hInv.availIn w) OperationPtr.inBounds_of_mem_getResults!
      restNew := by
        grind [hInv.restNew, OperationPtr.getResults!.mem_iff_exists_index,
          OperationPtr.getResult_def] },
    fun w hw => .inl (hB.loaded w hw), hB.slots, hB.current⟩

end RegisterSpilling

end Veir
