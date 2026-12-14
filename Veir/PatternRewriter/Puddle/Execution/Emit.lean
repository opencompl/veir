module

import all Veir.Rewriter.WfRewriter.Basic
import Veir.Rewriter.WellFormed
import all Veir.Rewriter.Basic
import all Veir.IR.Mutators
import all Veir.IR.Basic
import all Veir.IR.OpCode
import Veir.GlobalOpInfo
import all Veir.Rewriter.LinkedList.Basic
import all Std.Data.HashMap.Basic
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.AssocList.Basic
import Std.Data.HashMap.Lemmas

/-! # Single-result creation for scoped rewrites

Initialize the result and first operand together. Write each operand with its
final use-list links, then update the value and its former first user. Reading
the current head for every operand also handles repeated uses of one value.
`createOne_eq` proves equality with ordinary creation, including the exact IR
storage and allocation failure. The shared rewriter is unchanged.
-/

open Std Std.DHashMap.Internal

namespace Veir.Puddle.Scoped.Single

-- The context stores operations in a HashMap. We need equality of the maps
-- themselves, stronger than extensional equivalence. Isolate the dependency
-- on Std internals here. Replacing a present key preserves the bucket layout.
private theorem replaced {α : Type} {β : α → Type} [BEq α] [LawfulBEq α]
    (l : AssocList α β) (a : α) (b c : β a) :
    (l.replace a b).replace a c = l.replace a c := by
  induction l with
  | nil => rfl
  | cons k v l ih =>
    by_cases h : k = a <;> simp [AssocList.replace, beq_iff_eq, h, ih]

private theorem present {α : Type} {β : α → Type} [BEq α] [Hashable α]
    (m : Raw₀ α β) (a : α) (b : β a) (h : m.contains a = true) :
    m.insert a b =
      let i := mkIdx m.1.buckets.size m.2 (hash a)
      let buckets := m.1.buckets.uset i.val (m.1.buckets[i.val].replace a b) i.property
      ⟨⟨m.1.size, buckets⟩, by simp [buckets]; exact m.2⟩ := by
  simp only [Raw₀.contains] at h
  simp only [Raw₀.insert, h, ↓reduceIte]
  simp

private theorem raw {α : Type} {β : α → Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Raw₀ α β) (a : α) (b c : β a) (h : m.contains a = true)
    (h2 : (m.insert a b).contains a = true) :
    (m.insert a b).insert a c = m.insert a c := by
  rw [present _ _ _ h2, present _ _ _ h, present _ _ _ h]
  simp [mkIdx, replaced]

private theorem overwrite {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : HashMap α β) (a : α) (b c : β) (h : a ∈ m) :
    (m.insert a b).insert a c = m.insert a c := by
  have he := raw (β := fun _ => β) ⟨m.inner.1, m.inner.2.size_buckets_pos⟩ a b c h
    (show a ∈ m.insert a b by simp)
  simp only [HashMap.insert, DHashMap.insert]
  congr 2
  exact congrArg Subtype.val he

private abbrev Raw := IRContext OpCode
private abbrev Wf := WfIRContext OpCode

@[inline] private def link (ctx : Raw) (o : OperationPtr) (data : Veir.Operation OpCode)
    (v : ValuePtr) (tail : Option OpOperandPtr) : Raw :=
  let arg := { value := v, owner := o, back := .valueFirstUse v, nextUse := tail : OpOperand }
  let i := OpOperandPtr.mk o data.operands.size
  let ctx := o.set ctx { data with operands := data.operands.push arg }
  let ctx := v.setFirstUse! ctx i
  match tail with
  | none => ctx
  | some use => use.setBack! ctx (.operandNextUse i)

@[inline] private def append (ctx : Raw) (o : OperationPtr) (v : ValuePtr)
    (ho : o.InBounds ctx) (hv : v.InBounds ctx) : Raw :=
  link ctx o (o.get ctx ho) v (v.getFirstUse ctx hv)

private theorem append_eq (ctx : Raw) (o : OperationPtr) (v : ValuePtr) (ho : o.InBounds ctx)
    (hv : v.InBounds ctx) (hw : ctx.FieldsInBounds) :
    append ctx o v ho hv = Rewriter.pushOperand ctx o v ho hv hw := by
  let arg := { value := v, owner := o, back := .valueFirstUse v, nextUse := none : OpOperand }
  let i := o.nextOperand ctx ho
  let added := o.pushOperand ctx arg ho
  have hval : i.getValue! added = v := by
    simp [added, i, arg, OperationPtr.pushOperand, OperationPtr.setOperands, OperationPtr.set,
      OperationPtr.nextOperand, OperationPtr.getNumOperands, OperationPtr.get, OpOperandPtr.getValue!,
      OpOperandPtr.get!, OperationPtr.get!]
  have get : o.get! added =
      {o.get ctx ho with operands := (o.get ctx ho).operands.push arg} := by
    simp [added, OperationPtr.pushOperand, OperationPtr.setOperands, OperationPtr.set,
      OperationPtr.get!]
  have read : i.get! added = arg := by
    simp [OpOperandPtr.get!, i, OperationPtr.nextOperand, OperationPtr.getNumOperands, get]
  have set (new : OpOperand) : i.set! added new = o.pushOperand ctx new ho := by
    unfold OpOperandPtr.set!
    simp only [i, OperationPtr.nextOperand, OperationPtr.getNumOperands]
    rw [get]
    simp [added, OperationPtr.pushOperand, OperationPtr.setOperands, OperationPtr.set,
      overwrite _ o _ _ ho, Array.setIfInBounds, Array.set_push]
  have hback : i.setBack! added (.valueFirstUse v) = added := by
    unfold OpOperandPtr.setBack!
    rw [read, set]
  have hfirst : v.getFirstUse! added = v.getFirstUse ctx hv := by
    unfold added
    grind
  have hnext : i.setNextUse! added (v.getFirstUse ctx hv) =
      o.pushOperand ctx {arg with nextUse := v.getFirstUse ctx hv} ho := by
    unfold OpOperandPtr.setNextUse!
    rw [read, set]
  simp only [Rewriter.pushOperand, ← OpOperandPtr.insertIntoCurrent!_eq_insertIntoCurrent]
  change _ = OpOperandPtr.insertIntoCurrent! added i
  unfold OpOperandPtr.insertIntoCurrent!
  dsimp only
  rw [hval, hback, hfirst, hnext]
  rfl

private def init (ctx : Raw) (o : OperationPtr) (ho : o.InBounds ctx)
    (xs : Array ValuePtr) (hx : ∀ x ∈ xs, x.InBounds ctx) (hw : ctx.FieldsInBounds)
    (n : Nat := xs.size) (hn : n ≤ xs.size := by grind) : Raw :=
  match h : n with
  | 0 => ctx
  | k+1 =>
    let v := xs[xs.size - n]'(by grind)
    have ok := append_eq ctx o v ho (by grind) hw
    let next := append ctx o v ho (by grind)
    init next o (by grind) xs (by grind) (by grind) k (by grind)

private theorem init_eq (ctx : Raw) (o : OperationPtr) (ho : o.InBounds ctx)
    (xs : Array ValuePtr) (hx : ∀ x ∈ xs, x.InBounds ctx) (hw : ctx.FieldsInBounds)
    (n : Nat) (hn : n ≤ xs.size) :
    init ctx o ho xs hx hw n hn = Rewriter.initOpOperands ctx o ho xs hx hw n (by grind) := by
  induction n generalizing ctx with
  | zero => simp [init, Rewriter.initOpOperands]
  | succ k ih =>
    rw [init, Rewriter.initOpOperands]
    simp only [ih]
    grind [append_eq]

private def first (ctx : Raw) (o : OperationPtr) (ty : TypeAttr) (v : ValuePtr)
    (ho : o.InBounds ctx) (hv : v.InBounds ctx) : Raw :=
  let data := o.get ctx ho
  let result : OpResult := {type := ty, firstUse := none, index := data.results.size, owner := o}
  link ctx o {data with results := data.results.push result} v (v.getFirstUse ctx hv)

private theorem first_eq (ctx : Raw) (o : OperationPtr) (ty : TypeAttr) (v : ValuePtr)
    (ho : o.InBounds ctx) (hv : v.InBounds ctx) (hw : ctx.FieldsInBounds) :
    first ctx o ty v ho hv =
      Rewriter.pushOperand (Rewriter.pushResult ctx o ty ho) o v (by grind) (by grind) (by grind) := by
  let data := o.get ctx ho
  let result : OpResult := {type := ty, firstUse := none, index := data.results.size, owner := o}
  let updated := {data with results := data.results.push result}
  let after := Rewriter.pushResult ctx o ty ho
  have hs : after = o.set ctx updated := by
    simp [after, Rewriter.pushResult, OperationPtr.pushResult, OperationPtr.setResults, updated,
      result, data, OperationPtr.getNumResults!, OperationPtr.get!_eq_get ho]
  have hg : o.get after (by unfold after; grind) = updated := by
    rw [← OperationPtr.get!_eq_get, hs]
    simp [OperationPtr.get!, OperationPtr.set]
  have hv' : v.getFirstUse after (by unfold after; grind) = v.getFirstUse ctx hv := by
    unfold after Rewriter.pushResult
    grind
  rw [← append_eq]
  change link ctx o updated v _ = link after o (o.get after _) v (v.getFirstUse after _)
  rw [hg, hv', hs]
  simp [link, OperationPtr.set, overwrite _ o _ _ ho]

private def initResultsAndOperands (ctx : Raw) (o : OperationPtr) (ty : TypeAttr) (xs : Array ValuePtr)
    (ho : o.InBounds ctx) (hx : ∀ x ∈ xs, x.InBounds ctx) (hw : ctx.FieldsInBounds) : Raw :=
  if h : 0 < xs.size then
    have ok := first_eq ctx o ty xs[0] ho (by grind) hw
    let start := first ctx o ty xs[0] ho (by grind)
    init start o (by grind) xs (by grind) (by grind) (xs.size - 1)
  else Rewriter.pushResult ctx o ty ho

private theorem initResultsAndOperands_eq (ctx : Raw) (o : OperationPtr) (ty : TypeAttr) (xs : Array ValuePtr)
    (ho : o.InBounds ctx) (hx : ∀ x ∈ xs, x.InBounds ctx) (hw : ctx.FieldsInBounds) :
    initResultsAndOperands ctx o ty xs ho hx hw =
      Rewriter.initOpOperands (Rewriter.pushResult ctx o ty ho) o (by grind) xs (by grind) (by grind) := by
  rw [initResultsAndOperands, Rewriter.initOpOperands.eq_def]
  simp only [init_eq]
  split <;> split <;> grind [first_eq]

private def alloc (ctx : Raw) (c : OpCode) (ty : TypeAttr) (xs : Array ValuePtr)
    (p : propertiesOf c) (hx : ∀ x ∈ xs, x.InBounds ctx) (hw : ctx.FieldsInBounds) :
    Option (Raw × OperationPtr) :=
  rlet hn : (fresh, o) ← Rewriter.createEmptyOp ctx c p
  let ready := initResultsAndOperands fresh o ty xs (by grind) (by grind) (by grind)
  some (ready, o)

private theorem alloc_eq (ctx : Raw) (c : OpCode) (ty : TypeAttr) (xs : Array ValuePtr)
    (p : propertiesOf c) (hx : ∀ x ∈ xs, x.InBounds ctx) (hw : ctx.FieldsInBounds) :
    alloc ctx c ty xs p hx hw =
      Rewriter.createOp ctx c #[ty] xs #[] #[] p none hx (hx := hw) := by
  unfold alloc Rewriter.createOp
  simp only [initResultsAndOperands_eq, Rewriter.initBlockOperands, Array.size_empty]
  split <;> split <;> try grind
  split <;> grind [Rewriter.initOpResults, Rewriter.initOpRegions]

def createOne (ctx : Wf) (c : OpCode) (ty : TypeAttr) (xs : Array ValuePtr)
    (p : propertiesOf c) (hx : ∀ x ∈ xs, x.InBounds ctx.raw) :
    Option (Wf × OperationPtr) := do
  rlet hn : (raw, o) ← alloc ctx.raw c ty xs p hx (by grind)
  return (⟨raw, by rw [alloc_eq] at hn; grind [Rewriter.createOp_WellFormed]⟩, o)

theorem createOne_eq (ctx : Wf) (c : OpCode) (ty : TypeAttr) (xs : Array ValuePtr)
    (p : propertiesOf c) (hx : ∀ x ∈ xs, x.InBounds ctx.raw) :
    createOne ctx c ty xs p hx = WfRewriter.createOp ctx c #[ty] xs #[] #[] p none hx := by
  unfold createOne WfRewriter.createOp
  split <;> split <;> grind [alloc_eq]

end Veir.Puddle.Scoped.Single
