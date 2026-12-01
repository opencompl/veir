module

public import Veir.Interpreter.Refinement.Basic
public import Veir.Verifier
public import Veir.Dialects.RISCV_RegAlloc.OpInfo
import Veir.Interpreter.Lemmas
import Veir.Dialects.Monotonicity
import all Veir.Dialects.RISCV_RegAlloc.OpInfo
import all Veir.Interpreter.Refinement.Basic
import all Veir.Interpreter.CTreeInterpreter

public section

namespace Veir

open _root_.CTree (Sim)

/-!
# Register spilling: any block of the right shape is a refinement

The spilling pass only does three things to a block: it inserts `riscv_regalloc.spill`
operations, it inserts `riscv_regalloc.reload` operations, and it redirects operands of the
original operations to reloaded copies. This file describes that shape as a relation between the
original and the new list of operations (`Spilled`), and proves that the new list simulates the
original one in the CTree interpreter (`Spilled.sim`).

A spill or a reload copies its operand, so every original operation runs the same tree on
operands that refine the original ones. The simulation then follows from the monotonicity of the
operation (`OpCode.interpretCTree_monotone_of_opCode`), which is assumed for every opcode that
has no proof of it yet.
-/

/-! ## Interpreting a list of operations

The trees of `CTree.interpretOp` have effects that mention the context, so `Sim` cannot compare
them across two contexts. The two functions below leave out the region calls: their trees are
`FunctionTree`s for every context.
-/

/-- Interpret one operation: read its operands, run its tree, and store its results. -/
def CTree.interpretOpF {ctx : WfIRContext OpCode} (op : OperationPtr)
    (state : InterpreterState ctx) (opIn : op.InBounds ctx.raw := by grind) :
    FunctionTree (InterpreterState ctx × Option ControlFlowAction) := do
  let some operands := state.variables.getOperandValues op | fail
  let (results, mem, action) ← op.interpretCTree opIn operands state.memory
  let some variables := state.variables.setResultValues? op results opIn | fail
  return (⟨variables, mem⟩, action)

/-- Interpret a list of operations, stopping at the first terminator. -/
def CTree.interpretOpListF {ctx : WfIRContext OpCode} (ops : List OperationPtr)
    (state : InterpreterState ctx) (opsIn : ∀ op ∈ ops, op.InBounds ctx.raw := by grind) :
    FunctionTree (InterpreterState ctx × Option ControlFlowAction) :=
  match ops with
  | [] => return (state, none)
  | op :: ops => do
    let (state, action) ← CTree.interpretOpF op state
    match action with
    | none => CTree.interpretOpListF ops state
    | some cf => return (state, some cf)

/-! ## The shape of a spilled block -/

/--
`c` is a spill or a reload of the value `x` in `ctx`. Both operations return their operand, so
the result of `c` is a copy of `x`.
-/
structure IsCopyOf (ctx : WfIRContext OpCode) (c : OperationPtr) (x : ValuePtr) : Prop where
  inBounds : c.InBounds ctx.raw
  opType : ∃ k, c.getOpType! ctx.raw = .riscv_regalloc k
  numOperands : c.getNumOperands! ctx.raw = 1
  operand : c.getOperand! ctx.raw 0 = x

/--
`op` is in both contexts and looks the same in `ctx'` as in `ctx`, except that an operand may
have been replaced by a copy of it. `C x v` reads "`x` is a copy of `v`".
-/
structure Kept (ctx ctx' : WfIRContext OpCode) (C : ValuePtr → ValuePtr → Prop)
    (op : OperationPtr) : Prop where
  inBounds : op.InBounds ctx.raw
  inBounds' : op.InBounds ctx'.raw
  opType : op.getOpType! ctx'.raw = op.getOpType! ctx.raw
  props : ∀ code : OpCode, op.getProperties! ctx'.raw code = op.getProperties! ctx.raw code
  resultTypes : op.getResultTypes! ctx'.raw = op.getResultTypes! ctx.raw
  successors : op.getSuccessors! ctx'.raw = op.getSuccessors! ctx.raw
  regions : op.getRegions! ctx'.raw = op.getRegions! ctx.raw
  numOperands : op.getNumOperands! ctx'.raw = op.getNumOperands! ctx.raw
  operands : ∀ i, i < op.getNumOperands! ctx.raw →
    op.getOperand! ctx'.raw i = op.getOperand! ctx.raw i ∨
    C (op.getOperand! ctx'.raw i) (op.getOperand! ctx.raw i)

/--
`Spilled ctx ctx' C A src tgt C₁ A₁` relates the operations `src` of the original block (in
`ctx`) to the operations `tgt` of the spilled block (in `ctx'`).

It is read from left to right, and carries two pieces of bookkeeping:
* `C x v`: the value `x` of the new block is a copy of the original value `v`;
* `A v`: the original value `v` has been defined by this point.

`C` and `A` describe the start of the lists, `C₁` and `A₁` their end.

* `keep`: the next original operation is still there. Its operands are the original ones or
  copies of them, and its results were not available before.
* `copy`: the new block has an extra spill or reload `c` of `x`, where `x` is an available
  original value `v` or a copy of one. The result of `c` becomes a further copy of `v`.
-/
inductive Spilled (ctx ctx' : WfIRContext OpCode) :
    (ValuePtr → ValuePtr → Prop) → (ValuePtr → Prop) →
    List OperationPtr → List OperationPtr →
    (ValuePtr → ValuePtr → Prop) → (ValuePtr → Prop) → Prop where
  | nil : Spilled ctx ctx' C A [] [] C A
  | keep : Kept ctx ctx' C op → (∀ r, r ∈ op.getResults! ctx.raw → ¬ A r) →
      Spilled ctx ctx' C (fun w => A w ∨ w ∈ op.getResults! ctx.raw) src tgt C₁ A₁ →
      Spilled ctx ctx' C A (op :: src) (op :: tgt) C₁ A₁
  | copy : IsCopyOf ctx' c x → ¬ c.InBounds ctx.raw →
      (∀ y w : ValuePtr, C y w → y ≠ c.getResult 0) → A v → (x = v ∨ C x v) →
      Spilled ctx ctx' (fun y w => C y w ∨ (y = c.getResult 0 ∧ w = v)) A src tgt C₁ A₁ →
      Spilled ctx ctx' C A src (c :: tgt) C₁ A₁

variable {ctx ctx' ctx₁ ctx₂ : WfIRContext OpCode} {root op c : OperationPtr} {x v : ValuePtr}
  {C C₁ C₂ D : ValuePtr → ValuePtr → Prop} {A A₁ A₂ : ValuePtr → Prop}
  {src tgt src' tgt' : List OperationPtr} {mapping : ValueMapping ctx ctx'}
  {state : InterpreterState ctx} {state' : InterpreterState ctx'}

/-! ## Spills and reloads are copies -/

/-- A spill or a reload that does not fail returns its operand. -/
theorem interpretOp'_regalloc {opType : OpCode} {properties : propertiesOf opType}
    (hOpType : ∃ k, opType = .riscv_regalloc k)
    (h : (interpretOp' opType properties resultTypes operands blockOperands mem).isFail = false) :
    interpretOp' opType properties resultTypes operands blockOperands mem =
        .ok (operands, mem, none) ∧
      CTree.interpretOp' opType properties resultTypes operands blockOperands mem regions =
        pure (operands, mem, none) := by
  obtain ⟨k, rfl⟩ := hOpType
  obtain ⟨list⟩ := operands
  cases k <;> simp only [CTree.interpretOp', interpretOp', Riscv_RegAlloc.interpretOp'] at h ⊢ <;>
    split at h <;> simp_all [liftM, monadLift, MonadLift.monadLift, Interp.isFail]

/--
Running a verified spill or reload whose operand is defined returns. It gives its result the
value of its operand and changes nothing else.
-/
theorem IsCopyOf.interpretOpF_eq (hVerif : ctx.Verified root) (hc : IsCopyOf ctx c x)
    (hx : state.variables.getVar? x = some xv) :
    ∃ state', CTree.interpretOpF c state hc.inBounds = pure (state', none) ∧
      state'.memory = state.memory ∧ state'.variables.getVar? (c.getResult 0) = some xv ∧
      ∀ y : ValuePtr, y ≠ c.getResult 0 →
        state'.variables.getVar? y = state.variables.getVar? y := by
  obtain ⟨cIn, hType, hNum, rfl⟩ := hc
  have hOps : state.variables.getOperandValues c = some #[xv] := by
    grind [VariableState.getOperandValues_eq_some_iff]
  have hConf := VariableState.getOperandValues_conforms hOps
  have cVerif : c.Verified ctx cIn := by grind
  obtain ⟨hRun, hTree⟩ := interpretOp'_regalloc (regions := c.getRegions! ctx.raw) hType
    (interpretOp'_ne_fail cVerif hConf state.memory)
  obtain ⟨vars', hSet⟩ := (VariableState.setResultValues?_isSome_iff_conforms state.variables
    cIn).mp (interpretOp'_results_conform cVerif hConf hRun)
  have hnum : c.getNumResults! ctx.raw = 1 := by grind
  exact ⟨⟨vars', state.memory⟩,
    by simp [CTree.interpretOpF, hOps, OperationPtr.interpretCTree_def!, hTree, hSet], rfl,
    by simpa using VariableState.getVar?_getResult_of_setResultValues? (i := 0) (by omega) hSet,
    fun y hy => VariableState.getVar?_setResultValues?_of_notMem_getResults!
      (by grind [OperationPtr.getResults!.mem_iff_exists_index]) hSet⟩

/-! ## Kept operations -/

theorem Kept.refl (opIn : op.InBounds ctx.raw) : Kept ctx ctx C op :=
  ⟨opIn, opIn, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => .inl rfl⟩

theorem Kept.mono (h : Kept ctx ctx' C op) (hSub : ∀ x v, C x v → C₁ x v) : Kept ctx ctx' C₁ op :=
  { h with operands := fun i hi => (h.operands i hi).imp id (hSub _ _) }

/-- A kept operation that is kept again is kept, if its new copies are copies of the originals. -/
theorem Kept.trans (h₁ : Kept ctx ctx₁ C op) (h₂ : Kept ctx₁ ctx₂ D op)
    (hD : ∀ i, i < op.getNumOperands! ctx.raw → ∀ x, D x (op.getOperand! ctx₁.raw i) →
      C x (op.getOperand! ctx.raw i)) : Kept ctx ctx₂ C op := by
  cases h₁; cases h₂; constructor <;> grind

/-- A kept operation has the same results in both contexts. -/
theorem Kept.getResults!_eq (hKept : Kept ctx ctx' C op) :
    op.getResults! ctx'.raw = op.getResults! ctx.raw := by
  have := congrArg Array.size hKept.resultTypes
  apply Array.ext <;> grind [OperationPtr.getResults!.size_eq_getNumResults!]

theorem IsCopyOf.of_kept (hc : IsCopyOf ctx₁ c x) (h : Kept ctx₁ ctx₂ (fun _ _ => False) c) :
    IsCopyOf ctx₂ c x := by
  cases hc; cases h; constructor <;> grind

/-- A kept operation has the same tree in both contexts. -/
theorem Kept.interpretCTree_eq {values : Array RuntimeValue} {mem : MemoryState}
    (hKept : Kept ctx ctx' C op) :
    op.interpretCTree hKept.inBounds' values mem = op.interpretCTree hKept.inBounds values mem := by
  grind [OperationPtr.interpretCTree_def!, cases Kept]

/-! ## Spilled blocks are refinements -/

/--
The states of the two runs are related: the new memory refines the original one, and the
bookkeeping of `Spilled` is true and consistent.
* `values`: an original value, and every copy of it, holds a value that refines the original.
* `defined`: every available value is defined.
* `fresh`, `availIn`: copies are new values whose originals are available, and available values
  are original values.
-/
structure Related (C : ValuePtr → ValuePtr → Prop) (A : ValuePtr → Prop)
    (state : InterpreterState ctx) (state' : InterpreterState ctx') : Prop where
  memory : state.memory ⊒ state'.memory
  values : ∀ x v, x = v ∨ C x v → v.InBounds ctx.raw → ∀ sv,
    state.variables.getVar? v = some sv → ∃ tv, state'.variables.getVar? x = some tv ∧ sv ⊒ tv
  defined : ∀ v, A v → (state.variables.getVar? v).isSome
  fresh : ∀ x v, C x v → ¬ x.InBounds ctx.raw ∧ A v
  availIn : ∀ v, A v → v.InBounds ctx.raw

/-- Related states are in the refinement relation of the interpreter. -/
theorem Related.isRefinedBy (h : Related C A state state')
    (hmapping : ∀ value, (mapping value).val = value.val) : state.isRefinedBy state' mapping :=
  ⟨h.memory, fun v vIn sv hsv => by simpa [hmapping] using h.values v v (.inl rfl) vIn sv hsv⟩

/--
The step for a kept operation: if the two states are related, running `op` in the new context
simulates running it in the original context. The states they return are related again, with the
results of `op` available.
-/
theorem Kept.sim_interpretOpF (hVerif : ctx.Verified root) (hKept : Kept ctx ctx' C op)
    (hNew : ∀ r, r ∈ op.getResults! ctx.raw → ¬ A r) (hRel : Related C A state state') :
    Sim (fun r' r => Related C (fun w => A w ∨ w ∈ op.getResults! ctx.raw) r.1 r'.1 ∧
        ControlFlowAction.optionIsRefinedBy r.2 r'.2)
      (CTree.interpretOpF op state' hKept.inBounds')
      (CTree.interpretOpF op state hKept.inBounds) := by
  have hNum := hKept.numOperands
  have opIn := hKept.inBounds
  obtain ⟨hMem, hValues, hDefined, hFresh, hAvailIn⟩ := hRel
  simp only [CTree.interpretOpF]
  -- If the original operation cannot read its operands, it fails, and anything simulates it.
  rcases hSrcOps : state.variables.getOperandValues op with _ | operands
  · exact sim_fail _ _
  -- The operands of the new operation are defined, and refine the original ones.
  obtain ⟨hSize, hGet⟩ := VariableState.getOperandValues_eq_some_iff.mp hSrcOps
  have hEach := fun i hi => hValues _ _ (hKept.operands i hi) (by grind) _ (hGet i hi)
  obtain ⟨operands', hTgtOps⟩ : ∃ r, state'.variables.getOperandValues op = some r :=
    Array.exists_mapM_option_eq_some_iff.mpr (by grind)
  obtain ⟨hSize', hGet'⟩ := VariableState.getOperandValues_eq_some_iff.mp hTgtOps
  simp only [hTgtOps, hKept.interpretCTree_eq]
  -- Both operations run the same tree, which is monotone.
  refine Sim.bind _ _ _ _ (OpCode.interpretCTree_monotone_of_opCode _ ctx op opIn rfl
    (by grind) operands operands' state.memory state'.memory
    (VariableState.getOperandValues_conforms hSrcOps) ⟨by omega, by grind⟩ hMem) ?_
  rintro ⟨res', mem', act'⟩ ⟨res, mem, act⟩ ⟨⟨hRes, hMem', hAct⟩, hConf⟩
  rcases hSet : state.variables.setResultValues? op res opIn with _ | vars₂
  · exact sim_fail _ _
  -- The new operation can store its results: they have the types of the original results.
  obtain ⟨vars₂', hSet'⟩ := (VariableState.setResultValues?_isSome_iff_conforms
    state'.variables hKept.inBounds').mp (hKept.resultTypes ▸ hConf)
  simp only [hSet', Sim.pure]
  -- Values that are not results of `op` are unchanged on both sides, and its results are new.
  refine ⟨⟨hMem', fun x v hxv vIn sv hsv => ?_, ?_, ?_, ?_⟩, hAct⟩ <;>
    grind [RuntimeValue.arrayIsRefinedBy, OperationPtr.getResults!.mem_iff_exists_index]

/--
A block of the shape `Spilled` refines the original block: started in related states,
interpreting the new operations simulates interpreting the original ones.
-/
theorem Spilled.sim (hVerif : ctx.Verified root) (hVerif' : ctx'.Verified root)
    (h : Spilled ctx ctx' C A src tgt C₁ A₁)
    (srcIn : ∀ op ∈ src, op.InBounds ctx.raw) (tgtIn : ∀ op ∈ tgt, op.InBounds ctx'.raw)
    (hmapping : ∀ value, (mapping value).val = value.val) (hRel : Related C A state state') :
    Sim (fun r' r => r.1.isRefinedBy r'.1 mapping ∧ ControlFlowAction.optionIsRefinedBy r.2 r'.2)
      (CTree.interpretOpListF tgt state' tgtIn) (CTree.interpretOpListF src state srcIn) := by
  induction h generalizing state state' with
  | nil => simpa [CTree.interpretOpListF, ControlFlowAction.optionIsRefinedBy] using
      hRel.isRefinedBy hmapping
  | @keep C op A src tgt C₁ A₁ hKept hNew _ ih =>
    simp only [CTree.interpretOpListF]
    refine Sim.bind _ _ _ _ (hKept.sim_interpretOpF hVerif hNew hRel) ?_
    rintro ⟨s', act'⟩ ⟨s, act⟩ ⟨hRel₂, hAct⟩
    -- Both runs stop at a terminator, or both go on.
    cases act <;> cases act' <;> simp only [ControlFlowAction.optionIsRefinedBy] at hAct
    · exact ih _ _ hRel₂
    · simpa using ⟨hRel₂.isRefinedBy hmapping, hAct⟩
  | @copy c x C A v src tgt C₁ A₁ hc hFreshOp hNoClash hAv hOrig _ ih =>
    -- The operand of the copy is defined, so the copy runs and adds one value to the new state.
    obtain ⟨hMem, hValues, hDefined, hFresh, hAvailIn⟩ := hRel
    obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (hDefined v hAv)
    obtain ⟨tv, htv, hRef⟩ := hValues x v hOrig (hAvailIn v hAv) sv hsv
    obtain ⟨state'', hInterp, hMem', hRes, hOther⟩ := hc.interpretOpF_eq hVerif' htv
    simp only [CTree.interpretOpListF, hInterp, pure_bind]
    refine ih _ _ ⟨hMem' ▸ hMem, fun y w hyw wIn sw hsw => ?_, hDefined, ?_, hAvailIn⟩ <;> grind

/-! ## Building the relation step by step

The pass builds the new block from front to back, and it changes the context at every step. The
lemmas below let a proof follow it: `append` extends the relation at the end, and `of_kept`
moves it to a later context that left the operations seen so far alone.
-/

/-- Two related stretches of the blocks, one after the other, are related. -/
theorem Spilled.append (h₁ : Spilled ctx ctx' C A src tgt C₁ A₁)
    (h₂ : Spilled ctx ctx' C₁ A₁ src' tgt' C₂ A₂) :
    Spilled ctx ctx' C A (src ++ src') (tgt ++ tgt') C₂ A₂ := by
  induction h₁ with
  | nil => exact h₂
  | keep hKept hNew _ ih => exact .keep hKept hNew (ih h₂)
  | copy hc hFreshOp hNoClash hAv hOrig _ ih => exact .copy hc hFreshOp hNoClash hAv hOrig (ih h₂)

/-- The relation survives a change of the new context that leaves the new operations alone. -/
theorem Spilled.of_kept (h : Spilled ctx ctx₁ C A src tgt C₁ A₁)
    (hSame : ∀ op ∈ tgt, Kept ctx₁ ctx₂ (fun _ _ => False) op) :
    Spilled ctx ctx₂ C A src tgt C₁ A₁ := by
  induction h with
  | nil => exact .nil
  | keep hKept hNew _ ih =>
    exact .keep (hKept.trans (hSame _ (by simp)) (by simp)) hNew (ih (by grind))
  | copy hc hFreshOp hNoClash hAv hOrig _ ih =>
    exact .copy (hc.of_kept (hSame _ (by simp))) hFreshOp hNoClash hAv hOrig (ih (by grind))

end Veir
