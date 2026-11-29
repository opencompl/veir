module

public import Veir.Interpreter.Refinement.Monotonicity
public import Veir.Dialects.RISCV_RegAlloc.OpInfo
import Veir.Interpreter.Lemmas
import Veir.Dialects.Monotonicity
import all Veir.Dialects.RISCV_RegAlloc.OpInfo
import all Veir.Interpreter.Refinement.Basic

public section

namespace Veir

/-!
# Register spilling: any block of the right shape is a refinement

The spilling pass only does three things to a block: it inserts `riscv_regalloc.spill`
operations, it inserts `riscv_regalloc.reload` operations, and it redirects operands of the
original operations to reloaded copies. This file describes that shape as a relation between the
original and the new list of operations (`Spilled`), and proves that it implies refinement of the
interpreter (`Spilled.interpretOpList_isRefinedBy`).

Nothing here mentions the pass itself: which values get spilled, and when, does not matter.
-/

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
  numResults : op.getNumResults! ctx'.raw = op.getNumResults! ctx.raw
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
  {src tgt src' tgt' : List OperationPtr}

/-! ## Spills and reloads are copies -/

/-- A spill or a reload that does not fail was given one register value, and returns it. -/
theorem interpretOp'_regalloc_of_not_fail {opType : OpCode} {properties : propertiesOf opType}
    (hOpType : ∃ k, opType = .riscv_regalloc k)
    (h : (interpretOp' opType properties resultTypes operands blockOperands mem).isFail = false) :
    ∃ value, operands = #[.reg value] ∧
      interpretOp' opType properties resultTypes operands blockOperands mem =
        .ok (#[.reg value], mem, none) := by
  obtain ⟨k, rfl⟩ := hOpType
  obtain ⟨list⟩ := operands
  cases k <;>
  · simp only [interpretOp', Riscv_RegAlloc.interpretOp'] at h ⊢
    split at h <;> simp_all [liftM, monadLift, MonadLift.monadLift, Interp.isFail]

/--
Running a verified spill or reload whose operand is defined succeeds. It gives its result the
value of its operand and changes nothing else.
-/
theorem IsCopyOf.interpretOp_eq_ok (hVerif : ctx.Verified root) (hc : IsCopyOf ctx c x)
    {state : InterpreterState ctx} (hx : state.variables.getVar? x = some xv) :
    ∃ state', interpretOp c state hc.inBounds = .ok (state', none) ∧
      state'.memory = state.memory ∧ state'.variables.getVar? (c.getResult 0) = some xv ∧
      ∀ y : ValuePtr, y ≠ c.getResult 0 →
        state'.variables.getVar? y = state.variables.getVar? y := by
  have cIn := hc.inBounds
  have hNum := hc.numOperands
  have hOps : state.variables.getOperandValues c = some #[xv] :=
    VariableState.getOperandValues_eq_some_iff.mpr ⟨hNum, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa [hc.operand] using hx⟩
  have hConf := VariableState.getOperandValues_conforms hOps
  have cVerif : c.Verified ctx cIn := by grind
  obtain ⟨value, hval, hres⟩ := interpretOp'_regalloc_of_not_fail hc.opType
    (interpretOp'_ne_fail cVerif hConf state.memory)
  obtain ⟨state', hInterp, hMem, hSet⟩ := interpretOp_forward (inBounds := cIn) hOps hres
    (interpretOp'_results_conform cVerif hConf hres)
  have hnum : c.getNumResults! ctx.raw = 1 := by grind
  refine ⟨state', hInterp, hMem, ?_, fun y hy => ?_⟩
  · have := VariableState.getVar?_getResult_of_setResultValues? (i := 0) (by omega) hSet
    simp only [Array.mk.injEq, List.cons.injEq, and_true] at hval
    simpa [hval] using this
  · apply VariableState.getVar?_setResultValues?_of_notMem_getResults! _ hSet
    simp only [OperationPtr.getResults!.mem_iff_exists_index]
    grind

/-! ## Facts about one interpreter step -/

/-- An operation that runs successfully leaves every value that is not one of its results alone. -/
theorem interpretOp_ok_getVar?_of_notMem_getResults! {opIn : op.InBounds ctx.raw}
    {state state₂ : InterpreterState ctx} (h : interpretOp op state opIn = .ok (state₂, action))
    (hNotMem : value ∉ op.getResults! ctx.raw) :
    state₂.variables.getVar? value = state.variables.getVar? value := by
  obtain ⟨_, _, _, _, _, _, hSet, rfl⟩ := interpretOp_some_iff.mp h
  exact VariableState.getVar?_setResultValues?_of_notMem_getResults! hNotMem hSet

/-- An operation that runs successfully defines all of its results. -/
theorem interpretOp_ok_getVar?_isSome_of_mem_getResults! {opIn : op.InBounds ctx.raw}
    {state state₂ : InterpreterState ctx} (h : interpretOp op state opIn = .ok (state₂, action))
    (hMem : value ∈ op.getResults! ctx.raw) : (state₂.variables.getVar? value).isSome := by
  obtain ⟨_, _, _, _, _, _, hSet, rfl⟩ := interpretOp_some_iff.mp h
  obtain ⟨index, hIndex, rfl⟩ := OperationPtr.getResults!.mem_iff_exists_index.mp hMem
  rw [VariableState.getVar?_getResult_of_setResultValues? hIndex hSet]
  rfl

/--
With a mapping that keeps every value pointer as it is, a value defined in the source state is
defined under the same pointer in the target state, with a refined value.
-/
theorem InterpreterState.isRefinedBy.getVar?_of_mapping_id {mapping : ValueMapping ctx ctx'}
    {state : InterpreterState ctx} {state' : InterpreterState ctx'}
    (hmapping : ∀ value, (mapping value).val = value.val)
    (hstate : state.isRefinedBy state' mapping) {value : ValuePtr}
    (valueIn : value.InBounds ctx.raw) (h : state.variables.getVar? value = some sourceValue) :
    ∃ targetValue, state'.variables.getVar? value = some targetValue ∧
      sourceValue ⊒ targetValue := by
  simpa [hmapping] using hstate.2 value valueIn sourceValue h

/-- Reading the properties of an operation at two equal opcodes gives the same properties. -/
theorem OperationPtr.getProperties!_eq_cast {ctx : IRContext OpCode} {code code' : OpCode}
    (h : code = code') : op.getProperties! ctx code = h ▸ op.getProperties! ctx code' := by
  subst h
  rfl

/-- The results of an operation are values of its context. -/
theorem OperationPtr.inBounds_of_mem_getResults! (h : value ∈ op.getResults! ctx.raw) :
    value.InBounds ctx.raw := by
  obtain ⟨index, hIndex, rfl⟩ := OperationPtr.getResults!.mem_iff_exists_index.mp h
  grind

/-! ## Kept operations -/

theorem Kept.refl (opIn : op.InBounds ctx.raw) : Kept ctx ctx C op :=
  ⟨opIn, opIn, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => .inl rfl⟩

theorem Kept.mono (h : Kept ctx ctx' C op) (hSub : ∀ x v, C x v → C₁ x v) : Kept ctx ctx' C₁ op :=
  { h with operands := fun i hi => (h.operands i hi).imp id (hSub _ _) }

/-- A kept operation that is kept again is kept, if its new copies are copies of the originals. -/
theorem Kept.trans (h₁ : Kept ctx ctx₁ C op) (h₂ : Kept ctx₁ ctx₂ D op)
    (hD : ∀ i, i < op.getNumOperands! ctx.raw → ∀ x, D x (op.getOperand! ctx₁.raw i) →
      C x (op.getOperand! ctx.raw i)) : Kept ctx ctx₂ C op where
  inBounds := h₁.inBounds
  inBounds' := h₂.inBounds'
  opType := h₂.opType.trans h₁.opType
  props := fun code => (h₂.props code).trans (h₁.props code)
  resultTypes := h₂.resultTypes.trans h₁.resultTypes
  successors := h₂.successors.trans h₁.successors
  numResults := h₂.numResults.trans h₁.numResults
  numOperands := h₂.numOperands.trans h₁.numOperands
  operands := fun i hi => (h₂.operands i (h₁.numOperands ▸ hi)).elim
    (fun h => h ▸ h₁.operands i hi) (fun h => .inr (hD i hi _ h))

/-- A kept operation has the same results in both contexts. -/
theorem Kept.getResults!_eq (hKept : Kept ctx ctx' C op) :
    op.getResults! ctx'.raw = op.getResults! ctx.raw := by
  have := hKept.numResults
  apply Array.ext
  · simp [OperationPtr.getResults!.size_eq_getNumResults!, this]
  · grind

theorem IsCopyOf.of_kept (hc : IsCopyOf ctx₁ c x) (h : Kept ctx₁ ctx₂ (fun _ _ => False) c) :
    IsCopyOf ctx₂ c x :=
  ⟨h.inBounds', hc.opType.imp fun _ hk => h.opType.trans hk, h.numOperands.trans hc.numOperands,
    ((h.operands 0 (by simp [hc.numOperands])).resolve_right id).trans hc.operand⟩

/--
The step for a kept operation: if the two states are related, and every copy holds a value that
refines its original, then running `op` in the new context refines running it in the original.
-/
theorem Kept.interpretOp_isRefinedBy (hVerif : ctx'.Verified root) (hKept : Kept ctx ctx' C op)
    {mapping : ValueMapping ctx ctx'} (hmapping : ∀ value, (mapping value).val = value.val)
    {state : InterpreterState ctx} {state' : InterpreterState ctx'}
    (hstate : state.isRefinedBy state' mapping)
    (hC : ∀ x v, C x v → ∀ sv, state.variables.getVar? v = some sv →
      ∃ tv, state'.variables.getVar? x = some tv ∧ sv ⊒ tv) :
    Interp.isRefinedBy
      (fun r r' => r.1.isRefinedBy r'.1 mapping ∧ ControlFlowAction.optionIsRefinedBy r.2 r'.2)
      (interpretOp op state hKept.inBounds) (interpretOp op state' hKept.inBounds') := by
  have opIn' := hKept.inBounds'
  have hNum := hKept.numOperands
  rcases hsrc : interpretOp op state hKept.inBounds with _ | _ | ⟨state₂, act⟩
  · simp [Interp.isRefinedBy]
  · simp
  obtain ⟨operands, resValues, mem₂, vars₂, hSrcOps, hinterp, hResValues, rfl⟩ :=
    interpretOp_some_iff.mp hsrc
  -- The operands of the new operation are defined, and refine the original ones.
  obtain ⟨hSize, hGet⟩ := VariableState.getOperandValues_eq_some_iff.mp hSrcOps
  have hEach : ∀ i, i < op.getNumOperands! ctx.raw →
      ∃ tv, state'.variables.getVar? (op.getOperand! ctx'.raw i) = some tv ∧
        operands[i]! ⊒ tv := fun i hi =>
    (hKept.operands i hi).elim
      (fun hEq => hEq ▸ hstate.getVar?_of_mapping_id hmapping (by grind) (hGet i hi))
      (fun hCopy => hC _ _ hCopy _ (hGet i hi))
  obtain ⟨operands', hTgtOps⟩ :
      ∃ operands', state'.variables.getOperandValues op = some operands' := by
    simp only [VariableState.getOperandValues, Array.exists_mapM_option_eq_some_iff]
    intro i hi
    obtain ⟨tv, htv, -⟩ := hEach i (by grind)
    exact ⟨tv, by grind⟩
  obtain ⟨hSize', hGet'⟩ := VariableState.getOperandValues_eq_some_iff.mp hTgtOps
  have hOpsRef : operands ⊒ operands' := ⟨by omega, fun i hi => by
    obtain ⟨tv, htv, hRef⟩ := hEach i (by omega)
    have := hGet' i (by omega)
    grind⟩
  -- Both operations run the same `interpretOp'`, which is monotone.
  have hInterpEq : op.interpret ctx'.raw operands' state'.memory =
      op.interpret ctx.raw operands' state'.memory := by
    simp only [OperationPtr.interpret, hKept.resultTypes, hKept.successors]
    exact interpretOp'_opType_cast hKept.opType
      (hKept.props _ ▸ OperationPtr.getProperties!_eq_cast hKept.opType)
  have hMono := interpretOp'_monotone (op.getOpType! ctx.raw)
    (op.getProperties! ctx.raw (op.getOpType! ctx.raw)) (op.getResultTypes! ctx.raw)
    operands operands' (op.getSuccessors! ctx.raw) state.memory state'.memory hOpsRef hstate.1
  simp only [hinterp, Interp.isRefinedBy_ok_target_iff, OperationResult.isRefinedBy,
    Prod.exists] at hMono
  obtain ⟨resValues', mem₂', act', hinterp', resValuesRef, memoryRef, actRef⟩ := hMono
  simp only [← hInterpEq] at hinterp'
  -- Storing the results keeps the states related.
  have hConf := interpretOp'_results_conform (opInBounds := opIn') (by grind)
    (VariableState.getOperandValues_conforms hTgtOps) hinterp'
  have hResults : op.getResults! ctx'.raw =
      mapping.applyToArray (op.getResults! ctx.raw) (by grind) := by
    simp [hKept.getResults!_eq, ValueMapping.applyToArray, hmapping]
  have hReflect : mapping.ReflectsResults op op := by
    intro val valIn i h
    simpa [hmapping] using h
  obtain ⟨vars₂', hSet', hVarsRef⟩ := VariableState.setResultValues?_isRefinedBy
    hstate.2 resValuesRef hResults hReflect hResValues hConf opIn'
  rw [(interpretOp_ok_iff_of_getOperandValues_eq_some (state' := ⟨vars₂', mem₂'⟩) hTgtOps).mpr
    ⟨resValues', hinterp', hSet'⟩]
  exact ⟨⟨memoryRef, hVarsRef⟩, actRef⟩

/-! ## Spilled blocks are refinements -/

/--
A block of the shape `Spilled` refines the original block: interpreting the original operations
is refined by interpreting the new ones.

The two runs start in related states. `hC` and `hA` say that the bookkeeping of `Spilled` is
true in those states: every copy holds a value that refines its original, and every available
value is defined. `hCopy` and `hAIn` say that the bookkeeping is consistent: copies are new
values whose originals are available, and available values are original values.
-/
theorem Spilled.interpretOpList_isRefinedBy (hVerif : ctx'.Verified root)
    (h : Spilled ctx ctx' C A src tgt C₁ A₁)
    (srcIn : ∀ op ∈ src, op.InBounds ctx.raw) (tgtIn : ∀ op ∈ tgt, op.InBounds ctx'.raw)
    {mapping : ValueMapping ctx ctx'} (hmapping : ∀ value, (mapping value).val = value.val)
    (hCopy : ∀ x v, C x v → ¬ x.InBounds ctx.raw ∧ A v)
    (hAIn : ∀ v, A v → v.InBounds ctx.raw)
    {state : InterpreterState ctx} {state' : InterpreterState ctx'}
    (hstate : state.isRefinedBy state' mapping)
    (hC : ∀ x v, C x v → ∀ sv, state.variables.getVar? v = some sv →
      ∃ tv, state'.variables.getVar? x = some tv ∧ sv ⊒ tv)
    (hA : ∀ v, A v → (state.variables.getVar? v).isSome) :
    Interp.isRefinedBy
      (fun r r' => r.1.isRefinedBy r'.1 mapping ∧ ControlFlowAction.optionIsRefinedBy r.2 r'.2)
      (interpretOpList src state srcIn) (interpretOpList tgt state' tgtIn) := by
  induction h generalizing state state' with
  | nil => simpa [Interp.isRefinedBy, ControlFlowAction.optionIsRefinedBy] using hstate
  | @keep C op A src tgt C₁ A₁ hKept hNew _ ih =>
    have hHead := hKept.interpretOp_isRefinedBy hVerif hmapping hstate hC
    simp only [interpretOpList_cons]
    rcases hsrc : interpretOp op state hKept.inBounds with _ | _ | ⟨s, act⟩
    · simp [Interp.isRefinedBy]
    · simp
    simp only [hsrc, Interp.isRefinedBy_ok_target_iff] at hHead
    obtain ⟨⟨s', act'⟩, htgt, hsRef, hactRef⟩ := hHead
    simp only [htgt]
    cases act with
    | some cf =>
      simp [ControlFlowAction.optionIsRefinedBy] at hactRef
      obtain ⟨cf', rfl, hcfRef⟩ : ∃ cf', act' = some cf' ∧ cf.isRefinedBy cf' := by grind
      simp [hsRef, ControlFlowAction.optionIsRefinedBy, hcfRef]
    | none =>
      obtain rfl : act' = none := by grind [ControlFlowAction.optionIsRefinedBy]
      -- Values that are not results of `op` are unchanged on both sides.
      have hs := fun y => interpretOp_ok_getVar?_of_notMem_getResults! (value := y) hsrc
      have hs' := fun y => interpretOp_ok_getVar?_of_notMem_getResults! (value := y) htgt
      have hResIn := fun y => @OperationPtr.inBounds_of_mem_getResults! ctx op y
      refine ih _ _ (fun x v h => ⟨(hCopy x v h).1, .inl (hCopy x v h).2⟩)
        (fun v hv => hv.elim (hAIn v) (hResIn v)) hsRef (fun x v hxv sv hsv => ?_) ?_
      · rw [hs v fun hmem => hNew v hmem (hCopy x v hxv).2] at hsv
        rw [hs' x (hKept.getResults!_eq ▸ fun hmem => (hCopy x v hxv).1 (hResIn x hmem))]
        exact hC x v hxv sv hsv
      · rintro v (hv | hv)
        · by_cases hmem : v ∈ op.getResults! ctx.raw
          · exact interpretOp_ok_getVar?_isSome_of_mem_getResults! hsrc hmem
          · exact hs v hmem ▸ hA v hv
        · exact interpretOp_ok_getVar?_isSome_of_mem_getResults! hsrc hv
  | @copy c x C A v src tgt C₁ A₁ hc hFreshOp hNoClash hAv hOrig _ ih =>
    -- The operand of the copy is defined, so the copy runs and adds one value to the new state.
    obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (hA v hAv)
    obtain ⟨tv, htv, hRef⟩ : ∃ tv, state'.variables.getVar? x = some tv ∧ sv ⊒ tv := by
      rcases hOrig with rfl | hCx
      · exact hstate.getVar?_of_mapping_id hmapping (hAIn _ hAv) hsv
      · exact hC x v hCx sv hsv
    obtain ⟨state'', hInterp, hMem, hRes, hOther⟩ := hc.interpretOp_eq_ok hVerif htv
    have hResNotIn : ¬ (ValuePtr.opResult (c.getResult 0)).InBounds ctx.raw :=
      fun hIn => hFreshOp (by grind)
    simp only [interpretOpList_cons, hInterp]
    refine ih _ _ ?_ hAIn ⟨hMem ▸ hstate.1, fun val valIn sourceVar hsource => ?_⟩ ?_ hA
    · rintro y w (hyw | ⟨rfl, rfl⟩)
      · exact hCopy y w hyw
      · exact ⟨hResNotIn, hAv⟩
    · obtain ⟨targetVar, htarget, href⟩ := hstate.2 val valIn sourceVar hsource
      refine ⟨targetVar, ?_, href⟩
      rw [hOther _ (by rw [hmapping]; exact fun hEq => hResNotIn (hEq ▸ valIn))]
      exact htarget
    · rintro y w (hyw | ⟨rfl, rfl⟩) sv' hsv'
      · exact hOther y (hNoClash y w hyw) ▸ hC y w hyw sv' hsv'
      · exact ⟨tv, hRes, Option.some.inj (hsv.symm.trans hsv') ▸ hRef⟩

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
    exact .keep (hKept.trans (hSame _ (by simp)) fun _ _ _ h => h.elim) hNew
      (ih fun op hop => hSame op (by simp [hop]))
  | copy hc hFreshOp hNoClash hAv hOrig _ ih =>
    exact .copy (hc.of_kept (hSame _ (by simp))) hFreshOp hNoClash hAv hOrig
      (ih fun op hop => hSame op (by simp [hop]))

end Veir
