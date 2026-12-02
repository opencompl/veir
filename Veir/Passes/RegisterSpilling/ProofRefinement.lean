module

public import Veir.Interpreter.Refinement.Basic
public import Veir.Verifier
public import Veir.Dialects.RISCV_RegAlloc.OpInfo
import all Veir.Dialects.RISCV_RegAlloc.OpInfo
import Veir.Interpreter.Lemmas
import all Veir.Verifier
import Veir.Dialects.Monotonicity
import Veir.Dialects.ResultsConform
import all Veir.Dialects.RISCV_RegAlloc.OpInfo
import all Veir.Interpreter.Refinement.Basic
import all Veir.Interpreter.CTreeInterpreter

public section

namespace Veir

open _root_.CTree (Sim)


/- Interpret one operation.
  This definition returns a `FunctionTree`, whose type does **not** depend on `ctx` (unlike `RegionTree`).
  Removing this dependency ultimately allows us to state the final `Sim` lemma.
  Otherwise, it would not type check since the `ctx` before and after the rewrite changes. -/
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
  An operation pointer `c` where
  (1) `c` is in bounds in the context
  (2) `c` is one of the two `riscv_regalloc` operations: `spill` or `reload`
  (3) `c`'s (only) operand is exactly `x`

  In SSA: `%c = riscv_regalloc.spill (%x)` or `%c = riscv_regalloc.reload (%x)`
-/
structure ReturnsCopyOf (ctx : WfIRContext OpCode) (c : OperationPtr) (x : ValuePtr) : Prop where
  inBounds : c.InBounds ctx.raw
  opType : c.getOpType! ctx.raw = .riscv_regalloc .spill ∨
    c.getOpType! ctx.raw = .riscv_regalloc .reload
  operand : c.getOperand! ctx.raw 0 = x

/--
  An operation `op` present in two contexts `ctx` and `ctx'` where
  (1) `op` is in bounds in the first context
  (2) `op` is in bounds in the second context
  (3) the type of `op` is the same across both contexts
  (4) the properties remain the same across both contexts
  (5) the result types remain the same across both contexts
  (6) the successors remain the same across both contexts
  (7) the regions remain the same across both contexts
  (8) the number of operands remains the same across both contexts
  (9) each operand in the second context is either identical to the corresponding one in the
    first context, they are related by `C`.
-/
structure HasEquivalentOps (ctx ctx' : WfIRContext OpCode) (C : ValuePtr → ValuePtr → Prop)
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
  `ctx`) to the operations `tgt` of the spilled block (in `ctx'`). Both lists are read front to back.
  The relation stands on two auxilliary definitions that are necessary to interpret the operand:
  · `C x v`: the value `x` of the spilled block is a copy of the original value `v`;
  · `A v`: the original value `v` has been defined by this point (it is a
    block argument or the result of an operation that was already read).

  The relation is built inductively, by reading the head of the lists which can be:
  (1) `nil`, if both lists of operations are empty and nothing is left to relate, i.e.,
    the relations between operations do not change (`C₁ = C` and `A₁ = A`);
  (2) `keep`, both lists start with the same operation `op`, i.e, the spilled block still contains the
    original operation. This case requires that
    · `op` looks the same in both contexts, except that some of its operands may have been
      replaced by copies of them (`HasEquivalentOps`, with the copies known so far, `C`);
    · none of the results of `op` is available yet (`¬ A r`), since `op` defines them for the
      first time;
    · the rest of the lists are related, with the results of `op` added to the available values.
  (3) `copy`, the spilled list starts with an operation `c`, the spilled block has an extra
    spill or reload, and the original list is not consumed. This case requires that
    - `c` is a spill or reload of some value `x` in the spilled context (`ReturnsCopyOf`);
    - `c` is a new operation: it does not exist in the original context;
    - the result of `c` is not yet a copy of anything (no `C y w` has `y = c.getResult 0`);
    - `x` stands for an available original value `v`: it is `v` itself, or a copy of `v`
      (`A v` and `x = v ∨ C x v`), so that copies of copies are still copies of the original;
    - the rest of the lists are related, with `c.getResult 0` added as a further copy of `v`.
-/
inductive Spilled (ctx ctx' : WfIRContext OpCode) :
    (ValuePtr → ValuePtr → Prop) → (ValuePtr → Prop) →
    List OperationPtr → List OperationPtr →
    (ValuePtr → ValuePtr → Prop) → (ValuePtr → Prop) → Prop where
  | nil : Spilled ctx ctx' C A [] [] C A
  | keep :
      HasEquivalentOps ctx ctx' C op →
      (∀ r, r ∈ op.getResults! ctx.raw → ¬ A r) →
      Spilled ctx ctx' C (fun w => A w ∨ w ∈ op.getResults! ctx.raw) src tgt C₁ A₁ →
      Spilled ctx ctx' C A (op :: src) (op :: tgt) C₁ A₁
  | copy :
      ReturnsCopyOf ctx' c x → ¬ c.InBounds ctx.raw →
      (∀ y w : ValuePtr, C y w → y ≠ c.getResult 0) → A v → (x = v ∨ C x v) →
      Spilled ctx ctx' (fun y w => C y w ∨ (y = c.getResult 0 ∧ w = v)) A src tgt C₁ A₁ →
      Spilled ctx ctx' C A src (c :: tgt) C₁ A₁

variable {ctx ctx' ctx₁ ctx₂ : WfIRContext OpCode} {root op c : OperationPtr} {x v : ValuePtr}
  {C C₁ C₂ D : ValuePtr → ValuePtr → Prop} {A A₁ A₂ : ValuePtr → Prop}
  {src tgt src' tgt' : List OperationPtr} {mapping : ValueMapping ctx ctx'}
  {state : InterpreterState ctx} {state' : InterpreterState ctx'}

/-! ## Spills and reloads are copies -/

/-- A spill or a reload of a register value returns that value. It fails on anything else. -/
theorem CTree.interpretOp'_regalloc {opType : OpCode} {properties : propertiesOf opType}
    (hOpType : opType = .riscv_regalloc .spill ∨ opType = .riscv_regalloc .reload) :
    CTree.interpretOp' opType properties resultTypes #[.reg value] blockOperands mem regions =
      pure (#[.reg value], mem, none) := by
  rcases hOpType with rfl | rfl <;> rfl

/-- The operand of a verified spill or reload has a register type. -/
theorem ReturnsCopyOf.exists_getType!_eq_registerType (hc : ReturnsCopyOf ctx c x)
    (cVerif : c.Verified ctx hc.inBounds) :
    ∃ regType, (x.getType! ctx.raw).val = .registerType regType := by
  obtain ⟨cIn, hType, rfl⟩ := hc
  rcases hType with hType | hType <;>
    simp only [OperationPtr.Verified, OperationPtr.verifyLocalInvariants,
      HasOpInfo.verifyLocalInvariants, OpCode.verifyLocalInvariants,
      ← OperationPtr.getOpType!_eq_getOpType, hType, Riscv_RegAlloc.verifyLocalInvariants,
      Riscv_RegAlloc.verifyOperationSignature] at cVerif <;>
    replace cVerif := Except.ok_of_bind_ok cVerif <;> split at cVerif <;>
    first | exact ⟨_, ‹_›⟩ | simp_all

/--
Running a verified spill or reload whose operand is defined returns. It gives its result the
value of its operand and changes nothing else.
-/
theorem ReturnsCopyOf.interpretOpF_eq (hVerif : ctx.Verified root) (hc : ReturnsCopyOf ctx c x)
    (hx : state.variables.getVar? x = some xv) :
    ∃ state', CTree.interpretOpF c state hc.inBounds = pure (state', none) ∧
      state'.memory = state.memory ∧ state'.variables.getVar? (c.getResult 0) = some xv ∧
      ∀ y : ValuePtr, y ≠ c.getResult 0 →
        state'.variables.getVar? y = state.variables.getVar? y := by
  obtain ⟨cIn, hType, hNum, rfl⟩ := hc
  have hOps : state.variables.getOperandValues c = some #[xv] := by
    sorry
  have hConf := VariableState.getOperandValues_conforms hOps
  have cVerif : c.Verified ctx cIn := by grind
  -- The operand has a register type, so its value is a register value and the copy does not fail.
  obtain ⟨value, rfl⟩ : ∃ value, xv = .reg value := by
    obtain ⟨regType, hReg⟩ := ReturnsCopyOf.exists_getType!_eq_registerType ⟨cIn, hType, rfl⟩ cVerif
    have := hConf.2 0 (by simp)
    have hSize := hConf.1
    simp only [OperationPtr.getOperandTypes!.size_eq_getNumOperands!, Array.size_singleton]
      at hSize
    have hTy : (c.getOperand! ctx.raw 0).getType! ctx.raw = TypeAttr.of RegisterType regType :=
      Subtype.ext (by simpa using hReg)
    rw [OperationPtr.getOperandTypes!.getElem!_eq (by omega), hTy] at this
    simpa using this
  have hTree := CTree.interpretOp'_regalloc (value := value) (mem := state.memory)
    (properties := c.getProperties! ctx.raw (c.getOpType! ctx.raw))
    (resultTypes := c.getResultTypes! ctx.raw) (blockOperands := c.getSuccessors! ctx.raw)
    (regions := c.getRegions! ctx.raw) hType
  obtain ⟨vars', hSet⟩ := (VariableState.setResultValues?_isSome_iff_conforms state.variables
    cIn).mp (interpretCTree_results_conform (results := #[.reg value]) (mem := state.memory)
      (mem' := state.memory) (act := none) ResultsConform.conform cVerif hConf
      (by simp [OperationPtr.interpretCTree_def!, hTree]))
  have hnum : c.getNumResults! ctx.raw = 1 := by grind
  exact ⟨⟨vars', state.memory⟩,
    by simp [CTree.interpretOpF, hOps, OperationPtr.interpretCTree_def!, hTree, hSet], rfl,
    by simpa using VariableState.getVar?_getResult_of_setResultValues? (i := 0) (by omega) hSet,
    fun y hy => VariableState.getVar?_setResultValues?_of_notMem_getResults!
      (by grind [OperationPtr.getResults!.mem_iff_exists_index]) hSet⟩

/-! ## HasEquivalentOps operations -/

theorem HasEquivalentOps.refl (opIn : op.InBounds ctx.raw) : HasEquivalentOps ctx ctx C op :=
  ⟨opIn, opIn, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => .inl rfl⟩

theorem HasEquivalentOps.mono (h : HasEquivalentOps ctx ctx' C op) (hSub : ∀ x v, C x v → C₁ x v) : HasEquivalentOps ctx ctx' C₁ op :=
  { h with operands := fun i hi => (h.operands i hi).imp id (hSub _ _) }

/-- A HasEquivalentOps operation that is HasEquivalentOps again is HasEquivalentOps, if its new copies are copies of the originals. -/
theorem HasEquivalentOps.trans (h₁ : HasEquivalentOps ctx ctx₁ C op) (h₂ : HasEquivalentOps ctx₁ ctx₂ D op)
    (hD : ∀ i, i < op.getNumOperands! ctx.raw → ∀ x, D x (op.getOperand! ctx₁.raw i) →
      C x (op.getOperand! ctx.raw i)) : HasEquivalentOps ctx ctx₂ C op := by
  cases h₁; cases h₂; constructor <;> grind

/-- A HasEquivalentOps operation has the same results in both contexts. -/
theorem HasEquivalentOps.getResults!_eq (hHasEquivalentOps : HasEquivalentOps ctx ctx' C op) :
    op.getResults! ctx'.raw = op.getResults! ctx.raw := by
  have := congrArg Array.size hHasEquivalentOps.resultTypes
  apply Array.ext <;> grind [OperationPtr.getResults!.size_eq_getNumResults!]

theorem ReturnsCopyOf.of_HasEquivalentOps (hc : ReturnsCopyOf ctx₁ c x) (h : HasEquivalentOps ctx₁ ctx₂ (fun _ _ => False) c) :
    ReturnsCopyOf ctx₂ c x := by
  cases hc; cases h; constructor <;> sorry

/-- A HasEquivalentOps operation has the same tree in both contexts. -/
theorem HasEquivalentOps.interpretCTree_eq {values : Array RuntimeValue} {mem : MemoryState}
    (hHasEquivalentOps : HasEquivalentOps ctx ctx' C op) :
    op.interpretCTree hHasEquivalentOps.inBounds' values mem = op.interpretCTree hHasEquivalentOps.inBounds values mem := by
  grind [OperationPtr.interpretCTree_def!, cases HasEquivalentOps]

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
The step for a HasEquivalentOps operation: if the two states are related, running `op` in the new context
simulates running it in the original context. The states they return are related again, with the
results of `op` available.
-/
theorem HasEquivalentOps.sim_interpretOpF (hVerif : ctx.Verified root) (hHasEquivalentOps : HasEquivalentOps ctx ctx' C op)
    (hNew : ∀ r, r ∈ op.getResults! ctx.raw → ¬ A r) (hRel : Related C A state state') :
    Sim (fun r' r => Related C (fun w => A w ∨ w ∈ op.getResults! ctx.raw) r.1 r'.1 ∧
        ControlFlowAction.optionIsRefinedBy r.2 r'.2)
      (CTree.interpretOpF op state' hHasEquivalentOps.inBounds')
      (CTree.interpretOpF op state hHasEquivalentOps.inBounds) := by
  have hNum := hHasEquivalentOps.numOperands
  have opIn := hHasEquivalentOps.inBounds
  obtain ⟨hMem, hValues, hDefined, hFresh, hAvailIn⟩ := hRel
  simp only [CTree.interpretOpF]
  -- If the original operation cannot read its operands, it fails, and anything simulates it.
  rcases hSrcOps : state.variables.getOperandValues op with _ | operands
  · exact sim_fail _ _
  -- The operands of the new operation are defined, and refine the original ones.
  obtain ⟨hSize, hGet⟩ := VariableState.getOperandValues_eq_some_iff.mp hSrcOps
  have hEach := fun i hi => hValues _ _ (hHasEquivalentOps.operands i hi) (by grind) _ (hGet i hi)
  obtain ⟨operands', hTgtOps⟩ : ∃ r, state'.variables.getOperandValues op = some r :=
    Array.exists_mapM_option_eq_some_iff.mpr (by grind)
  obtain ⟨hSize', hGet'⟩ := VariableState.getOperandValues_eq_some_iff.mp hTgtOps
  simp only [hTgtOps, hHasEquivalentOps.interpretCTree_eq]
  -- Both operations run the same tree, which is monotone.
  refine Sim.bind _ _ _ _ (OpCode.interpretCTree_monotone_of_opCode _ ctx op opIn rfl
    (by grind) operands operands' state.memory state'.memory
    (VariableState.getOperandValues_conforms hSrcOps) ⟨by omega, by grind⟩ hMem) ?_
  rintro ⟨res', mem', act'⟩ ⟨res, mem, act⟩ ⟨⟨hRes, hMem', hAct⟩, hConf⟩
  rcases hSet : state.variables.setResultValues? op res opIn with _ | vars₂
  · exact sim_fail _ _
  -- The new operation can store its results: they have the types of the original results.
  obtain ⟨vars₂', hSet'⟩ := (VariableState.setResultValues?_isSome_iff_conforms
    state'.variables hHasEquivalentOps.inBounds').mp (hHasEquivalentOps.resultTypes ▸ hConf)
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
  | @keep C op A src tgt C₁ A₁ hHasEquivalentOps hNew _ ih =>
    simp only [CTree.interpretOpListF]
    refine Sim.bind _ _ _ _ (hHasEquivalentOps.sim_interpretOpF hVerif hNew hRel) ?_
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
lemmas below let a proof follow it: `append` extends the relation at the end, and `of_HasEquivalentOps`
moves it to a later context that left the operations seen so far alone.
-/

/-- Two related stretches of the blocks, one after the other, are related. -/
theorem Spilled.append (h₁ : Spilled ctx ctx' C A src tgt C₁ A₁)
    (h₂ : Spilled ctx ctx' C₁ A₁ src' tgt' C₂ A₂) :
    Spilled ctx ctx' C A (src ++ src') (tgt ++ tgt') C₂ A₂ := by
  induction h₁ with
  | nil => exact h₂
  | keep hHasEquivalentOps hNew _ ih => exact .keep hHasEquivalentOps hNew (ih h₂)
  | copy hc hFreshOp hNoClash hAv hOrig _ ih => exact .copy hc hFreshOp hNoClash hAv hOrig (ih h₂)

/-- The relation survives a change of the new context that leaves the new operations alone. -/
theorem Spilled.of_HasEquivalentOps (h : Spilled ctx ctx₁ C A src tgt C₁ A₁)
    (hSame : ∀ op ∈ tgt, HasEquivalentOps ctx₁ ctx₂ (fun _ _ => False) op) :
    Spilled ctx ctx₂ C A src tgt C₁ A₁ := by
  induction h with
  | nil => exact .nil
  | keep hHasEquivalentOps hNew _ ih =>
    exact .keep (hHasEquivalentOps.trans (hSame _ (by simp)) (by simp)) hNew (ih (by grind))
  | copy hc hFreshOp hNoClash hAv hOrig _ ih =>
    exact .copy (hc.of_HasEquivalentOps (hSame _ (by simp))) hFreshOp hNoClash hAv hOrig (ih (by grind))

end Veir
