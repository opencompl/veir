module

public import Veir.Analysis.DataFlow.Domains.ConstantSoundness
public import Veir.Analysis.DataFlow.SparseConstantPropagationAnalysis
public import Veir.Interfaces.FoldSoundness
public import Veir.Interpreter.Lemmas
import Veir.Interpreter.Refinement.Lemmas
import all Veir.IR.Basic
import all Veir.Interfaces.ConstantLikeInterfaces
import all Veir.Interfaces.FoldInterfaces
import Veir.Interfaces.ConstantLikeEffects
import all Veir.Dialects.LLVM.OpInfo
import all Veir.GlobalOpInfo
import all Veir.IR.OpInfo

/-!
# Soundness of sparse constant propagation

Local soundness of `SparseConstantPropagation.transfer` (`transfer_sound`): if every
operand lies in `γ` of its fact, every result lies in `γ` of the fact `transfer`
produces.

A real operand may be less defined than its constant fact (poison where the fact
says `5`), so the folder's inputs do not describe it. The proof replaces each such
operand by the fact's value (`refineOperands`), applies the fold contract there
(`foldsTo_sound`), and carries the result back to the real operands by monotonicity
of the interpreter.

The theorem is stated for the operation's real run: its successors as block operands,
on any memory. The analysis itself evaluates operations on the empty memory, so this
needs those evaluations to be memory-independent (`MemoryIndependent`), unless the
operation has memory effects, in which case the analysis never evaluates it.
-/

public section

namespace Veir

namespace SparseConstantPropagation

/-- Every operand lies in `γ` of its fact, one fact per operand. -/
@[expose]
def OperandsInGamma (facts : Array AbstractConstant) (vs : Array RuntimeValue) : Prop :=
  facts.size = vs.size ∧
    ∀ (j : Nat) (a : AbstractConstant) (v : RuntimeValue),
      facts[j]? = some a → vs[j]? = some v → v ∈ AbstractConstant.γ a

/-- The operands with each constant fact's value in place of its operand. -/
@[expose]
def refineOperands (facts : Array AbstractConstant) (vs : Array RuntimeValue) :
    Array RuntimeValue :=
  Array.ofFn fun (j : Fin vs.size) =>
    match facts[j.val]? with
    | some (.constant c) => c
    | _ => vs[j]

/-- `refineOperands` keeps the number of operands. -/
@[simp]
theorem refineOperands_size (facts : Array AbstractConstant) (vs : Array RuntimeValue) :
    (refineOperands facts vs).size = vs.size := by
  simp [refineOperands]

/-- Substitute `j` is fact `j`'s constant if it has one, else real operand `j`. -/
theorem refineOperands_getElem (facts : Array AbstractConstant) (vs : Array RuntimeValue)
    (j : Nat) (hj : j < vs.size) :
    (refineOperands facts vs)[j]'(by simpa using hj) =
      match facts[j]? with
      | some (.constant c) => c
      | _ => vs[j] := by
  simp [refineOperands]

/-- Each real operand is refined by its substitute. -/
theorem isRefinedBy_refineOperands {facts : Array AbstractConstant} {vs : Array RuntimeValue}
    (hOperands : OperandsInGamma facts vs) : vs ⊒ refineOperands facts vs := by
  refine ⟨by simp, fun j hj => ?_⟩
  rw [getElem!_pos vs j hj, getElem!_pos (refineOperands facts vs) j (by simpa using hj),
    refineOperands_getElem facts vs j hj]
  split
  · next c hc => exact hOperands.2 j _ _ hc (Array.getElem?_eq_getElem hj)
  · exact RuntimeValue.isRefinedBy_refl _

/-- The folder's inputs describe the substitutes exactly. -/
theorem constOperandsAgree_refineOperands {facts : Array AbstractConstant}
    {vs : Array RuntimeValue} (hOperands : OperandsInGamma facts vs) :
    ConstOperandsAgree (constantOperands facts) (refineOperands facts vs) := by
  intro j v hConst
  simp only [constantOperands, Array.getElem?_map, Option.map_eq_some_iff] at hConst
  obtain ⟨a, ha, hv⟩ := hConst
  cases a with
  | constant c =>
    simp only [Option.some.injEq] at hv
    subst hv
    have hj : j < vs.size := hOperands.1 ▸ (Array.getElem?_eq_some_iff.mp ha).1
    rw [Array.getElem?_eq_getElem (by simpa using hj), refineOperands_getElem facts vs j hj, ha]
  | top => simp at hv
  | bottom => simp at hv

/-- The substitutes lie in `γ` of their facts. -/
theorem operandsInGamma_refineOperands {facts : Array AbstractConstant}
    {vs : Array RuntimeValue} (hOperands : OperandsInGamma facts vs) :
    OperandsInGamma facts (refineOperands facts vs) := by
  refine ⟨by simpa using hOperands.1, fun j a v ha hv => ?_⟩
  have hj : j < vs.size := by simpa using (Array.getElem?_eq_some_iff.mp hv).1
  rw [Array.getElem?_eq_getElem (by simpa using hj), refineOperands_getElem facts vs j hj,
    ha] at hv
  simp only [Option.some.injEq] at hv
  cases a with
  | constant c => subst hv; exact AbstractConstant.mem_γ_constant_self c
  | top => exact AbstractConstant.mem_γ_top v
  | bottom =>
    subst hv
    exact hOperands.2 j _ _ ha (Array.getElem?_eq_getElem hj)

/--
`interpretResults` is monotone in its operands wherever `interpretOp'` is, for a fixed
memory and fixed block operands.
-/
theorem interpretResults_isRefinedBy (opType : OpCode) [InterpretOp'Monotone opType]
    (properties : propertiesOf opType) (resultTypes : Array TypeAttr)
    (blockOperands : Array BlockPtr) (memory : MemoryState)
    {vs vs' : Array RuntimeValue} (h : vs ⊒ vs') :
    Interp.isRefinedBy RuntimeValue.arrayIsRefinedBy
      (interpretResults opType properties resultTypes vs blockOperands memory)
      (interpretResults opType properties resultTypes vs' blockOperands memory) := by
  have hMono := interpretOp'_monotone opType properties resultTypes vs vs' blockOperands
    memory memory h (MemoryState.isRefinedBy_refl _)
  simp only [interpretResults]
  cases hs : interpretOp' opType properties resultTypes vs blockOperands memory <;>
    cases ht : interpretOp' opType properties resultTypes vs' blockOperands memory <;>
    simp_all [Interp.isRefinedBy, OperationResult.isRefinedBy]

/-- A fold decision sound for `operands` yields a fact sound for the same outcome. -/
theorem ofFoldDecision_soundFor
    (decision : FoldDecision) (facts : Array AbstractConstant)
    (operands : Array RuntimeValue) (outcome : Interp (Array RuntimeValue)) (i : Nat)
    (hOperands : OperandsInGamma facts operands)
    (hDecision : decision.SoundFor operands outcome i) :
    (AbstractConstant.ofFoldDecision decision facts).SoundFor outcome i := by
  cases outcome with
  | fail _ => trivial
  | ub _ => trivial
  | ok results =>
    simp only [AbstractConstant.SoundFor]
    simp only [FoldDecision.SoundFor] at hDecision
    cases hResult : results[i]? with
    | none => trivial
    | some actual =>
      simp only [hResult] at hDecision
      obtain ⟨claimed, hValue, hRefines⟩ := hDecision
      cases decision with
      | useConstant value =>
        simp only [FoldDecision.valueFor, Option.some.injEq] at hValue
        subst hValue
        exact AbstractConstant.mem_γ_of_isRefinedBy hRefines
          (AbstractConstant.mem_γ_constant_self _)
      | useOperand j =>
        simp only [FoldDecision.valueFor] at hValue
        simp only [AbstractConstant.ofFoldDecision]
        apply AbstractConstant.mem_γ_of_isRefinedBy hRefines
        cases ha : facts[j]? with
        | none => simp
        | some a => simpa [ha] using hOperands.2 j a claimed ha hValue

/--
Soundness of a fold for the real operands: the contract holds for the substitutes,
and monotonicity carries it back.
-/
theorem fold_sound
    (opType : OpCode) [InterpretOp'Monotone opType] (properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (facts : Array AbstractConstant) (vs : Array RuntimeValue)
    (blockOperands : Array BlockPtr) (memory : MemoryState)
    (decisions : Array FoldDecision) (i : Nat) (decision : FoldDecision)
    (hTable : FoldTableSound opType) (hPoison : PropagatesPoisonSound opType)
    (hMem : MemoryIndependent opType ∨
      (HasOpInfo.getEffects opType properties == .none) = false)
    (hOperands : OperandsInGamma facts vs)
    (hFold : OpCode.foldsTo opType properties resultTypes (constantOperands facts)
      = some decisions)
    (hDecision : decisions[i]? = some decision) :
    (AbstractConstant.ofFoldDecision decision facts).SoundFor
      (interpretResults opType properties resultTypes vs blockOperands memory) i := by
  have hExact := foldsTo_sound opType properties resultTypes (refineOperands facts vs)
    (constantOperands facts) blockOperands memory decisions i decision hTable hPoison
    hMem (constOperandsAgree_refineOperands hOperands)
    (by simp [constantOperands, hOperands.1]) hFold hDecision
  exact AbstractConstant.soundFor_of_isRefinedBy
    (interpretResults_isRefinedBy opType properties resultTypes blockOperands memory
      (isRefinedBy_refineOperands hOperands))
    (ofFoldDecision_soundFor decision facts _ _ i
      (operandsInGamma_refineOperands hOperands) hExact)

/--
Local soundness of the constant-propagation transfer function.

If every operand lies in `γ` of its fact, every result lies in `γ` of the fact
`transfer` produces (`AbstractConstant.SoundFor`), whenever interpretation succeeds;
UB and interpreter failure constrain nothing. The run is the operation's own: its
successors as block operands, on any memory, as `OperationPtr.interpret` runs it.

Hypotheses:
* `InterpretOp'Monotone` — the opcode's interpreter is monotone under refinement;
* `hTable`, `hPoison` — per-opcode obligations of `foldsTo_sound`;
* `hMem` — either the empty-memory runs the analysis makes (fold by evaluation,
  `ValuePtr.constantValue`) predict every run (`MemoryIndependent`), or the operation
  has memory effects, so the analysis makes no such run;
* `hArity` — as many operands as the op has.
-/
theorem transfer_sound
    (op : OperationPtr) (irCtx : WfIRContext OpCode)
    [InterpretOp'Monotone (op.getOpType! irCtx.raw)]
    (abstractOperands : Array AbstractConstant) (concreteOperands : Array RuntimeValue)
    (memory : MemoryState)
    (hTable : FoldTableSound (op.getOpType! irCtx.raw))
    (hPoison : PropagatesPoisonSound (op.getOpType! irCtx.raw))
    (hMem : MemoryIndependent (op.getOpType! irCtx.raw) ∨
      (HasOpInfo.getEffects (op.getOpType! irCtx.raw)
        (op.getProperties! irCtx.raw (op.getOpType! irCtx.raw)) == .none) = false)
    (hOperands : OperandsInGamma abstractOperands concreteOperands)
    (hArity : concreteOperands.size = op.getNumOperands! irCtx.raw)
    (i : Nat) :
    ((transfer op abstractOperands irCtx)[i]?.getD ⊤).SoundFor
      (interpretResults (op.getOpType! irCtx.raw)
        (op.getProperties! irCtx.raw (op.getOpType! irCtx.raw))
        (op.getResultTypes! irCtx.raw) concreteOperands (op.getSuccessors! irCtx.raw)
        memory) i := by
  have hTop : ∀ n, ((Array.replicate n (⊤ : AbstractConstant))[i]?.getD ⊤) = ⊤ := by
    intro n
    rw [Array.getElem?_replicate]
    split <;> rfl
  by_cases hRegions : op.getNumRegions! irCtx.raw ≠ 0
  · rw [show transfer op abstractOperands irCtx =
        Array.replicate (op.getNumResults! irCtx.raw) ⊤ by simp [transfer, hRegions], hTop]
    exact AbstractConstant.soundFor_top _ i
  have hRegions0 : op.getNumRegions! irCtx.raw = 0 := by simpa using hRegions
  by_cases hBot : abstractOperands.any (· = ⊥)
  · -- No operand lies in `γ ⊥`, so this case is vacuous.
    exfalso
    obtain ⟨j, hj, hjBot⟩ := Array.any_eq_true.mp hBot
    have hjConcrete : j < concreteOperands.size := hOperands.1 ▸ hj
    have hMem := hOperands.2 j _ _ (Array.getElem?_eq_getElem hj)
      (Array.getElem?_eq_getElem hjConcrete)
    simp only [decide_eq_true_eq] at hjBot
    rw [hjBot] at hMem
    exact AbstractConstant.not_mem_γ_bot _ hMem
  by_cases hConst : (op.getOpType! irCtx.raw).isConstantLike = true
  · -- The fact comes from the empty-memory run in `ValuePtr.constantValue`;
    -- `hPure` makes that run speak for the run on `memory`. A constant-like op has no
    -- memory effects, so `hMem` gives `MemoryIndependent` here.
    have hPure : MemoryIndependent (op.getOpType! irCtx.raw) :=
      hMem.resolve_right fun hEff => by
        simp [OpCode.isConstantLike_eq_false_of_effects _ _ hEff] at hConst
    rw [show transfer op abstractOperands irCtx =
        (op.getResults! irCtx.raw).map (fun result =>
          (result.constantValue irCtx.raw).map AbstractConstant.constant |>.getD ⊤) by
          simp [transfer, hRegions0, hBot, hConst]]
    by_cases hi : ¬ i < op.getNumResults! irCtx.raw
    · have hNone : (op.getResults! irCtx.raw)[i]? = none := by simp; omega
      simp [Array.getElem?_map, hNone]
    simp only [Decidable.not_not] at hi
    rw [Array.getElem?_map, Array.getElem?_eq_getElem (by simpa using hi), Option.map_some,
      Option.getD_some, OperationPtr.getResults!.getElem_eq_getResult hi]
    have hConstOp : op.isConstantLike irCtx.raw = true := hConst
    by_cases hNum : op.getNumOperands! irCtx.raw ≠ 0
    · simp [ValuePtr.constantValue, OperationPtr.getResult, hNum]
    simp only [Decidable.not_not] at hNum
    have hEmpty : concreteOperands = #[] := Array.eq_empty_of_size_eq_zero (by omega)
    subst hEmpty
    have hReal := hPure (op.getProperties! irCtx.raw (op.getOpType! irCtx.raw))
      (op.getResultTypes! irCtx.raw) #[] (op.getSuccessors! irCtx.raw)
      (op.getSuccessors! irCtx.raw) memory (.inr hConst)
    simp only [ValuePtr.constantValue, OperationPtr.getResult, hConstOp, hNum,
      OperationPtr.interpret, not_true_eq_false, ite_false, ne_eq]
    cases hRun : interpretOp' (op.getOpType! irCtx.raw)
        (op.getProperties! irCtx.raw (op.getOpType! irCtx.raw))
        (op.getResultTypes! irCtx.raw) #[] (op.getSuccessors! irCtx.raw)
        MemoryState.empty with
    | fail _ => exact AbstractConstant.soundFor_top _ i
    | ub _ =>
      simp only [hRun] at hReal
      obtain ⟨_, hReal⟩ := hReal
      rw [hReal]
      exact AbstractConstant.soundFor_ub _ i
    | ok triple =>
      obtain ⟨results, _, action⟩ := triple
      cases action with
      | some _ => exact AbstractConstant.soundFor_top _ i
      | none =>
        simp only [hRun] at hReal
        rw [hReal]
        simp only [AbstractConstant.SoundFor]
        cases hResult : results[i]? with
        | none => trivial
        | some actual =>
          simp only [Option.map_some, Option.getD_some]
          exact AbstractConstant.mem_γ_constant_self actual
  by_cases hInBounds : op.InBounds irCtx.raw
  · cases hFold : op.foldsTo irCtx hInBounds (constantOperands abstractOperands) with
    | none =>
      rw [show transfer op abstractOperands irCtx =
          Array.replicate (op.getNumResults! irCtx.raw) ⊤ by
            simp [transfer, hRegions0, hBot, hConst, hInBounds, hFold], hTop]
      exact AbstractConstant.soundFor_top _ i
    | some decisions =>
      rw [show transfer op abstractOperands irCtx =
          decisions.map (fun decision =>
            AbstractConstant.ofFoldDecision decision abstractOperands) by
            simp [transfer, hRegions0, hBot, hConst, hInBounds, hFold]]
      cases hDecision : decisions[i]? with
      | none => simp [hDecision]
      | some decision =>
        simp only [Array.getElem?_map, hDecision, Option.map_some, Option.getD_some]
        simp only [OperationPtr.foldsTo] at hFold
        simp [guard, Option.bind_eq_some_iff] at hFold
        obtain ⟨_, hFold⟩ := hFold
        rw [← OperationPtr.getProperties!_eq_getProperties hInBounds (by grind),
          ← OperationPtr.getResultTypes!_eq_getResultTypes hInBounds,
          ← OperationPtr.getOpType!_eq_getOpType hInBounds] at hFold
        exact fold_sound _ _ _ abstractOperands concreteOperands _ memory decisions i
          decision hTable hPoison hMem hOperands hFold hDecision
  · rw [show transfer op abstractOperands irCtx =
        Array.replicate (op.getNumResults! irCtx.raw) ⊤ by
          simp [transfer, hRegions0, hBot, hConst, hInBounds], hTop]
    exact AbstractConstant.soundFor_top _ i

/-- `llvm.load` has memory effects, for every property value (volatile or not). -/
theorem Llvm.load_hasEffects (properties : propertiesOf (OpCode.llvm .load)) :
    (HasOpInfo.getEffects (OpCode.llvm .load) properties == .none) = false := by
  simp only [HasOpInfo.getEffects, OpCode.getEffects, Llvm.getEffects]
  split <;> simp [MemoryEffects.none, MemoryEffects.read, MemoryEffects.readWrite]

/-- `llvm.store` has memory effects, for every property value (volatile or not). -/
theorem Llvm.store_hasEffects (properties : propertiesOf (OpCode.llvm .store)) :
    (HasOpInfo.getEffects (OpCode.llvm .store) properties == .none) = false := by
  simp only [HasOpInfo.getEffects, OpCode.getEffects, Llvm.getEffects]
  split <;> simp [MemoryEffects.none, MemoryEffects.write, MemoryEffects.readWrite]

end SparseConstantPropagation

end Veir
