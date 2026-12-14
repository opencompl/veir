module

public import Veir.Interpreter.ResultsConform

import all Veir.Interpreter.CTreeInterpreter
import all Veir.Interpreter.Basic
import all Veir.Dialects.RISCV_Cf.OpInfo
import all Veir.Verifier

public section

/-!
# The results of the `riscv_cf` operations conform to their types

Every `riscv_cf` operation that returns is a branch or a return, both terminators, which return no
results. `riscv_cf.func` and `riscv_cf.call` fail and `riscv_cf.unreachable` is undefined
behavior.
-/

namespace Veir

/-- The results of a CTree run of every `riscv_cf` opcode but `riscv_cf.call` conform to their
types. A call returns what its callee returns (a `CallE` effect), which nothing constrains. -/
theorem OpCode.resultsConform_riscv_cf (cfOp : Riscv_Cf) (notCall : cfOp ≠ .call) :
    OpCode.ResultsConform (.riscv_cf cfOp) := by
  refine OpCode.resultsConform_def.mpr
    fun ctx op opIn hType opVerif operands mem conforms vals mem' act h => ?_
  have hType! : op.getOpType! ctx.raw = .riscv_cf cfOp := by
    rw [OperationPtr.getOpType!_eq_getOpType opIn]; exact hType
  rw [OperationPtr.interpretCTree_def!, hType!] at h
  cases cfOp
  case call => exact absurd rfl notCall
  all_goals simp only [CTree.interpretOp', CTree.MayReturn.monadLift_iff, interpretOp'] at h
  all_goals simp only [OperationPtr.Verified, OperationPtr.verifyLocalInvariants,
    HasOpInfo.verifyLocalInvariants, OpCode.verifyLocalInvariants,
    ← OperationPtr.getOpType!_eq_getOpType, hType!] at opVerif
  case func | unreachable => simp [Riscv_Cf.interpretOp'] at h
  all_goals
    have hR : op.getNumResults! ctx.raw = 0 := by
      simp only [Riscv_Cf.verifyLocalInvariants, OperationPtr.verifyUnconditionalBranch] at opVerif
      first
        | exact OperationPtr.verifyTerminatorCounts_eq_ok (Except.ok_left_of_bind_ok opVerif)
        | exact OperationPtr.verifyTerminatorCounts_eq_ok
            (Except.ok_left_of_bind_ok (Except.ok_left_of_bind_ok opVerif))
    obtain rfl : vals = #[] := by
      simp only [Riscv_Cf.interpretOp'] at h
      (repeat' split at h) <;>
        first
          | (simp at h; done)
          | (simp only [Interp.pure_eq] at h; grind)
    exact ⟨by simp [OperationPtr.getResultTypes!.size_eq_getNumResults!, hR], by simp⟩

instance : ResultsConform (.riscv_cf .func) := ⟨OpCode.resultsConform_riscv_cf _ (by decide)⟩
instance : ResultsConform (.riscv_cf .branch) := ⟨OpCode.resultsConform_riscv_cf _ (by decide)⟩
instance : ResultsConform (.riscv_cf .beqz) := ⟨OpCode.resultsConform_riscv_cf _ (by decide)⟩
instance : ResultsConform (.riscv_cf .bnez) := ⟨OpCode.resultsConform_riscv_cf _ (by decide)⟩
instance : ResultsConform (.riscv_cf .beq) := ⟨OpCode.resultsConform_riscv_cf _ (by decide)⟩
instance : ResultsConform (.riscv_cf .bne) := ⟨OpCode.resultsConform_riscv_cf _ (by decide)⟩
instance : ResultsConform (.riscv_cf .blt) := ⟨OpCode.resultsConform_riscv_cf _ (by decide)⟩
instance : ResultsConform (.riscv_cf .bge) := ⟨OpCode.resultsConform_riscv_cf _ (by decide)⟩
instance : ResultsConform (.riscv_cf .bltu) := ⟨OpCode.resultsConform_riscv_cf _ (by decide)⟩
instance : ResultsConform (.riscv_cf .bgeu) := ⟨OpCode.resultsConform_riscv_cf _ (by decide)⟩
instance : ResultsConform (.riscv_cf .unreachable) := ⟨OpCode.resultsConform_riscv_cf _ (by decide)⟩
instance : ResultsConform (.riscv_cf .«return») := ⟨OpCode.resultsConform_riscv_cf _ (by decide)⟩

end Veir

end
