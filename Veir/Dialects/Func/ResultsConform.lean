module

public import Veir.Interpreter.ResultsConform

import all Veir.Interpreter.CTreeInterpreter
import all Veir.Interpreter.Basic
import all Veir.Dialects.Func.OpInfo
import all Veir.Verifier

public section

/-!
# The results of the `func` operations conform to their types

`func.return` is a terminator, which returns no results, and `func.func` fails. `func.call` returns
what its callee returns (a `CallE` effect), which nothing constrains, so it is excluded.
-/

namespace Veir

/-- The results of a CTree run of every `func` opcode but `func.call` conform to their types. -/
theorem OpCode.resultsConform_func (funcOp : Func) (notCall : funcOp ≠ .call) :
    OpCode.ResultsConform (.func funcOp) := by
  refine OpCode.resultsConform_def.mpr
    fun ctx op opIn hType opVerif operands mem conforms vals mem' act h => ?_
  have hType! : op.getOpType! ctx.raw = .func funcOp := by
    rw [OperationPtr.getOpType!_eq_getOpType opIn]; exact hType
  rw [OperationPtr.interpretCTree_def!, hType!] at h
  cases funcOp
  case call => exact absurd rfl notCall
  all_goals simp only [CTree.interpretOp', CTree.MayReturn.monadLift_iff] at h
  case «return» =>
    simp only [interpretOp', Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    simp only [OperationPtr.Verified, OperationPtr.verifyLocalInvariants,
      HasOpInfo.verifyLocalInvariants, OpCode.verifyLocalInvariants,
      ← OperationPtr.getOpType!_eq_getOpType, hType!, Func.verifyLocalInvariants] at opVerif
    have hR := OperationPtr.verifyTerminatorCounts_eq_ok (Except.ok_left_of_bind_ok opVerif)
    exact ⟨by simp [OperationPtr.getResultTypes!.size_eq_getNumResults!, hR], by simp⟩
  all_goals simp [interpretOp'] at h

instance : ResultsConform (.func .func) := ⟨OpCode.resultsConform_func _ (by decide)⟩
instance : ResultsConform (.func .return) := ⟨OpCode.resultsConform_func _ (by decide)⟩

end Veir

end
