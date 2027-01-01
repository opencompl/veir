module

public import Veir.Interfaces.FoldInterfaces.Correctness
import Veir.Interpreter.Refinement.Lemmas
import Veir.Data.LLVM.Int.Lemmas

import all Veir.GlobalOpInfo
import all Veir.Dialects.LLVM.OpInfo

/-!
# Correctness of the `llvm` fold table

Each theorem covers every successful lookup for a verified operation of its
opcode, with arbitrary known operands and properties.
-/

public section

namespace Veir
open Data

private theorem llvm_add_lookup
    (h : HasOpInfo.tryFold (OpCode.llvm .add) properties types known = some decisions) :
    (∃ left width, known = #[left, some (.int width (.val (0#width)))]) ∧
      decisions = #[.useOperand 0] := by
  simp only [HasOpInfo.tryFold, OpCode.tryFold, Llvm.tryFold] at h
  grind [Array.toList_inj]

variable {ctx : WfIRContext OpCode} {op : OperationPtr}

/-- Verified LLVM add-zero is correct for every choice of overflow flags. -/
theorem Llvm.tryFold_add_correct (opType : op.getOpType! ctx.raw = .llvm .add) :
    FoldTable.CorrectAt ctx op := .of_verified fun _ verified => by
  obtain ⟨type, hOperands, hResults⟩ := (verified.llvm_add opType).types
  apply FoldTable.correctAt_int_rhs hOperands (fun _ => RuntimeValue.Conforms.integerType)
    (fun width => .val (0#width))
    (decisions := #[.useOperand 0])
    (fun _ _ h => llvm_add_lookup (opType ▸ h))
  · grind [FoldDecision.HasType]
  · simp only [OperationPtr.interpret]
    rw [opType]
    simp [FoldDecision.resolveAll, FoldDecision.resolve, Veir.interpretOp', Llvm.interpretOp',
      LLVM.Int.cast_self, LLVM.Int.add_zero, Interp.isRefinedBy]

/-- Every `llvm` fold table entry is correct. The case analysis is exhaustive:
adding a table entry without a proof breaks this theorem. -/
theorem Llvm.tryFold_correct (opType : op.getOpType! ctx.raw = .llvm llvmOp) :
    FoldTable.CorrectAt ctx op := by
  by_cases hAdd : llvmOp = .add
  · exact Llvm.tryFold_add_correct (hAdd ▸ opType)
  apply FoldTable.CorrectAt.of_tryFold_none
  generalize op.getOpType! ctx.raw = opCode at *
  subst opType
  intro known
  generalize op.getProperties! ctx.raw (OpCode.llvm llvmOp) = properties
  simp only [HasOpInfo.tryFold, OpCode.tryFold, Llvm.tryFold]
  split <;> simp_all

end Veir
