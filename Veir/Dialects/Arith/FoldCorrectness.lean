module

public import Veir.Interfaces.FoldInterfaces.Correctness
import Veir.Interpreter.Refinement.Lemmas
import Veir.Data.LLVM.Int.Lemmas

import all Veir.GlobalOpInfo
import all Veir.Dialects.Arith.OpInfo

/-!
# Correctness of the `arith` fold table

Each theorem covers every successful lookup for a verified operation of its
opcode, with arbitrary known operands and properties.
-/

public section

namespace Veir
open Data

private theorem arith_addi_lookup
    (h : HasOpInfo.tryFold (OpCode.arith .addi) properties types known = some decisions) :
    (∃ left width, known = #[left, some (.int width (.val (0#width)))]) ∧
      decisions = #[.useOperand 0] := by
  simp only [HasOpInfo.tryFold, OpCode.tryFold, Arith.tryFold] at h
  grind [Array.toList_inj]

private theorem arith_addui_extended_lookup
    (h : HasOpInfo.tryFold (OpCode.arith .addui_extended) properties types known = some decisions) :
    (∃ left width, known = #[left, some (.int width (.val (0#width)))]) ∧
      decisions = #[.useOperand 0, .useConstant (.int 1 (.val 0))] := by
  simp only [HasOpInfo.tryFold, OpCode.tryFold, Arith.tryFold] at h
  grind [Array.toList_inj]

variable {ctx : WfIRContext OpCode} {op : OperationPtr}

/-- The verified arithmetic add-zero entry, including arbitrary overflow flags and poison inputs. -/
theorem Arith.tryFold_addi_correct (opType : op.getOpType! ctx.raw = .arith .addi) :
    FoldTable.CorrectAt ctx op := .of_verified fun _ verified => by
  have types : ∃ (type : TypeAttr) (bitwidth : Nat),
      op.getOperandTypes! ctx.raw = #[type, type] ∧
      op.getResultTypes! ctx.raw = #[type] ∧
      ∀ value : RuntimeValue, value.Conforms type ↔ ∃ v, value = .int bitwidth v := by
    cases hIndex : (op.getResultTypes! ctx.raw)[0]?.any (·.isa IndexType)
    · obtain ⟨type, hOperands, hResults⟩ := (verified.arith_addi opType hIndex).types
      exact ⟨.of IntegerType type, type.bitwidth, hOperands, hResults,
        fun _ => RuntimeValue.Conforms.integerType⟩
    · obtain ⟨hOperands, hResults⟩ := verified.arith_addi_index opType hIndex
      exact ⟨.of IndexType ⟨⟩, IndexType.bitwidth, hOperands, hResults,
        fun _ => RuntimeValue.Conforms.indexType⟩
  obtain ⟨type, bitwidth, hOperands, hResults, conforms⟩ := types
  apply FoldTable.correctAt_int_rhs hOperands conforms (fun width => .val (0#width))
    (decisions := #[.useOperand 0])
    (fun _ _ h => arith_addi_lookup (opType ▸ h))
  · grind [FoldDecision.HasType]
  · simp only [OperationPtr.interpret]
    rw [opType]
    simp [FoldDecision.resolveAll, FoldDecision.resolve, Veir.interpretOp', Arith.interpretOp',
      LLVM.Int.cast_self, LLVM.Int.add_zero, Interp.isRefinedBy]

/-- The extended-add entry refines both results, even when the unknown operand
is poison: its poison overflow flag may be replaced with concrete false. -/
theorem Arith.tryFold_addui_extended_correct
    (opType : op.getOpType! ctx.raw = .arith .addui_extended) :
    FoldTable.CorrectAt ctx op := .of_verified fun _ verified => by
  obtain ⟨type, carry, hCarry, hOperands, hResults⟩ := verified.arith_addui_extended opType
  apply FoldTable.correctAt_int_rhs hOperands (fun _ => RuntimeValue.Conforms.integerType)
    (fun width => .val (0#width))
    (decisions := #[.useOperand 0, .useConstant (.int 1 (.val 0))])
    (fun _ _ h => arith_addui_extended_lookup (opType ▸ h))
  · grind [FoldDecision.HasType]
  · simp only [OperationPtr.interpret]
    rw [opType]
    simp [FoldDecision.resolveAll, FoldDecision.resolve, Veir.interpretOp', Arith.interpretOp',
      LLVM.Int.cast_self, LLVM.Int.add_zero, Interp.isRefinedBy, OperationResult.isRefinedBy,
      RuntimeValue.isRefinedBy, LLVM.Int.uaddOverflowFlag_zero]

/-- Every `arith` fold table entry is correct. The case analysis is exhaustive:
adding a table entry without a proof breaks this theorem. -/
theorem Arith.tryFold_correct (opType : op.getOpType! ctx.raw = .arith arithOp) :
    FoldTable.CorrectAt ctx op := by
  by_cases hAddi : arithOp = .addi
  · exact Arith.tryFold_addi_correct (hAddi ▸ opType)
  by_cases hAddUiExtended : arithOp = .addui_extended
  · exact Arith.tryFold_addui_extended_correct (hAddUiExtended ▸ opType)
  apply FoldTable.CorrectAt.of_tryFold_none
  generalize op.getOpType! ctx.raw = opCode at *
  subst opType
  intro known
  generalize op.getProperties! ctx.raw (OpCode.arith arithOp) = properties
  simp only [HasOpInfo.tryFold, OpCode.tryFold, Arith.tryFold]
  split <;> simp_all

end Veir
