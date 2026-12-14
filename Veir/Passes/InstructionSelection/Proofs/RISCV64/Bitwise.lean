module

import all Veir.Passes.InstructionSelection.Proofs.RISCV64.Common
import all Veir.Dialects.RISCV.Interpreter

/-! Instruction-selection validity proofs: Boolean bitwise operations, including immediate and inverted operands. -/

namespace Veir

open Puddle
open _root_.CTree


attribute [local isel]
  Riscv.interpretOpCTree
  OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp' CTree.CanInterpretTo
  Riscv.interpretOp' Llvm.interpretOp' GMIR.interpretOp'
  Builtin.interpretOpCTree Llvm.interpretOpCTree GMIR.interpretOpCTree

attribute [local implicit_reducible] TypeAttr

/- Keep the register casts folded, so that the `isel` lemmas about them apply. -/
attribute [-simp]
  Builtin.interpretUnrealizedConversionCastCTree_reg_int
  Builtin.interpretUnrealizedConversionCastCTree_reg_byte
  Builtin.interpretUnrealizedConversionCastCTree_int_reg
  Builtin.interpretUnrealizedConversionCastCTree_byte_reg
  Builtin.interpretUnrealizedConversionCastCTree_reg_addr
  Builtin.interpretUnrealizedConversionCastCTree_addr_reg

theorem gmirAnd_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirAnd_pattern := by
  proveIselValid

theorem gmirOr_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirOr_pattern := by
  proveIselValid

theorem gmirXor_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirXor_pattern := by
  proveIselValid

theorem gmirAndi_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirAndi_pattern := by
  simpIselSemantics [←Attribute.integerType_eq_of]
  rintro s a ⟨c⟩ _verifiedConst p _verified legal range
  simp only [Bool.and_eq_true, decide_eq_true_eq] at range
  simp [isel]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals rw [mkRISCVImm_signExtend_12 c.value range.1 range.2]
  all_goals veir_bv_decide

theorem gmirOri_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirOri_pattern := by
  simpIselSemantics [←Attribute.integerType_eq_of]
  rintro s a ⟨c⟩ _verifiedConst p _verified legal range
  simp only [Bool.and_eq_true, decide_eq_true_eq] at range
  simp [isel]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals rw [mkRISCVImm_signExtend_12 c.value range.1 range.2]
  all_goals veir_bv_decide

theorem gmirXori_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirXori_pattern := by
  simpIselSemantics [←Attribute.integerType_eq_of]
  rintro s a ⟨c⟩ _verifiedConst p _verified legal range
  simp only [Bool.and_eq_true, decide_eq_true_eq] at range
  simp [isel]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals rw [mkRISCVImm_signExtend_12 c.value range.1 range.2]
  all_goals veir_bv_decide

theorem gmirZexth_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirZexth_pattern := by
  proveIselValid [←Attribute.integerType_eq_of]

theorem gmirZextw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirZextw_pattern := by
  proveIselValid [←Attribute.integerType_eq_of]

theorem gmirAndn_rhs_valid :
    Puddle.CTree.Pattern.Valid (gmirBinopNot_pattern .g_and .andn () false) := by
  proveIselValid [←Attribute.integerType_eq_of]

theorem gmirOrn_rhs_valid :
    Puddle.CTree.Pattern.Valid (gmirBinopNot_pattern .g_or .orn () false) := by
  proveIselValid [←Attribute.integerType_eq_of]

theorem gmirXnor_rhs_valid :
    Puddle.CTree.Pattern.Valid (gmirBinopNot_pattern .g_xor .xnor () false) := by
  proveIselValid [←Attribute.integerType_eq_of]

theorem gmirAndn_lhs_valid :
    Puddle.CTree.Pattern.Valid (gmirBinopNot_pattern .g_and .andn () true) := by
  proveIselValid [←Attribute.integerType_eq_of]

theorem gmirOrn_lhs_valid :
    Puddle.CTree.Pattern.Valid (gmirBinopNot_pattern .g_or .orn () true) := by
  proveIselValid [←Attribute.integerType_eq_of]

theorem gmirXnor_lhs_valid :
    Puddle.CTree.Pattern.Valid (gmirBinopNot_pattern .g_xor .xnor () true) := by
  proveIselValid [←Attribute.integerType_eq_of]

end Veir
