module

import all Veir.Passes.InstructionSelection.Proofs.RISCV64.Common
import all Veir.Dialects.RISCV.Interpreter
import all Veir.Data.GMIR_RISCV.Basic

open Veir.Data.GMIR Veir.Data.GMIR_RISCV

/-! Instruction-selection validity proofs: Integer shifts, including word and immediate forms. -/

namespace Veir

open Puddle
open _root_.CTree


attribute [local isel]
  Riscv.interpretOpCTree
  OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp' CTree.CanInterpretTo
  Riscv.interpretOp' Llvm.interpretOp' GMIR.interpretOp' GMIR_RISCV.interpretOp'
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

theorem gmirShl_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirShl_pattern := by
  simpIselSemantics
  intro s a b p _hverified h v hv w hw
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy, shiftAmount] <;>
    (try split) <;> simp_all -failIfUnchanged <;> veir_bv_decide

theorem gmirLshr_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirLshr_pattern := by
  simpIselSemantics
  intro s a b p _hverified h v hv w hw
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy, shiftAmount] <;>
    (try split) <;> simp_all -failIfUnchanged <;> veir_bv_decide

theorem gmirAshr_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirAshr_pattern := by
  simpIselSemantics
  intro s a b p _hverified h v hv w hw
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy, shiftAmount] <;>
    (try split) <;> simp_all -failIfUnchanged <;> veir_bv_decide

theorem gmirSlli_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirSlli_pattern := by
  simpIselSemantics
  intro s a ⟨c⟩ _hconstant value mem₀ mem₁ heval p _hverified hlegal hrange mem
  simp only [←Attribute.integerType_eq_of] at heval
  simp at heval
  obtain ⟨rfl, rfl⟩ := heval
  simp [isel, RuntimeValue.isRefinedBy]
  simp only [mkRISCVImm, RISCVImmediateProperties.immField]
  have hr : (decide (0 ≤ (BitVec.ofInt 64 c.value).toInt) && decide ((BitVec.ofInt 64 c.value).toInt ≤ 63)) = true := by
    simpa only [BitVec.toInt_ofInt] using hrange
  generalize BitVec.ofInt 64 c.value = bits at *
  intro v hv
  cases a <;> simp_all [shiftAmount] <;>
    (try split) <;> simp_all -failIfUnchanged <;> veir_bv_decide

theorem gmirSrli_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirSrli_pattern := by
  simpIselSemantics
  intro s a ⟨c⟩ _hconstant value mem₀ mem₁ heval p _hverified hlegal hrange mem
  simp only [←Attribute.integerType_eq_of] at heval
  simp at heval
  obtain ⟨rfl, rfl⟩ := heval
  simp [isel, RuntimeValue.isRefinedBy]
  simp only [mkRISCVImm, RISCVImmediateProperties.immField]
  have hr : (decide (0 ≤ (BitVec.ofInt 64 c.value).toInt) && decide ((BitVec.ofInt 64 c.value).toInt ≤ 63)) = true := by
    simpa only [BitVec.toInt_ofInt] using hrange
  generalize BitVec.ofInt 64 c.value = bits at *
  intro v hv
  cases a <;> simp_all [shiftAmount] <;>
    (try split) <;> simp_all -failIfUnchanged <;> veir_bv_decide

theorem gmirSrai_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirSrai_pattern := by
  simpIselSemantics
  intro s a ⟨c⟩ _hconstant value mem₀ mem₁ heval p _hverified hlegal hrange mem
  simp only [←Attribute.integerType_eq_of] at heval
  simp at heval
  obtain ⟨rfl, rfl⟩ := heval
  simp [isel, RuntimeValue.isRefinedBy]
  simp only [mkRISCVImm, RISCVImmediateProperties.immField]
  have hr : (decide (0 ≤ (BitVec.ofInt 64 c.value).toInt) && decide ((BitVec.ofInt 64 c.value).toInt ≤ 63)) = true := by
    simpa only [BitVec.toInt_ofInt] using hrange
  generalize BitVec.ofInt 64 c.value = bits at *
  intro v hv
  cases a <;> simp_all [shiftAmount] <;>
    (try split) <;> simp_all -failIfUnchanged <;> veir_bv_decide

theorem gmirRiscvSlliw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvSlliw_pattern := by
  simpIselSemantics [GMIR_RISCV.base]
  intro s a ⟨c⟩ _hconstant value mem₀ mem₁ heval props _hverified hrange mem
  simp only [←Attribute.integerType_eq_of] at heval
  simp at heval
  obtain ⟨rfl, rfl⟩ := heval
  simp [isel, RuntimeValue.isRefinedBy, mkRISCVImm, RISCVImmediateProperties.immField]
  have hr : (decide (0 ≤ (BitVec.ofInt 64 c.value).toInt) && decide ((BitVec.ofInt 64 c.value).toInt ≤ 31)) = true := by
    simpa only [BitVec.toInt_ofInt] using hrange
  generalize BitVec.ofInt 64 c.value = bits at *
  intro v hv
  cases a <;> simp_all -failIfUnchanged
  all_goals simp only [Data.GMIR_RISCV.wordShiftAmount, Data.LLVM.Int.trunc, Data.LLVM.Int.and, shiftAmount, Id.run, reduceIte, Bool.false_eq_true, Bool.false_and]
  all_goals (repeat' split) <;> simp_all -failIfUnchanged only [BitVec.ofNat_toNat] <;> veir_bv_decide

theorem gmirRiscvSrliw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvSrliw_pattern := by
  simpIselSemantics [GMIR_RISCV.base]
  intro s a ⟨c⟩ _hconstant value mem₀ mem₁ heval props _hverified hrange mem
  simp only [←Attribute.integerType_eq_of] at heval
  simp at heval
  obtain ⟨rfl, rfl⟩ := heval
  simp [isel, RuntimeValue.isRefinedBy, mkRISCVImm, RISCVImmediateProperties.immField]
  have hr : (decide (0 ≤ (BitVec.ofInt 64 c.value).toInt) && decide ((BitVec.ofInt 64 c.value).toInt ≤ 31)) = true := by
    simpa only [BitVec.toInt_ofInt] using hrange
  generalize BitVec.ofInt 64 c.value = bits at *
  intro v hv
  cases a <;> simp_all -failIfUnchanged
  all_goals simp only [Data.GMIR_RISCV.wordShiftAmount, Data.LLVM.Int.trunc, Data.LLVM.Int.and, shiftAmount, Id.run, reduceIte, Bool.false_eq_true, Bool.false_and]
  all_goals (repeat' split) <;> simp_all -failIfUnchanged only [BitVec.ofNat_toNat] <;> veir_bv_decide

theorem gmirRiscvSraiw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvSraiw_pattern := by
  simpIselSemantics [GMIR_RISCV.base]
  intro s a ⟨c⟩ _hconstant value mem₀ mem₁ heval props _hverified hrange mem
  simp only [←Attribute.integerType_eq_of] at heval
  simp at heval
  obtain ⟨rfl, rfl⟩ := heval
  simp [isel, RuntimeValue.isRefinedBy, mkRISCVImm, RISCVImmediateProperties.immField]
  have hr : (decide (0 ≤ (BitVec.ofInt 64 c.value).toInt) && decide ((BitVec.ofInt 64 c.value).toInt ≤ 31)) = true := by
    simpa only [BitVec.toInt_ofInt] using hrange
  generalize BitVec.ofInt 64 c.value = bits at *
  intro v hv
  cases a <;> simp_all -failIfUnchanged
  all_goals simp only [Data.GMIR_RISCV.wordShiftAmount, Data.LLVM.Int.trunc, Data.LLVM.Int.and, shiftAmount, Id.run, reduceIte, Bool.false_eq_true, Bool.false_and]
  all_goals (repeat' split) <;> simp_all -failIfUnchanged only [BitVec.ofNat_toNat] <;> veir_bv_decide

theorem gmirSlliuw_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirSlliuw_pattern false) := by
  simpIselSemantics
  intro s t a p _hzext value mem₀ mem₁ heval ⟨c⟩ hrange _hconstant other mem₂ mem₃ hc q _hverified hlegal mem
  simp only [←Attribute.integerType_eq_of] at heval hc
  simp at heval hc
  obtain ⟨rfl, rfl⟩ := heval
  obtain ⟨rfl, rfl⟩ := hc
  simp [isel, RuntimeValue.isRefinedBy, mkRISCVImm, RISCVImmediateProperties.immField]
  have hr : (decide (0 ≤ (BitVec.ofInt 64 c.value).toInt) && decide ((BitVec.ofInt 64 c.value).toInt ≤ 31)) = true := by
    simpa only [BitVec.toInt_ofInt] using hrange
  generalize BitVec.ofInt 64 c.value = bits at *
  intro v hv
  cases a <;> simp_all [shiftAmount] <;>
    (try split) <;> simp_all -failIfUnchanged <;> veir_bv_decide

theorem gmirSlliuw_masked_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirSlliuw_pattern true) := by
  simpIselSemantics
  intro s a ⟨m⟩ hmask _hmaskConstant maskValue mem₀ mem₁ hm p _hand value mem₂ mem₃ hand
    ⟨c⟩ hrange _hconstant other mem₄ mem₅ hc q _hverified hlegal mem
  simp only [decide_eq_true_eq] at hmask
  simp only [←Attribute.integerType_eq_of] at hm hc
  simp at hm hc
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨rfl, rfl⟩ := hc
  simp at hand
  obtain ⟨rfl, rfl⟩ := hand
  simp [isel, RuntimeValue.isRefinedBy, mkRISCVImm, RISCVImmediateProperties.immField]
  have hr : (decide (0 ≤ (BitVec.ofInt 64 c.value).toInt) && decide ((BitVec.ofInt 64 c.value).toInt ≤ 31)) = true := by
    simpa only [BitVec.toInt_ofInt] using hrange
  generalize BitVec.ofInt 64 c.value = bits at *
  intro v hv
  simp only [hmask]
  cases a <;> simp_all [shiftAmount, Data.LLVM.Int.and, Id.run] <;>
    (try split) <;> simp_all -failIfUnchanged <;> veir_bv_decide

theorem gmirRiscvSllw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvSllw_pattern := by
  simpIselSemantics [GMIR_RISCV.base]
  intro sign a b props _hverified v hv w hw
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals simp only [Data.GMIR_RISCV.wordShiftAmount, Data.LLVM.Int.trunc, Data.LLVM.Int.and, shiftAmount, Id.run, reduceIte, Bool.false_eq_true, Bool.false_and]
  all_goals (repeat' split) <;> simp_all -failIfUnchanged only [BitVec.ofNat_toNat] <;> veir_bv_decide

theorem gmirRiscvSrlw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvSrlw_pattern := by
  simpIselSemantics [GMIR_RISCV.base]
  intro sign a b props _hverified v hv w hw
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals simp only [Data.GMIR_RISCV.wordShiftAmount, Data.LLVM.Int.trunc, Data.LLVM.Int.and, shiftAmount, Id.run, reduceIte, Bool.false_eq_true, Bool.false_and]
  all_goals (repeat' split) <;> simp_all -failIfUnchanged only [BitVec.ofNat_toNat] <;> veir_bv_decide

theorem gmirRiscvSraw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvSraw_pattern := by
  simpIselSemantics [GMIR_RISCV.base]
  intro sign a b props _hverified v hv w hw
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals simp only [Data.GMIR_RISCV.wordShiftAmount, Data.LLVM.Int.trunc, Data.LLVM.Int.and, shiftAmount, Id.run, reduceIte, Bool.false_eq_true, Bool.false_and]
  all_goals (repeat' split) <;> simp_all -failIfUnchanged only [BitVec.ofNat_toNat] <;> veir_bv_decide

end Veir
