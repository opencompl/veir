module

public meta import Lean
public import Veir.Data.RISCV.Reg.Basic
public import Veir.Data.LLVM.Int.Basic
public import Veir.Data.LLVM.Ptr.Basic
public import Veir.Data.Casting
public import Veir.Data.GMIR.Basic
public import Veir.PatternRewriter.Puddle.CTreeValidityTactics
meta import Std.Tactic.BVDecide
meta import Std.Tactic.BVDecide.Reflect
meta import Veir.Meta.Tactic.PBVDecide
meta import all Lean.Meta.Tactic.BVDecide.Normalize.Enums
import all Veir.Data.RISCV.Reg.Basic
import all Veir.Data.RISCV.Reg.Lemmas
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Int.Lemmas
import all Veir.Data.LLVM.Int.Bitblast
import all Veir.Data.GMIR.Basic
import all Veir.Data.Casting
import all Veir.Passes.InstructionSelection.RISCV64
import all Veir.Passes.InstructionSelection.Common
import all Veir.Dialects.LLVM.OpInfo
import all Veir.Dialects.GMIR.OpInfo
import all Veir.Dialects.RISCV_Cf.OpInfo
import all Veir.Dialects.Builtin.OpInfo
import all Veir.GlobalOpInfo
import all Veir.Interpreter.CTreeInterpreter
import all Veir.Dialects.Builtin.Interpreter
import all Veir.Dialects.LLVM.Interpreter
import all Veir.Dialects.GMIR.Interpreter
import all Veir.Dialects.GMIR_RISCV.OpInfo
import all Veir.IR.Attribute
import all Veir.Dialects.RISCV.Properties
import all Veir.Passes.Legalization.RISCV64LegalizerInfo
import all Veir.Passes.Legalization.LegalizerInfo
import all Veir.Verifier
import all Veir.Dialects.RISCV.Interpreter
import all Veir.Data.GMIR_RISCV.Basic
import all Init.Data.Nat.Power2.Basic
import all Veir.Dialects.GMIR.Properties
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.Pointer.Basic
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Interpreter.CTree
import all Veir.Interpreter.MemoryLemmas
import all Veir.Dialects.RISCV.OpInfo
import all Veir.ForLean
import all Std.Data.ByteSlice
import all Init.Data.ByteArray.Extra
import all Veir.Interfaces.DataLayoutInterfaces
import all Veir.DataLayout.RISCV64
import all Init.Data.UInt.Basic
import all Init.Data.ByteArray.Basic
import all Veir.Passes.Legalization.RISCV64LegalizerInfoLemmas
import all Std.Data.ExtHashMap.Lemmas
import all Init.Data.Range.Polymorphic.Lemmas
import all Veir.Interpreter.Refinement.Basic
import all Veir.Data.LLVM.Ptr
import Veir.PatternRewriter.Puddle.Definitions
import Veir.PatternRewriter.Puddle.Validity
import Veir.Passes.InstructionSelection.Simp

/-!
# Correctness of the RISC-V 64-bit instruction-selection patterns

`Puddle.CTree.Pattern.Valid` proofs for the Puddle patterns of `isel-riscv64`
(`Veir.Passes.InstructionSelection.RISCV64`). A pattern that is built from a parameter is proven
at every instantiation the pass uses.

The patterns that are not proven yet are `gmirStore_pattern`, `gmirPtrAdd_pattern`,
`gmirPtrAddi_pattern`, `gmirPtrShAdd_pattern`, `gmirSmulh_pattern`, `gmirUmulh_pattern` and
`memIntrinsicCallPattern`. The rewrites of the pass that are not Puddle patterns (`getelementptr`,
split loads and stores, inlined memory intrinsics) have no `Pattern.Valid` statement.
-/

namespace Veir

open Puddle
open _root_.CTree

/- The patterns of the pass and the builders they use, tagged here so that the pass itself is
unchanged. -/
attribute [local isel_pattern]
  lowerUnary lowerBinary lowerRotate fshl64_pattern fshl32_pattern fshr64_pattern fshr32_pattern
  constant_pattern lowerRegCast trunc_pattern bitcast_pattern lowerLifetime
  gmirGlobalValue_pattern matchAddr addrMemProps lowerLoadOf lowerLoad lowerStoreOf lowerStore
  lowerFshConst lowerFshlGeneral lowerFshrGeneral gmirPoison_pattern gmirFreeze_pattern
  memIntrinsicCallPattern matchLegal gmirLoad_pattern gmirSelectZero_pattern
  gmirSelectZeroOfSetcc_pattern gmirSelect_pattern gmirAdd_pattern gmirSub_pattern
  gmirShl_pattern gmirLshr_pattern gmirAshr_pattern gmirTrunc_pattern gmirPtrIntCast_pattern
  gmirAnyext_pattern gmirAnyextOfReg_pattern lowerExt sext16_pattern sext32_pattern
  matchSextInReg sextInRegExt_pattern sextInRegShift_pattern zext16_pattern zext32_pattern
  gmirAnd_pattern gmirOr_pattern gmirXor_pattern createRegOp lowerBinaryImm gmirAddi_pattern
  gmirAndi_pattern matchConstant64 gmirAndMask_pattern gmirZexth_pattern gmirZextw_pattern
  gmirOri_pattern gmirXori_pattern gmirSlli_pattern gmirSrli_pattern gmirSrai_pattern
  gmirRiscvAddiw_pattern gmirRiscvSlliw_pattern gmirRiscvSrliw_pattern gmirRiscvSraiw_pattern
  gmirSingleBit_pattern gmirBseti_pattern gmirBinvi_pattern gmirBclri_pattern
  gmirBinopNot_pattern gmirOrcb_pattern gmirBexti_pattern matchZext32 gmirSlliuw_pattern
  gmirCpopw_pattern gmirMul_pattern gmirSmulh_pattern gmirUmulh_pattern gmirSdiv_pattern
  gmirUdiv_pattern gmirSrem_pattern gmirUrem_pattern gmirRiscvAddw_pattern gmirRiscvSubw_pattern
  gmirRiscvMulw_pattern gmirRiscvDivw_pattern gmirRiscvDivuw_pattern gmirRiscvRemuw_pattern
  gmirRiscvSllw_pattern gmirRiscvSrlw_pattern gmirRiscvSraw_pattern gmirRiscvClzw_pattern
  gmirRiscvCtzw_pattern gmirConstant_pattern gmirCtlz_pattern gmirCttz_pattern gmirCtpop_pattern
  gmirBswap_pattern gmirBrev8_pattern gmirBitreverse_pattern gmirSmax_pattern gmirSmin_pattern
  gmirUmax_pattern gmirUmin_pattern icmpEmitCmp icmpEmit gmirIcmp_pattern

/- The interpreters, and the `puddle` lemmas that open a matcher's quantifiers and a simulation.
The casts between registers and values are opened by their simulation lemmas, so the `puddle`
lemmas that unfold their interpreter are left out. -/
attribute [local isel]
  OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp' CTree.CanInterpretTo
  Riscv.interpretOp' Llvm.interpretOp' GMIR.interpretOp' GMIR_RISCV.interpretOp'
  Riscv.interpretOpCTree Builtin.interpretOpCTree Llvm.interpretOpCTree GMIR.interpretOpCTree
  TypeAttr.forall_of_eq_imp_iff IntegerType.forall_bitwidth_eq_implies_iff
  Sim.monadLift_right_iff Sim.bind_monadLift_left_iff CTree.Sim.pure_bind_choose_iff
  CTree.Sim.bind_interpretUnrealizedConversionCastCTree_reg_int_iff
  CTree.Sim.bind_interpretUnrealizedConversionCastCTree_reg_byte_iff
  CTree.Sim.bind_interpretUnrealizedConversionCastCTree_int_reg_iff
  CTree.Sim.bind_interpretUnrealizedConversionCastCTree_byte_reg_iff
  CTree.Sim.bind_interpretUnrealizedConversionCastCTree_reg_addr_iff
  CTree.Sim.bind_interpretUnrealizedConversionCastCTree_addr_reg_iff

/- Keep the register casts folded, so that the `isel` lemmas about them apply, and keep the
quantifiers over registers. -/
attribute [-simp]
  Builtin.interpretUnrealizedConversionCastCTree_reg_int
  Builtin.interpretUnrealizedConversionCastCTree_reg_byte
  Builtin.interpretUnrealizedConversionCastCTree_int_reg
  Builtin.interpretUnrealizedConversionCastCTree_byte_reg
  Builtin.interpretUnrealizedConversionCastCTree_reg_addr
  Builtin.interpretUnrealizedConversionCastCTree_addr_reg
  Data.RISCV.forall_val_eq

attribute [local implicit_reducible] TypeAttr

-- Realize enum encodings once, so sibling proof modules share the declarations
-- generated by `veir_bv_decide` instead of exporting conflicting copies.
run_meta do
  for enumType in [``GMIR, ``GMIR_RISCV, ``IntegerType.Signedness, ``Data.LLVM.IntPred] do
    discard <| Lean.Meta.Tactic.BVDecide.Normalize.getEnumToBitVecFor enumType
    discard <| Lean.Meta.Tactic.BVDecide.Normalize.getEqIffEnumToBitVecEqFor enumType
    discard <| Lean.Meta.Tactic.BVDecide.Normalize.getEnumToBitVecLeFor enumType

/-- A signed twelve-bit immediate round-trips through its instruction field. -/
theorem mkRISCVImm_signExtend_12 (value : Int)
    (lo : -2048 ≤ value.bmod (2 ^ 64)) (hi : value.bmod (2 ^ 64) ≤ 2047) :
    ((mkRISCVImm value).immField 12).signExtend 64 = BitVec.ofInt 64 value := by
  have hlo : (-2048#64).sle (BitVec.ofInt 64 value) := by
    simpa [BitVec.sle_iff_toInt_le] using lo
  have hhi : (BitVec.ofInt 64 value).sle 2047#64 := by
    simpa [BitVec.sle_iff_toInt_le] using hi
  simp only [mkRISCVImm, RISCVImmediateProperties.immField]
  generalize BitVec.ofInt 64 value = bits at hlo hhi ⊢
  veir_bv_decide

/-! ## Opening the validity goals -/

/-- Unfold an instruction-selection pattern (`isel_pattern`), resolving the choices it makes on its
arguments, and discharge the structural obligations (`simpPuddleValid`). -/
macro "simpIselPattern" : tactic => `(tactic| (
  simp +decide only [isel_pattern, ↓reduceIte]
  simpPuddleValid))

/-- Open the validity goal of an instruction-selection pattern, as for the combines:
`simpIselPattern`, then unfold the semantics of its operations (`isel`, to which each
proof file adds the interpreters locally, with the extra simp arguments). -/
syntax "simpIselSemantics" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| simpIselSemantics) => `(tactic| (
      simpIselPattern
      simp [isel]))
  | `(tactic| simpIselSemantics [$args,*]) => `(tactic| (
      simpIselPattern
      simp [isel, $args,*]))

/-- Prove the validity of a pattern whose created operations compute on the matched values
directly: open it, split each matched `Data.LLVM.Int` into poison and a value, and bit-blast. -/
syntax "proveIselValid" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| proveIselValid) => `(tactic| (
      simpIselSemantics
      intros
      (casesLocalsOf Data.LLVM.Int)
      all_goals simp_all [RuntimeValue.isRefinedBy]
      all_goals veir_bv_decide))
  | `(tactic| proveIselValid [$args,*]) => `(tactic| (
      simpIselSemantics [$args,*]
      intros
      (casesLocalsOf Data.LLVM.Int)
      all_goals simp_all [RuntimeValue.isRefinedBy]
      all_goals veir_bv_decide))

/-! ## Arithmetic -/

section Arithmetic

/-! Integer arithmetic and min/max operations. -/


theorem gmirAdd_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirAdd_pattern := by
  proveIselValid

theorem gmirSub_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirSub_pattern := by
  proveIselValid

theorem gmirAddi_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirAddi_pattern := by
  simpIselSemantics [←Attribute.integerType_eq_of]
  rintro signedness a ⟨property⟩ _verifiedConst
  simp [isel]
  intro p _verified legal lo hi x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals rw [mkRISCVImm_signExtend_12 property.value lo hi]
  all_goals veir_bv_decide

theorem gmirRiscvAddiw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvAddiw_pattern := by
  simpIselSemantics [←Attribute.integerType_eq_of, GMIR_RISCV.base]
  rintro signedness a ⟨property⟩ _verifiedConst
  simp [isel]
  intro p _verified lo hi x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals rw [mkRISCVImm_signExtend_12 property.value lo hi]
  all_goals have bridge := BitVec.setWidth_ofInt_32_64 property.value
  all_goals veir_bv_decide

theorem gmirMul_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirMul_pattern := by
  simpIselSemantics
  intro s a b p _verified legal x hx y hy
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals simp_all only [BitVec.mul_comm, implies_true, not_false_eq_true, not_true_eq_false, false_implies]

theorem gmirSdiv_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirSdiv_pattern := by
  simpIselSemantics
  intro s a b p _verified legal mem
  by_cases h : a.isSignedDivisionUB b = true <;> simp [h, isel]
  intro x hx y hy
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals first | solve | veir_bv_normalize; simp_all
                  | veir_bv_decide

theorem gmirUdiv_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirUdiv_pattern := by
  simpIselSemantics
  intro s a b p _verified legal mem
  by_cases h : b.isUnsignedDivisionUB = true <;> simp [h, isel]
  intro x hx y hy
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals first | solve | veir_bv_normalize; simp_all
                  | veir_bv_decide

theorem gmirSrem_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirSrem_pattern := by
  simpIselSemantics
  intro s a b p _verified legal mem
  by_cases h : a.isSignedDivisionUB b = true <;> simp [h, isel]
  intro x hx y hy
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals first | solve | veir_bv_normalize; simp_all
                  | veir_bv_decide

theorem gmirUrem_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirUrem_pattern := by
  simpIselSemantics
  intro s a b p _verified legal mem
  by_cases h : b.isUnsignedDivisionUB = true <;> simp [h, isel]
  intro x hx y hy
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals first | solve | veir_bv_normalize; simp_all
                  | veir_bv_decide

theorem gmirRiscvAddw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvAddw_pattern := by
  proveIselValid [GMIR_RISCV.base]

theorem gmirRiscvSubw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvSubw_pattern := by
  proveIselValid [GMIR_RISCV.base]

theorem gmirRiscvMulw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvMulw_pattern := by
  simpIselSemantics [GMIR_RISCV.base]
  intro s a b p _verified x hx y hy
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals simp -failIfUnchanged only [*]
  all_goals veir_bv_decide

theorem gmirRiscvDivw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvDivw_pattern := by
  simpIselSemantics [GMIR_RISCV.base]
  intro s a b p _verified mem
  by_cases h : (a.trunc 32 false false (by veir_bv_decide)).isSignedDivisionUB (b.trunc 32 false false (by veir_bv_decide)) = true <;> simp [h, isel]
  intro x hx y hy
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals simp -failIfUnchanged only [*]
  all_goals veir_bv_decide

theorem gmirRiscvDivuw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvDivuw_pattern := by
  simpIselSemantics [GMIR_RISCV.base]
  intro s a b p _verified mem
  by_cases h : (b.trunc 32 false false (by veir_bv_decide)).isUnsignedDivisionUB = true <;> simp [h, isel]
  intro x hx y hy
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals simp -failIfUnchanged only [*]
  all_goals veir_bv_decide

theorem gmirRiscvRemuw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvRemuw_pattern := by
  simpIselSemantics [GMIR_RISCV.base]
  intro s a b p _verified mem
  by_cases h : (b.trunc 32 false false (by veir_bv_decide)).isUnsignedDivisionUB = true <;> simp [h, isel]
  intro x hx y hy
  cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals simp -failIfUnchanged only [*]
  all_goals veir_bv_decide

theorem gmirSmax_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirSmax_pattern := by
  proveIselValid

theorem gmirSmin_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirSmin_pattern := by
  proveIselValid

theorem gmirUmax_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirUmax_pattern := by
  proveIselValid

theorem gmirUmin_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirUmin_pattern := by
  proveIselValid

end Arithmetic

/-! ## Bitwise operations -/

section Bitwise

/-! Boolean bitwise operations, including immediate and inverted operands. -/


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

end Bitwise

/-! ## Shifts -/

section Shifts

open Veir.Data.GMIR Veir.Data.GMIR_RISCV

/-! Integer shifts, including word and immediate forms. -/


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

end Shifts

/-! ## Rotates and funnel shifts -/

section Rotates


/- These raw interpreter witnesses use mismatched operand and result widths.
They do not satisfy `IsFromVerifiedOp` and therefore do not refute the
pattern-validity statements below. -/
theorem lowerFsh_width_counterexample (bw : Nat) (memory : MemoryState) :
    Llvm.interpretOp' .intr__fshl () #[TypeAttr.of IntegerType ⟨bw, .signless⟩]
      #[.int 8 (.val 1), .int 8 (.val 1), .int 8 (.val 0)] #[] memory .riscv64 =
        Interp.ok (#[RuntimeValue.int 8 (.val 1)], memory, none) ∧
    Llvm.interpretOp' .intr__fshr () #[TypeAttr.of IntegerType ⟨bw, .signless⟩]
      #[.int 8 (.val 1), .int 8 (.val 1), .int 8 (.val 0)] #[] memory .riscv64 =
        Interp.ok (#[RuntimeValue.int 8 (.val 1)], memory, none) := by
  have hl : Data.LLVM.Int.fshl (.val 1#8) (.val 1#8) (.val 0#8) = .val 1#8 := by
    veir_bv_decide
  have hr : Data.LLVM.Int.fshr (.val 1#8) (.val 1#8) (.val 0#8) = .val 1#8 := by
    veir_bv_decide
  simp [Llvm.interpretOp', hl, hr]

/-- Every result of the emitted final cast has the wrong width for this source. -/
theorem lowerFsh_width_simulation_counterexample (bw : Nat) (hbw : bw = 32 ∨ bw = 64)
    (target : Data.LLVM.Int bw) (memory : MemoryState) :
    ¬ CTree.Sim
      (fun (target source : Array RuntimeValue × MemoryState × Option ControlFlowAction) =>
        OperationResult.isRefinedBy source target)
      (pure (#[.int bw target], memory, none) : FunctionTree _)
      (pure (#[.int 8 (.val 1)], memory, none) : FunctionTree _) := by
  rcases hbw with rfl | rfl <;>
    simp [OperationResult.isRefinedBy, RuntimeValue.arrayIsRefinedBy, RuntimeValue.isRefinedBy]

/-- Both the direct constant and the constant-through-truncation match can supply i8 zero. -/
theorem lowerFsh_constant_match_counterexample (memory : MemoryState) :
    GMIR.interpretOp' .g_constant
      { value := { value := 0, type := ⟨8, .signless⟩ } } #[TypeAttr.of IntegerType ⟨8, .signless⟩]
      #[] #[] memory = Interp.ok (#[.int 8 (.val 0)], memory, none) ∧
    GMIR.interpretOp' .g_trunc { nsw := false, nuw := false }
      #[TypeAttr.of IntegerType ⟨8, .signless⟩] #[.int 16 (.val 0)] #[] memory =
        Interp.ok (#[.int 8 (.val 0)], memory, none) := by
  constructor
  · rfl
  · rfl

theorem fshl64_pattern_valid :
    Puddle.CTree.Pattern.Valid fshl64_pattern := by
  proveIselValid

theorem fshl32_pattern_valid :
    Puddle.CTree.Pattern.Valid fshl32_pattern := by
  proveIselValid

theorem fshr64_pattern_valid :
    Puddle.CTree.Pattern.Valid fshr64_pattern := by
  proveIselValid

theorem fshr32_pattern_valid :
    Puddle.CTree.Pattern.Valid fshr32_pattern := by
  proveIselValid

private theorem narrow_ofInt (v : Int) (k : Nat) (hk : k ≤ 64) :
    (BitVec.ofInt 64 v).setWidth k = BitVec.ofInt k v := by
  rw [←BitVec.signExtend_eq_setWidth_of_le _ hk]
  change BitVec.ofInt k (BitVec.ofInt 64 v).toInt = BitVec.ofInt k v
  rw [←BitVec.toInt_inj]
  simp only [BitVec.toInt_ofInt]
  exact Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 hk)
private theorem ofInt_emod_pow (v : Int) (k : Nat) :
    BitVec.ofInt k (v % (2^k : Nat)) = BitVec.ofInt k v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, Int.emod_emod]
private theorem rotate_field {w k : Nat} (bits : BitVec w) (hk : k ≤ 64) (hw : k ≤ w) :
    ({value := BitVec.ofInt 64 (bits.toInt % (2^k : Nat))} : RISCVImmediateProperties).immField k =
      bits.setWidth k := by
  simp only [RISCVImmediateProperties.immField, narrow_ofInt _ _ hk, ofInt_emod_pow]
  change bits.signExtend k = bits.setWidth k
  exact BitVec.signExtend_eq_setWidth_of_le _ hw
private theorem rotate_left_field {w k : Nat} (bits : BitVec w) (hk : k ≤ 64) (hw : k ≤ w) :
    ({value := BitVec.ofInt 64 (-(bits.toInt % (2^k : Nat)) % (2^k : Nat))} : RISCVImmediateProperties).immField k =
      -bits.setWidth k := by
  simp only [RISCVImmediateProperties.immField, narrow_ofInt _ _ hk, ofInt_emod_pow,
    BitVec.ofInt_neg]
  change -bits.signExtend k = -bits.setWidth k
  rw [BitVec.signExtend_eq_setWidth_of_le _ hw]

/-- Recover the operand types from a verified same-type ternary operation. -/
private theorem ternaryOperandTypes (tx ty tz : TypeAttr) (out : IntegerType)
    (h : ∃ t : IntegerType,
      #[tx, ty, tz] = #[TypeAttr.of IntegerType t, TypeAttr.of IntegerType t, TypeAttr.of IntegerType t] ∧
      #[TypeAttr.of IntegerType out] = #[TypeAttr.of IntegerType t]) :
    tx = TypeAttr.of IntegerType out ∧ ty = TypeAttr.of IntegerType out ∧
      tz = TypeAttr.of IntegerType out := by
  obtain ⟨t, ho, hr⟩ := h
  have ht : t = out := IsTypeAttr.of_injective (by
    simpa using (congrArg (fun a : Array TypeAttr => a[0]!) hr).symm)
  cases ht
  exact ⟨by simpa using congrArg (fun a : Array TypeAttr => a[0]!) ho,
    by simpa using congrArg (fun a : Array TypeAttr => a[1]!) ho,
    by simpa using congrArg (fun a : Array TypeAttr => a[2]!) ho⟩

theorem fshrConst64_valid :
    Puddle.CTree.Pattern.Valid (lowerFshConst false 64) := by
  simpIselSemantics
  intro valTy amtTy sign a ha cp _hConstant b mem₀ mem₁ hb p hVerified
  obtain ⟨rfl, _, hamt⟩ := ternaryOperandTypes valTy valTy (TypeAttr.of IntegerType amtTy)
    ⟨64, sign⟩ (IsFromVerifiedOp.llvm_fshr_types (props := p) hVerified)
  have hamt' : amtTy = ⟨64, sign⟩ := IsTypeAttr.of_injective hamt
  cases hamt'
  simp [isel] at ha
  obtain ⟨a, rfl⟩ := ha
  simp [isel, ←Attribute.integerType_eq_of] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp [isel, ←Attribute.integerType_eq_of]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals have hfield := rotate_field (k := 6) (BitVec.ofInt 64 cp.value.value) (by veir_bv_decide) (by veir_bv_decide)
  all_goals simp only [BitVec.toInt_ofInt, Nat.reducePow, Int.cast_ofNat_Int] at hfield
  all_goals rw [hfield]
  all_goals simp -failIfUnchanged only [*]
  all_goals veir_bv_decide

theorem fshrConst32_valid :
    Puddle.CTree.Pattern.Valid (lowerFshConst false 32) := by
  simpIselSemantics
  intro valTy amtTy sign a ha cp _hConstant b mem₀ mem₁ hb p hVerified
  obtain ⟨rfl, _, hamt⟩ := ternaryOperandTypes valTy valTy (TypeAttr.of IntegerType amtTy)
    ⟨32, sign⟩ (IsFromVerifiedOp.llvm_fshr_types (props := p) hVerified)
  have hamt' : amtTy = ⟨32, sign⟩ := IsTypeAttr.of_injective hamt
  cases hamt'
  simp [isel] at ha
  obtain ⟨a, rfl⟩ := ha
  simp [isel, ←Attribute.integerType_eq_of] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp [isel, ←Attribute.integerType_eq_of]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals have hfield := rotate_field (k := 5) (BitVec.ofInt 32 cp.value.value) (by veir_bv_decide) (by veir_bv_decide)
  all_goals simp only [BitVec.toInt_ofInt, Nat.reducePow, Int.cast_ofNat_Int] at hfield
  all_goals rw [hfield]
  all_goals simp -failIfUnchanged only [*]
  all_goals veir_bv_decide

theorem fshrConst32Trunc_valid :
    Puddle.CTree.Pattern.Valid (lowerFshConst false 32 true) := by
  simpIselSemantics
  intro valTy amtTy sign a ha cp _hConstant b mem₀ mem₁ hb truncTy tp _hTrunc c mem₂ mem₃ hc p hVerified
  obtain ⟨rfl, _, hamt⟩ := ternaryOperandTypes valTy valTy (TypeAttr.of IntegerType truncTy)
    ⟨32, sign⟩ (IsFromVerifiedOp.llvm_fshr_types (props := p) hVerified)
  have htrunc : truncTy = ⟨32, sign⟩ := IsTypeAttr.of_injective hamt
  cases htrunc
  simp [isel] at ha
  obtain ⟨a, rfl⟩ := ha
  simp [isel, ←Attribute.integerType_eq_of] at hb
  obtain ⟨rfl, rfl⟩ := hb
  by_cases hwidth : amtTy.bitwidth ≤ 32
  · simp [isel, ←Attribute.integerType_eq_of, hwidth] at hc
  · simp [isel, ←Attribute.integerType_eq_of, hwidth] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp [isel, ←Attribute.integerType_eq_of]
    intro x hx
    cases a <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals veir_bv_normalize
    all_goals simp -failIfUnchanged only [not_true_eq_false, false_implies, not_false_eq_true, true_implies]
    all_goals
      have hw : 5 ≤ amtTy.bitwidth := Nat.le_trans (by veir_bv_decide : 5 ≤ 32)
        (Nat.le_of_lt (Nat.lt_of_not_ge hwidth))
      have hfield := rotate_field (k := 5) (BitVec.ofInt amtTy.bitwidth cp.value.value) (by veir_bv_decide) hw
      simp only [BitVec.toInt_ofInt, Nat.reducePow, Int.cast_ofNat_Int] at hfield
      rw [hfield]
      rw [← BitVec.setWidth_setWidth_of_le (BitVec.ofInt amtTy.bitwidth cp.value.value) (by veir_bv_decide : 5 ≤ 32)]
      intro _ _
      generalize BitVec.setWidth 32 (BitVec.ofInt amtTy.bitwidth cp.value.value) = bits
      simp -failIfUnchanged only [*]
      veir_bv_decide

theorem fshlConst64_valid :
    Puddle.CTree.Pattern.Valid (lowerFshConst true 64) := by
  simpIselSemantics
  intro valTy amtTy sign a ha cp _hConstant b mem₀ mem₁ hb p hVerified
  obtain ⟨rfl, _, hamt⟩ := ternaryOperandTypes valTy valTy (TypeAttr.of IntegerType amtTy)
    ⟨64, sign⟩ (IsFromVerifiedOp.llvm_fshl_types (props := p) hVerified)
  have hamt' : amtTy = ⟨64, sign⟩ := IsTypeAttr.of_injective hamt
  cases hamt'
  simp [isel] at ha
  obtain ⟨a, rfl⟩ := ha
  simp [isel, ←Attribute.integerType_eq_of] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp [isel, ←Attribute.integerType_eq_of]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals have hfield := rotate_left_field (k := 6) (BitVec.ofInt 64 cp.value.value) (by veir_bv_decide) (by veir_bv_decide)
  all_goals simp only [BitVec.toInt_ofInt, Nat.reducePow, Int.cast_ofNat_Int] at hfield
  all_goals rw [hfield]
  all_goals simp -failIfUnchanged only [*]
  all_goals veir_bv_decide

theorem fshlConst32_valid :
    Puddle.CTree.Pattern.Valid (lowerFshConst true 32) := by
  simpIselSemantics
  intro valTy amtTy sign a ha cp _hConstant b mem₀ mem₁ hb p hVerified
  obtain ⟨rfl, _, hamt⟩ := ternaryOperandTypes valTy valTy (TypeAttr.of IntegerType amtTy)
    ⟨32, sign⟩ (IsFromVerifiedOp.llvm_fshl_types (props := p) hVerified)
  have hamt' : amtTy = ⟨32, sign⟩ := IsTypeAttr.of_injective hamt
  cases hamt'
  simp [isel] at ha
  obtain ⟨a, rfl⟩ := ha
  simp [isel, ←Attribute.integerType_eq_of] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp [isel, ←Attribute.integerType_eq_of]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals have hfield := rotate_left_field (k := 5) (BitVec.ofInt 32 cp.value.value) (by veir_bv_decide) (by veir_bv_decide)
  all_goals simp only [BitVec.toInt_ofInt, Nat.reducePow, Int.cast_ofNat_Int] at hfield
  all_goals rw [hfield]
  all_goals simp -failIfUnchanged only [*]
  all_goals veir_bv_decide

theorem fshlConst32Trunc_valid :
    Puddle.CTree.Pattern.Valid (lowerFshConst true 32 true) := by
  simpIselSemantics
  intro valTy amtTy sign a ha cp _hConstant b mem₀ mem₁ hb truncTy tp _hTrunc c mem₂ mem₃ hc p hVerified
  obtain ⟨rfl, _, hamt⟩ := ternaryOperandTypes valTy valTy (TypeAttr.of IntegerType truncTy)
    ⟨32, sign⟩ (IsFromVerifiedOp.llvm_fshl_types (props := p) hVerified)
  have htrunc : truncTy = ⟨32, sign⟩ := IsTypeAttr.of_injective hamt
  cases htrunc
  simp [isel] at ha
  obtain ⟨a, rfl⟩ := ha
  simp [isel, ←Attribute.integerType_eq_of] at hb
  obtain ⟨rfl, rfl⟩ := hb
  by_cases hwidth : amtTy.bitwidth ≤ 32
  · simp [isel, ←Attribute.integerType_eq_of, hwidth] at hc
  · simp [isel, ←Attribute.integerType_eq_of, hwidth] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp [isel, ←Attribute.integerType_eq_of]
    intro x hx
    cases a <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals veir_bv_normalize
    all_goals simp -failIfUnchanged only [not_true_eq_false, false_implies, not_false_eq_true, true_implies]
    all_goals
      have hw : 5 ≤ amtTy.bitwidth := Nat.le_trans (by veir_bv_decide : 5 ≤ 32)
        (Nat.le_of_lt (Nat.lt_of_not_ge hwidth))
      have hfield := rotate_left_field (k := 5) (BitVec.ofInt amtTy.bitwidth cp.value.value) (by veir_bv_decide) hw
      simp only [BitVec.toInt_ofInt, Nat.reducePow, Int.cast_ofNat_Int] at hfield
      rw [hfield]
      rw [← BitVec.setWidth_setWidth_of_le (BitVec.ofInt amtTy.bitwidth cp.value.value) (by veir_bv_decide : 5 ≤ 32)]
      intro _ _
      generalize BitVec.setWidth 32 (BitVec.ofInt amtTy.bitwidth cp.value.value) = bits
      simp -failIfUnchanged only [*]
      veir_bv_decide

theorem fshlGeneral64_valid :
    Puddle.CTree.Pattern.Valid (lowerFshlGeneral 64) := by
  simpIselSemantics
  intro tx ty tz sign a ha b hb c hc p hVerified
  obtain ⟨rfl, rfl, rfl⟩ := ternaryOperandTypes tx ty tz ⟨64, sign⟩
    (IsFromVerifiedOp.llvm_fshl_types (props := p) hVerified)
  simp [isel] at ha hb hc
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨c, rfl⟩ := hc
  simp [isel]
  intro x hx y hy z hz
  cases a <;> cases b <;> cases c <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals simp -failIfUnchanged only [RISCVImmediateProperties.immField]
  all_goals veir_bv_decide

theorem fshlGeneral32_valid :
    Puddle.CTree.Pattern.Valid (lowerFshlGeneral 32) := by
  simpIselSemantics
  intro tx ty tz sign a ha b hb c hc p hVerified
  obtain ⟨rfl, rfl, rfl⟩ := ternaryOperandTypes tx ty tz ⟨32, sign⟩
    (IsFromVerifiedOp.llvm_fshl_types (props := p) hVerified)
  simp [isel] at ha hb hc
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨c, rfl⟩ := hc
  simp [isel]
  intro x hx y hy z hz
  cases a <;> cases b <;> cases c <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals simp -failIfUnchanged only [RISCVImmediateProperties.immField]
  all_goals veir_bv_decide

theorem fshrGeneral64_valid :
    Puddle.CTree.Pattern.Valid (lowerFshrGeneral 64) := by
  simpIselSemantics
  intro tx ty tz sign a ha b hb c hc p hVerified
  obtain ⟨rfl, rfl, rfl⟩ := ternaryOperandTypes tx ty tz ⟨64, sign⟩
    (IsFromVerifiedOp.llvm_fshr_types (props := p) hVerified)
  simp [isel] at ha hb hc
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨c, rfl⟩ := hc
  simp [isel]
  intro x hx y hy z hz
  cases a <;> cases b <;> cases c <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals simp -failIfUnchanged only [RISCVImmediateProperties.immField]
  all_goals veir_bv_decide

theorem fshrGeneral32_valid :
    Puddle.CTree.Pattern.Valid (lowerFshrGeneral 32) := by
  simpIselSemantics
  intro tx ty tz sign a ha b hb c hc p hVerified
  obtain ⟨rfl, rfl, rfl⟩ := ternaryOperandTypes tx ty tz ⟨32, sign⟩
    (IsFromVerifiedOp.llvm_fshr_types (props := p) hVerified)
  simp [isel] at ha hb hc
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨c, rfl⟩ := hc
  simp [isel]
  intro x hx y hy z hz
  cases a <;> cases b <;> cases c <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals simp -failIfUnchanged only [RISCVImmediateProperties.immField]
  all_goals veir_bv_decide

end Rotates

/-! ## Bit manipulation -/

section BitManipulation

open Veir.Data.GMIR Veir.Data.GMIR_RISCV

/-! Single-bit operations, byte combining, bit counting, and bit reversal. -/


/-- The recognized power of two is exactly the mask named by the emitted bit index. -/
private theorem singleSetBit_mask {x : BitVec 64} {imm : Int}
    (h : singleSetBit x = some imm) : x = 1#64 <<< ((mkRISCVImm imm).immField 6) := by
  dsimp only [singleSetBit] at h
  split at h
  · contradiction
  · rename_i hn
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, Decidable.not_not] at hn
    obtain ⟨i, hi⟩ := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mp hn
    have plt : 2^i < 2^64 := hi ▸ x.isLt
    have ilt : i < 64 := (Nat.pow_lt_pow_iff_right (by veir_bv_decide)).mp plt
    simp [hi, Nat.log2_two_pow] at h
    subst imm
    apply BitVec.eq_of_toNat_eq
    simpa [mkRISCVImm, RISCVImmediateProperties.immField, BitVec.shiftLeft_eq',
      BitVec.toNat_shiftLeft, BitVec.ofInt_natCast, hi, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt ilt] using (Nat.mod_eq_of_lt plt).symm

private theorem singleBitImm_mask {complement : Bool} {c imm : Int}
    (h : singleBitImm? complement c = some imm) :
    (if complement then ~~~(BitVec.ofInt 64 c) else BitVec.ofInt 64 c) =
      1#64 <<< ((mkRISCVImm imm).immField 6) := by
  dsimp only [singleBitImm?] at h
  split at h
  · contradiction
  · simp only [BitVec.ofInt_toInt] at h
    exact singleSetBit_mask h

theorem gmirBseti_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirBseti_pattern := by
  simpIselSemantics [←Attribute.integerType_eq_of]
  rintro ss a ⟨c⟩ accepted verifiedConstant p verifiedRoot legal
  obtain ⟨imm, himm⟩ := Option.isSome_iff_exists.mp accepted
  have mask := singleBitImm_mask himm
  simp only [Bool.false_eq_true, ite_false] at mask
  simp [isel, himm]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_decide

theorem gmirBinvi_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirBinvi_pattern := by
  simpIselSemantics [←Attribute.integerType_eq_of]
  rintro ss a ⟨c⟩ accepted verifiedConstant p verifiedRoot legal
  obtain ⟨imm, himm⟩ := Option.isSome_iff_exists.mp accepted
  have mask := singleBitImm_mask himm
  simp only [Bool.false_eq_true, ite_false] at mask
  simp [isel, himm]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_decide

theorem gmirBclri_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirBclri_pattern := by
  simpIselSemantics [←Attribute.integerType_eq_of]
  rintro ss a ⟨c⟩ accepted verifiedConstant p verifiedRoot legal
  obtain ⟨imm, himm⟩ := Option.isSome_iff_exists.mp accepted
  have mask := singleBitImm_mask himm
  simp only [ite_true] at mask
  simp [isel, himm]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_decide

theorem gmirOrcb_0_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirOrcb_pattern 0) := by
  simpIselSemantics
  simp [←Attribute.integerType_eq_of]
  rintro s a ⟨⟨c,ct⟩⟩ hc verifiedMask _ verifiedAnd
    ⟨⟨sh,sht⟩⟩ hs verifiedShiftAmount p verifiedShift q verifiedRoot h m
  simp only [decide_eq_true_eq] at hc hs
  simp [hc, hs, isel]
  cases a <;> simp_all -failIfUnchanged
    [RuntimeValue.isRefinedBy, Data.LLVM.Int.and, shiftAmount, orcbMaskBV, Id.run]
  all_goals try intro v hv
  all_goals simp_all -failIfUnchanged [Data.RISCV.val_orcb]
  all_goals veir_bv_decide

theorem gmirOrcb_1_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirOrcb_pattern 1) := by
  simpIselSemantics
  simp [←Attribute.integerType_eq_of]
  rintro s a ⟨⟨c,ct⟩⟩ hc verifiedMask _ verifiedAnd
    ⟨⟨sh,sht⟩⟩ hs verifiedShiftAmount p verifiedShift
    ⟨⟨shr,shrt⟩⟩ hshr verifiedRightAmount q verifiedRightShift r verifiedRoot h m
  simp only [decide_eq_true_eq] at hc hs hshr
  simp [hc, hs, hshr, isel]
  cases a <;> simp_all -failIfUnchanged
    [RuntimeValue.isRefinedBy, Data.LLVM.Int.and, shiftAmount, orcbMaskBV, Id.run]
  all_goals try intro v hv
  all_goals simp_all -failIfUnchanged [Data.RISCV.val_orcb]
  all_goals veir_bv_decide

theorem gmirOrcb_2_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirOrcb_pattern 2) := by
  simpIselSemantics
  simp [←Attribute.integerType_eq_of]
  rintro s a ⟨⟨c,ct⟩⟩ hc verifiedMask _ verifiedAnd
    ⟨⟨sh,sht⟩⟩ hs verifiedShiftAmount p verifiedShift
    ⟨⟨shr,shrt⟩⟩ hshr verifiedRightAmount q verifiedRightShift r verifiedRoot h m
  simp only [decide_eq_true_eq] at hc hs hshr
  simp [hc, hs, hshr, isel]
  cases a <;> simp_all -failIfUnchanged
    [RuntimeValue.isRefinedBy, Data.LLVM.Int.and, shiftAmount, orcbMaskBV, Id.run]
  all_goals try intro v hv
  all_goals simp_all -failIfUnchanged [Data.RISCV.val_orcb]
  all_goals veir_bv_decide

theorem gmirOrcb_3_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirOrcb_pattern 3) := by
  simpIselSemantics
  simp [←Attribute.integerType_eq_of]
  rintro s a ⟨⟨c,ct⟩⟩ hc verifiedMask _ verifiedAnd
    ⟨⟨sh,sht⟩⟩ hs verifiedShiftAmount p verifiedShift
    ⟨⟨shr,shrt⟩⟩ hshr verifiedRightAmount q verifiedRightShift r verifiedRoot h m
  simp only [decide_eq_true_eq] at hc hs hshr
  simp [hc, hs, hshr, isel]
  cases a <;> simp_all -failIfUnchanged
    [RuntimeValue.isRefinedBy, Data.LLVM.Int.and, shiftAmount, orcbMaskBV, Id.run]
  all_goals try intro v hv
  all_goals simp_all -failIfUnchanged [Data.RISCV.val_orcb]
  all_goals veir_bv_decide

theorem gmirOrcb_4_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirOrcb_pattern 4) := by
  simpIselSemantics
  simp [←Attribute.integerType_eq_of]
  rintro s a ⟨⟨c,ct⟩⟩ hc verifiedMask _ verifiedAnd
    ⟨⟨sh,sht⟩⟩ hs verifiedShiftAmount p verifiedShift
    ⟨⟨shr,shrt⟩⟩ hshr verifiedRightAmount q verifiedRightShift r verifiedRoot h m
  simp only [decide_eq_true_eq] at hc hs hshr
  simp [hc, hs, hshr, isel]
  cases a <;> simp_all -failIfUnchanged
    [RuntimeValue.isRefinedBy, Data.LLVM.Int.and, shiftAmount, orcbMaskBV, Id.run]
  all_goals try intro v hv
  all_goals simp_all -failIfUnchanged [Data.RISCV.val_orcb]
  all_goals veir_bv_decide

theorem gmirOrcb_5_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirOrcb_pattern 5) := by
  simpIselSemantics
  simp [←Attribute.integerType_eq_of]
  rintro s a ⟨⟨c,ct⟩⟩ hc verifiedMask _ verifiedAnd
    ⟨⟨sh,sht⟩⟩ hs verifiedShiftAmount p verifiedShift
    ⟨⟨shr,shrt⟩⟩ hshr verifiedRightAmount q verifiedRightShift r verifiedRoot h m
  simp only [decide_eq_true_eq] at hc hs hshr
  simp [hc, hs, hshr, isel]
  cases a <;> simp_all -failIfUnchanged
    [RuntimeValue.isRefinedBy, Data.LLVM.Int.and, shiftAmount, orcbMaskBV, Id.run]
  all_goals try intro v hv
  all_goals simp_all -failIfUnchanged [Data.RISCV.val_orcb]
  all_goals veir_bv_decide

theorem gmirOrcb_6_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirOrcb_pattern 6) := by
  simpIselSemantics
  simp [←Attribute.integerType_eq_of]
  rintro s a ⟨⟨c,ct⟩⟩ hc verifiedMask _ verifiedAnd
    ⟨⟨sh,sht⟩⟩ hs verifiedShiftAmount p verifiedShift
    ⟨⟨shr,shrt⟩⟩ hshr verifiedRightAmount q verifiedRightShift r verifiedRoot h m
  simp only [decide_eq_true_eq] at hc hs hshr
  simp [hc, hs, hshr, isel]
  cases a <;> simp_all -failIfUnchanged
    [RuntimeValue.isRefinedBy, Data.LLVM.Int.and, shiftAmount, orcbMaskBV, Id.run]
  all_goals try intro v hv
  all_goals simp_all -failIfUnchanged [Data.RISCV.val_orcb]
  all_goals veir_bv_decide

theorem gmirOrcb_7_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirOrcb_pattern 7) := by
  simpIselSemantics
  simp [←Attribute.integerType_eq_of]
  rintro s a ⟨⟨c,ct⟩⟩ hc verifiedMask _ verifiedAnd
    ⟨⟨sh,sht⟩⟩ hs verifiedShiftAmount p verifiedShift
    ⟨⟨shr,shrt⟩⟩ hshr verifiedRightAmount q verifiedRightShift r verifiedRoot h m
  simp only [decide_eq_true_eq] at hc hs hshr
  simp [hc, hs, hshr, isel]
  cases a <;> simp_all -failIfUnchanged
    [RuntimeValue.isRefinedBy, Data.LLVM.Int.and, shiftAmount, orcbMaskBV, Id.run]
  all_goals try intro v hv
  all_goals simp_all -failIfUnchanged [Data.RISCV.val_orcb]
  all_goals veir_bv_decide

theorem gmirBexti_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirBexti_pattern := by
  simpIselSemantics
  simp [←Attribute.integerType_eq_of]
  rintro s a ⟨⟨c, ct⟩⟩ hc verifiedShiftAmount p verifiedShift
    ⟨⟨one, onety⟩⟩ hone verifiedOne q verifiedRoot h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc hone
  have hlo : (0#64).sle (BitVec.ofInt 64 c) := by
    simpa [BitVec.sle_iff_toInt_le] using hc.1
  have hhi : (BitVec.ofInt 64 c).sle 63#64 := by
    simpa [BitVec.sle_iff_toInt_le] using hc.2
  simp [hone, isel, mkRISCVImm, RISCVImmediateProperties.immField]
  generalize BitVec.ofInt 64 c = bits at hlo hhi ⊢
  have hltBV : bits.ult 64#64 := by veir_bv_decide
  have hlt : bits.toNat < 64 := by
    simpa [BitVec.ult_iff_toNat_lt] using hltBV
  simp [shiftAmount, hlt]
  cases a <;> simp_all -failIfUnchanged [RuntimeValue.isRefinedBy]
  all_goals veir_bv_decide

theorem gmirRiscvClzw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvClzw_pattern := by
  simpIselSemantics [GMIR_RISCV.base]
  intro sign ty a p verified memory
  obtain ⟨s, _, hr⟩ := verified.gmir_riscv_clzw_types
  have ht : ty = ⟨64, s⟩ := IsTypeAttr.of_injective (by
    simpa using congrArg (fun ts : Array TypeAttr => ts[0]!) hr)
  subst ty
  clear verified hr
  cases a <;> simp [←Attribute.integerType_eq_of, isel, IntegerType.signless,
    resizeCount, Data.LLVM.Int.trunc, Data.LLVM.Int.ctlz, Data.LLVM.Int.sext, Id.run]
  all_goals intros
  all_goals simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_decide

theorem gmirRiscvCtzw_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirRiscvCtzw_pattern := by
  simpIselSemantics [GMIR_RISCV.base]
  intro sign ty a p verified memory
  obtain ⟨s, _, hr⟩ := verified.gmir_riscv_ctzw_types
  have ht : ty = ⟨64, s⟩ := IsTypeAttr.of_injective (by
    simpa using congrArg (fun ts : Array TypeAttr => ts[0]!) hr)
  subst ty
  clear verified hr
  cases a <;> simp [←Attribute.integerType_eq_of, isel, IntegerType.signless,
    resizeCount, Data.LLVM.Int.trunc, Data.LLVM.Int.cttz, Data.LLVM.Int.sext, Id.run]
  all_goals intros
  all_goals simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_decide

theorem gmirCtlz_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirCtlz_pattern := by
  simpIselSemantics
  intro s ty a p verifiedRoot hlegal hwidth v hv
  cases a <;> simp_all [RuntimeValue.isRefinedBy, resizeCount, Data.LLVM.Int.isRefinedBy, Data.LLVM.Int.ctlz, Data.RISCV.val_clz]
  all_goals simp_all -failIfUnchanged [Id.run]

theorem gmirCttz_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirCttz_pattern := by
  simpIselSemantics
  intro s ty a p verifiedRoot hlegal hwidth v hv
  cases a <;> simp_all [RuntimeValue.isRefinedBy, resizeCount, Data.LLVM.Int.isRefinedBy, Data.LLVM.Int.cttz, Data.RISCV.val_ctz]
  all_goals simp_all -failIfUnchanged [Id.run]

theorem gmirCtpop_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirCtpop_pattern := by
  simpIselSemantics
  intro s ty a p verifiedRoot hlegal hwidth v hv
  cases a <;> simp_all [RuntimeValue.isRefinedBy, resizeCount, Data.LLVM.Int.isRefinedBy, Data.LLVM.Int.ctpop, Data.RISCV.val_cpop]
  all_goals simp_all -failIfUnchanged [Id.run]

theorem gmirCpopw_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirCpopw_pattern false) := by
  simpIselSemantics
  simp [←Attribute.integerType_eq_of]
  intro s t a p verifiedExtend q verifiedRoot h v hv
  cases a with
  | poison =>
      simp [RuntimeValue.isRefinedBy, resizeCount, Data.LLVM.Int.zext,
        Data.LLVM.Int.ctpop, Data.LLVM.Int.isRefinedBy, Id.run]
  | val x =>
      have hv := hv x rfl
      by_cases hn : p.nneg = true ∧ x.msb = true <;>
        simp [hn, RuntimeValue.isRefinedBy, resizeCount, Data.LLVM.Int.zext,
          Data.LLVM.Int.ctpop, Data.LLVM.Int.isRefinedBy, Id.run, pure] <;>
        veir_bv_decide

theorem gmirCpopw_masked_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirCpopw_pattern true) := by
  simpIselSemantics
  simp [←Attribute.integerType_eq_of]
  rintro s a ⟨c⟩ mask _verifiedMask p _verifiedAnd q _verifiedRoot legal v hv
  simp only [decide_eq_true_eq] at mask
  cases a <;> simp_all -failIfUnchanged [RuntimeValue.isRefinedBy, resizeCount, Data.LLVM.Int.and,
    Data.LLVM.Int.ctpop, Data.LLVM.Int.isRefinedBy, Id.run]
  rw [← hv]
  veir_bv_decide

theorem gmirBswap_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirBswap_pattern := by
  simpIselSemantics
  intro sign ty a p verifiedRoot legal v hv
  have width : ty.bitwidth = 64 := by
    by_cases h : ty.bitwidth = 64
    · exact h
    · exfalso
      cbv at legal
      by_cases hw : ty.bitwidth < 64 <;>
        simp [h, hw, LegalizeRule.minScalar, LegalizeRule.widenScalarIf,
          LegalityPredicate.scalarNarrowerThan, LegalityQuery.getLLT!] at legal
  rcases ty with ⟨w, s⟩
  cases width
  cases a <;> simp_all [RuntimeValue.isRefinedBy] <;> veir_bv_decide

theorem gmirBrev8_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirBrev8_pattern := by
  simpIselSemantics
  intro sign ty a p verifiedRoot legal v hv
  have width : ty.bitwidth = 64 := by
    by_cases h : ty.bitwidth = 64
    · exact h
    · exfalso
      cbv at legal
      simp [h] at legal
  rcases ty with ⟨w, s⟩
  cases width
  unfold Veir.Data.GMIR.brev8
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  cases a <;> simp_all [RuntimeValue.isRefinedBy] <;> veir_bv_decide

theorem gmirBitreverse_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirBitreverse_pattern := by
  proveIselValid

set_option maxRecDepth 4096 in
/-- Without a verification premise, the interpreter admits mismatched result types. -/
theorem wordCount_unverified_width_example (memory : MemoryState) :
    GMIR_RISCV.interpretOp' .g_clzw () #[TypeAttr.of IntegerType ⟨8, .signless⟩]
      #[.int 64 (.val 0)] #[] memory = Interp.ok (#[.int 64 (.val 32)], memory, none) ∧
    GMIR_RISCV.interpretOp' .g_ctzw () #[TypeAttr.of IntegerType ⟨8, .signless⟩]
      #[.int 64 (.val 0)] #[] memory = Interp.ok (#[.int 64 (.val 32)], memory, none) ∧
    ∀ target : Data.LLVM.Int 8, ¬ (RuntimeValue.int 64 (.val 32) ⊒ .int 8 target) := by
  constructor
  · have h : (Data.LLVM.Int.ctlz (.val 0#32) false).sext 64 (by veir_bv_decide) = .val 32#64 := by
      veir_bv_decide
    change Interp.ok (#[RuntimeValue.int 64
      ((Data.LLVM.Int.ctlz (.val 0#32) false).sext 64 (by veir_bv_decide))], memory, none) = _
    exact congrArg (fun result => Interp.ok (#[RuntimeValue.int 64 result], memory, none)) h
  constructor
  · have h : (Data.LLVM.Int.cttz (.val 0#32) false).sext 64 (by veir_bv_decide) = .val 32#64 := by
      veir_bv_decide
    change Interp.ok (#[RuntimeValue.int 64
      ((Data.LLVM.Int.cttz (.val 0#32) false).sext 64 (by veir_bv_decide))], memory, none) = _
    exact congrArg (fun result => Interp.ok (#[RuntimeValue.int 64 result], memory, none)) h
  simp [RuntimeValue.isRefinedBy]

end BitManipulation

/-! ## Comparisons -/

section Comparisons

/-! Integer comparisons and conditional selects. -/


theorem gmirSelectZeroFalse_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirSelectZero_pattern true) := by
  simpIselSemantics [←Attribute.integerType_eq_of]
  intro ty ct c a cp hconst p _verified zero legal
  have hprop := IsFromVerifiedOp.gmir_constant_type (ty := ty) (props := cp) (by assumption)
  obtain ⟨hd, ⟨cs, hc⟩⟩ := isLegal_g_select_types
    (TypeAttr.of IntegerType ty) (TypeAttr.of IntegerType ct) p legal
  have hct : ct = ⟨64, cs⟩ := IsTypeAttr.of_injective hc
  subst ct
  change Data.LLVM.Int 64 at c
  rcases hd with ⟨ds, hd⟩ | ⟨ptr, _, hd⟩
  · have hty : ty = ⟨64, ds⟩ := IsTypeAttr.of_injective hd
    cases hty
    change Data.LLVM.Int 64 at a
    unfold GMIRConstantProperties.isZero GMIRConstantProperties.bits at zero
    rw [hprop] at zero
    change (BitVec.ofInt 64 cp.value.value == 0#64) = true at zero
    simp only [beq_iff_eq] at zero
    intro x hx y hy
    cases c <;> cases a <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals veir_bv_normalize
    all_goals simp -failIfUnchanged only [*]
    all_goals veir_bv_decide
  · have impossible := congrArg (fun t : TypeAttr => t.val) hd
    change Attribute.integerType ty = Attribute.llvmPointerType ptr at impossible
    cases impossible

theorem gmirSelectZeroTrue_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirSelectZero_pattern false) := by
  simpIselSemantics [←Attribute.integerType_eq_of]
  intro ty ct c a cp hconst p _verified zero legal
  have hprop := IsFromVerifiedOp.gmir_constant_type (ty := ty) (props := cp) (by assumption)
  obtain ⟨hd, ⟨cs, hc⟩⟩ := isLegal_g_select_types
    (TypeAttr.of IntegerType ty) (TypeAttr.of IntegerType ct) p legal
  have hct : ct = ⟨64, cs⟩ := IsTypeAttr.of_injective hc
  subst ct
  change Data.LLVM.Int 64 at c
  rcases hd with ⟨ds, hd⟩ | ⟨ptr, _, hd⟩
  · have hty : ty = ⟨64, ds⟩ := IsTypeAttr.of_injective hd
    cases hty
    change Data.LLVM.Int 64 at a
    unfold GMIRConstantProperties.isZero GMIRConstantProperties.bits at zero
    rw [hprop] at zero
    change (BitVec.ofInt 64 cp.value.value == 0#64) = true at zero
    simp only [beq_iff_eq] at zero
    intro x hx y hy
    cases c <;> cases a <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals veir_bv_normalize
    all_goals simp -failIfUnchanged only [*]
    all_goals veir_bv_decide
  · have impossible := congrArg (fun t : TypeAttr => t.val) hd
    change Attribute.integerType ty = Attribute.llvmPointerType ptr at impossible
    cases impossible

theorem gmirSelect_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirSelect_pattern := by
  simpIselSemantics
  intro dst ct c t ht f hf p _verified legal
  obtain ⟨hd, ⟨cs, hc⟩⟩ := isLegal_g_select_types dst (TypeAttr.of IntegerType ct) p legal
  have hct : ct = ⟨64, cs⟩ := by exact IsTypeAttr.of_injective hc
  subst ct
  change Data.LLVM.Int 64 at c
  rcases hd with ⟨ds, rfl⟩ | ⟨ptr, _, rfl⟩
  · simp [isel] at ht hf
    rcases ht with ⟨t, rfl⟩
    rcases hf with ⟨f, rfl⟩
    simp [isel]
    intro x hx y hy z hz
    cases c <;> cases t <;> cases f <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals veir_bv_normalize
    all_goals simp -failIfUnchanged only [*]
    all_goals veir_bv_decide
  · cases t <;> cases f <;> simp_all [isel]

theorem gmirIcmp_eq_zero_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirIcmp_pattern .eq true) := by
  simpIselPattern
  intro src dst a ha cp hconst b hb p hp _verified zero legal
  obtain ⟨⟨ds, rfl⟩, (⟨ss, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types dst src p legal
  · simp [isel] at ha
    rcases ha with ⟨a, rfl⟩
    have hprop := IsFromVerifiedOp.gmir_constant_type
      (ty := ⟨64, ss⟩) (props := cp) (by assumption)
    unfold GMIRConstantProperties.isZero GMIRConstantProperties.bits at zero
    rw [hprop] at zero
    change (BitVec.ofInt 64 cp.value.value == 0#64) = true at zero
    simp only [beq_iff_eq] at zero
    simp [isel, ←Attribute.integerType_eq_of] at hb
    subst b
    simp [isel, ←Attribute.integerType_eq_of, hp]
    intro x hx
    cases a <;> simp_all [RuntimeValue.isRefinedBy, mkRISCVImm, RISCVImmediateProperties.immField]
    all_goals veir_bv_decide
  · cases a <;> cases b <;> simp_all [isel]

theorem gmirIcmp_eq_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirIcmp_pattern .eq false) := by
  simpIselPattern
  intro src dst a ha b hb p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, (⟨ss, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types dst src p legal
  · simp [isel] at ha hb
    rcases ha with ⟨a, rfl⟩
    rcases hb with ⟨b, rfl⟩
    simp [isel, ←Attribute.integerType_eq_of, hp]
    intro x hx y hy
    cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals simp -failIfUnchanged only [mkRISCVImm, RISCVImmediateProperties.immField]
    all_goals veir_bv_decide
  · cases a <;> cases b <;> simp_all [isel]

theorem gmirIcmp_ne_zero_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirIcmp_pattern .ne true) := by
  simpIselPattern
  intro src dst a ha cp hconst b hb p hp _verified zero legal
  obtain ⟨⟨ds, rfl⟩, (⟨ss, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types dst src p legal
  · simp [isel] at ha
    rcases ha with ⟨a, rfl⟩
    have hprop := IsFromVerifiedOp.gmir_constant_type
      (ty := ⟨64, ss⟩) (props := cp) (by assumption)
    unfold GMIRConstantProperties.isZero GMIRConstantProperties.bits at zero
    rw [hprop] at zero
    change (BitVec.ofInt 64 cp.value.value == 0#64) = true at zero
    simp only [beq_iff_eq] at zero
    simp [isel, ←Attribute.integerType_eq_of] at hb
    subst b
    simp [isel, ←Attribute.integerType_eq_of, hp]
    intro x hx
    cases a <;> simp_all [RuntimeValue.isRefinedBy, mkRISCVImm]
    all_goals veir_bv_decide
  · cases a <;> cases b <;> simp_all [isel]

theorem gmirIcmp_ne_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirIcmp_pattern .ne false) := by
  simpIselPattern
  intro src dst a ha b hb p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, (⟨ss, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types dst src p legal
  · simp [isel] at ha hb
    rcases ha with ⟨a, rfl⟩
    rcases hb with ⟨b, rfl⟩
    simp [isel, ←Attribute.integerType_eq_of, hp]
    intro x hx y hy
    cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals simp -failIfUnchanged only [mkRISCVImm]
    all_goals veir_bv_decide
  · cases a <;> cases b <;> simp_all [isel]

theorem gmirIcmp_slt_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirIcmp_pattern .slt false) := by
  simpIselPattern
  intro src dst a ha b hb p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, (⟨ss, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types dst src p legal
  · simp [isel] at ha hb
    rcases ha with ⟨a, rfl⟩
    rcases hb with ⟨b, rfl⟩
    simp [isel, ←Attribute.integerType_eq_of, hp]
    intro x hx y hy
    cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals simp -failIfUnchanged only []
    all_goals veir_bv_decide
  · cases a <;> cases b <;> simp_all [isel]

theorem gmirIcmp_sgt_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirIcmp_pattern .sgt false) := by
  simpIselPattern
  intro src dst a ha b hb p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, (⟨ss, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types dst src p legal
  · simp [isel] at ha hb
    rcases ha with ⟨a, rfl⟩
    rcases hb with ⟨b, rfl⟩
    simp [isel, ←Attribute.integerType_eq_of, hp]
    intro x hx y hy
    cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals simp -failIfUnchanged only []
    all_goals veir_bv_decide
  · cases a <;> cases b <;> simp_all [isel]

theorem gmirIcmp_ult_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirIcmp_pattern .ult false) := by
  simpIselPattern
  intro src dst a ha b hb p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, (⟨ss, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types dst src p legal
  · simp [isel] at ha hb
    rcases ha with ⟨a, rfl⟩
    rcases hb with ⟨b, rfl⟩
    simp [isel, ←Attribute.integerType_eq_of, hp]
    intro x hx y hy
    cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals simp -failIfUnchanged only []
    all_goals veir_bv_decide
  · cases a <;> cases b <;> simp_all [isel]

theorem gmirIcmp_ugt_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirIcmp_pattern .ugt false) := by
  simpIselPattern
  intro src dst a ha b hb p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, (⟨ss, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types dst src p legal
  · simp [isel] at ha hb
    rcases ha with ⟨a, rfl⟩
    rcases hb with ⟨b, rfl⟩
    simp [isel, ←Attribute.integerType_eq_of, hp]
    intro x hx y hy
    cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals simp -failIfUnchanged only []
    all_goals veir_bv_decide
  · cases a <;> cases b <;> simp_all [isel]

theorem gmirIcmp_sge_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirIcmp_pattern .sge false) := by
  simpIselPattern
  intro src dst a ha b hb p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, (⟨ss, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types dst src p legal
  · simp [isel] at ha hb
    rcases ha with ⟨a, rfl⟩
    rcases hb with ⟨b, rfl⟩
    simp [isel, ←Attribute.integerType_eq_of, hp]
    intro x hx y hy
    cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals simp -failIfUnchanged only [mkRISCVImm, RISCVImmediateProperties.immField]
    all_goals veir_bv_decide
  · cases a <;> cases b <;> simp_all [isel]

theorem gmirIcmp_sle_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirIcmp_pattern .sle false) := by
  simpIselPattern
  intro src dst a ha b hb p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, (⟨ss, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types dst src p legal
  · simp [isel] at ha hb
    rcases ha with ⟨a, rfl⟩
    rcases hb with ⟨b, rfl⟩
    simp [isel, ←Attribute.integerType_eq_of, hp]
    intro x hx y hy
    cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals simp -failIfUnchanged only [mkRISCVImm, RISCVImmediateProperties.immField]
    all_goals veir_bv_decide
  · cases a <;> cases b <;> simp_all [isel]

theorem gmirIcmp_uge_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirIcmp_pattern .uge false) := by
  simpIselPattern
  intro src dst a ha b hb p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, (⟨ss, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types dst src p legal
  · simp [isel] at ha hb
    rcases ha with ⟨a, rfl⟩
    rcases hb with ⟨b, rfl⟩
    simp [isel, ←Attribute.integerType_eq_of, hp]
    intro x hx y hy
    cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals simp -failIfUnchanged only [mkRISCVImm, RISCVImmediateProperties.immField]
    all_goals veir_bv_decide
  · cases a <;> cases b <;> simp_all [isel]

theorem gmirIcmp_ule_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirIcmp_pattern .ule false) := by
  simpIselPattern
  intro src dst a ha b hb p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, (⟨ss, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types dst src p legal
  · simp [isel] at ha hb
    rcases ha with ⟨a, rfl⟩
    rcases hb with ⟨b, rfl⟩
    simp [isel, ←Attribute.integerType_eq_of, hp]
    intro x hx y hy
    cases a <;> cases b <;> simp_all [RuntimeValue.isRefinedBy]
    all_goals simp -failIfUnchanged only [mkRISCVImm, RISCVImmediateProperties.immField]
    all_goals veir_bv_decide
  · cases a <;> cases b <;> simp_all [isel]

/-- Every immediate accepted by the comparison matcher round-trips through its field. -/
private theorem sltiImm_field {pred : Data.LLVM.IntPred} {c imm : Int}
    (h : sltiImm? pred c = some imm) :
    ((mkRISCVImm imm).immField 12).signExtend 64 = BitVec.ofInt 64 imm := by
  have range : -2048 ≤ imm ∧ imm ≤ 2047 := by
    simp only [sltiImm?, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  have wrap : imm.bmod (2 ^ 64) = imm := Int.bmod_eq_of_le
    (Int.le_trans (by simp) range.1)
    (Int.lt_of_le_of_lt range.2 (by simp))
  apply mkRISCVImm_signExtend_12
  · simpa [wrap] using range.1
  · simpa [wrap] using range.2

theorem gmirSlti_slt_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirSlti_pattern .slt) := by
  dsimp only [gmirSlti_pattern]
  simpIselSemantics [←Attribute.integerType_eq_of]
  rintro ss dst a ⟨c⟩ accepted _verifiedConst p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, _⟩ := isLegal_g_icmp_types dst (TypeAttr.of IntegerType ⟨64, ss⟩) p legal
  obtain ⟨imm, himm⟩ := Option.isSome_iff_exists.mp accepted
  simp [isel, ←Attribute.integerType_eq_of, hp, himm]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals rw [sltiImm_field himm]
  all_goals simp only [sltiImm?, Option.filter_eq_some_iff, Option.some.injEq] at himm
  all_goals rw [←himm.1, BitVec.ofInt_toInt]
  all_goals simp -failIfUnchanged only []
  all_goals veir_bv_decide

theorem gmirSlti_ult_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirSlti_pattern .ult) := by
  dsimp only [gmirSlti_pattern]
  simpIselSemantics [←Attribute.integerType_eq_of]
  rintro ss dst a ⟨c⟩ accepted _verifiedConst p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, _⟩ := isLegal_g_icmp_types dst (TypeAttr.of IntegerType ⟨64, ss⟩) p legal
  obtain ⟨imm, himm⟩ := Option.isSome_iff_exists.mp accepted
  simp [isel, ←Attribute.integerType_eq_of, hp, himm]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals rw [sltiImm_field himm]
  all_goals simp only [sltiImm?, Option.filter_eq_some_iff, Option.some.injEq] at himm
  all_goals rw [←himm.1, BitVec.ofInt_toInt]
  all_goals simp -failIfUnchanged only []
  all_goals veir_bv_decide

theorem gmirSlti_sge_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirSlti_pattern .sge) := by
  dsimp only [gmirSlti_pattern]
  simpIselSemantics [←Attribute.integerType_eq_of]
  rintro ss dst a ⟨c⟩ accepted _verifiedConst p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, _⟩ := isLegal_g_icmp_types dst (TypeAttr.of IntegerType ⟨64, ss⟩) p legal
  obtain ⟨imm, himm⟩ := Option.isSome_iff_exists.mp accepted
  simp [isel, ←Attribute.integerType_eq_of, hp, himm]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals rw [sltiImm_field himm]
  all_goals simp only [sltiImm?, Option.filter_eq_some_iff, Option.some.injEq] at himm
  all_goals rw [←himm.1, BitVec.ofInt_toInt]
  all_goals simp -failIfUnchanged only [mkRISCVImm, RISCVImmediateProperties.immField]
  all_goals veir_bv_decide

theorem gmirSlti_uge_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirSlti_pattern .uge) := by
  dsimp only [gmirSlti_pattern]
  simpIselSemantics [←Attribute.integerType_eq_of]
  rintro ss dst a ⟨c⟩ accepted _verifiedConst p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, _⟩ := isLegal_g_icmp_types dst (TypeAttr.of IntegerType ⟨64, ss⟩) p legal
  obtain ⟨imm, himm⟩ := Option.isSome_iff_exists.mp accepted
  simp [isel, ←Attribute.integerType_eq_of, hp, himm]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals rw [sltiImm_field himm]
  all_goals simp only [sltiImm?, Option.filter_eq_some_iff, Option.some.injEq] at himm
  all_goals rw [←himm.1, BitVec.ofInt_toInt]
  all_goals simp -failIfUnchanged only [mkRISCVImm, RISCVImmediateProperties.immField]
  all_goals veir_bv_decide

theorem gmirSlti_sle_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirSlti_pattern .sle) := by
  dsimp only [gmirSlti_pattern]
  simpIselSemantics [←Attribute.integerType_eq_of]
  rintro ss dst a ⟨c⟩ accepted _verifiedConst p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, _⟩ := isLegal_g_icmp_types dst (TypeAttr.of IntegerType ⟨64, ss⟩) p legal
  obtain ⟨imm, himm⟩ := Option.isSome_iff_exists.mp accepted
  simp [isel, ←Attribute.integerType_eq_of, hp, himm]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals rw [sltiImm_field himm]
  all_goals simp only [sltiImm?, Option.filter_eq_some_iff, Option.some.injEq] at himm
  all_goals
    have hi : (BitVec.ofInt 64 c.value).toInt ≤ 2046 := by
      have hr := himm.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      have hle : (BitVec.ofInt 64 c.value).toInt + 1 ≤ 2046 + 1 := by
        rw [himm.1]
        exact hr.2
      exact Int.le_of_add_le_add_right hle
    have hhi : (BitVec.ofInt 64 c.value).sle 2046#64 := by
      simpa [BitVec.sle_iff_toInt_le] using hi
    rw [←himm.1, BitVec.ofInt_add, BitVec.ofInt_toInt]
    veir_bv_decide

theorem gmirSlti_ule_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirSlti_pattern .ule) := by
  dsimp only [gmirSlti_pattern]
  simpIselSemantics [←Attribute.integerType_eq_of]
  rintro ss dst a ⟨c⟩ accepted _verifiedConst p hp _verified legal
  obtain ⟨⟨ds, rfl⟩, _⟩ := isLegal_g_icmp_types dst (TypeAttr.of IntegerType ⟨64, ss⟩) p legal
  obtain ⟨imm, himm⟩ := Option.isSome_iff_exists.mp accepted
  simp [isel, ←Attribute.integerType_eq_of, hp, himm]
  intro x hx
  cases a <;> simp_all [RuntimeValue.isRefinedBy]
  all_goals veir_bv_normalize
  all_goals rw [sltiImm_field himm]
  all_goals simp only [sltiImm?, Option.filter_eq_some_iff] at himm
  all_goals
    have hn : (BitVec.ofInt 64 c.value).toInt ≠ -1 := by
      intro h
      simp [h] at himm
    have hb : BitVec.ofInt 64 c.value ≠ (-1#64) := by
      intro h
      simp [h] at hn
    simp only [ite_eq_right hn, Option.some.injEq] at himm
    rw [←himm.1, BitVec.ofInt_add, BitVec.ofInt_toInt]
    veir_bv_decide

end Comparisons

/-! ## Selects -/

section Selects

/-! Validity of selecting zero-arm selects directly from equality comparisons. -/

set_option maxHeartbeats 2000000

theorem gmirSelectZeroOfSetcc_valid (zeroFalse neq zeroRhs : Bool) :
    Puddle.CTree.Pattern.Valid
      (gmirSelectZeroOfSetcc_pattern zeroFalse (if neq then .ne else .eq) zeroRhs) := by
  cases zeroRhs
  case false =>
    cases zeroFalse <;> cases neq
    all_goals simpIselPattern
    all_goals
      intro ty opTy a ha b hb condTy cp hp hcmpVerified cmp hcmp v hv zp hzeroVerified zero hzero sp hselectVerified legalCmp zeroMatch legalSelect
      obtain ⟨hd, ⟨cs, hc⟩⟩ := isLegal_g_select_types
        (TypeAttr.of IntegerType ty) (TypeAttr.of IntegerType condTy) sp legalSelect
      have hct : condTy = ⟨64, cs⟩ := IsTypeAttr.of_injective hc
      cases hct
      rcases hd with ⟨ds, hd⟩ | ⟨ptr, _, hd⟩
      · have hty : ty = ⟨64, ds⟩ := IsTypeAttr.of_injective hd
        cases hty
        obtain ⟨_, (⟨os, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types
          (TypeAttr.of IntegerType ⟨64, cs⟩) opTy cp legalCmp
        · simp [isel] at ha hb hv
          obtain ⟨a, rfl⟩ := ha
          obtain ⟨b, rfl⟩ := hb
          obtain ⟨v, rfl⟩ := hv
          have hzeroType := IsFromVerifiedOp.gmir_constant_type hzeroVerified
          unfold GMIRConstantProperties.isZero GMIRConstantProperties.bits at zeroMatch
          rw [hzeroType] at zeroMatch
          change (BitVec.ofInt 64 zp.value.value == 0#64) = true at zeroMatch
          simp only [beq_iff_eq] at zeroMatch
          simp [isel, ←Attribute.integerType_eq_of, hp] at hcmp hzero
          subst cmp
          subst zero
          simp [isel, zeroMatch]
          intro rv hv ra ha rb hb
          cases a <;> cases b <;> cases v <;> simp_all [RuntimeValue.isRefinedBy]
          all_goals veir_bv_normalize
          all_goals simp -failIfUnchanged only [*]
          all_goals veir_bv_decide
        · simp [isel] at ha hb
          obtain ⟨a, rfl⟩ := ha
          obtain ⟨b, rfl⟩ := hb
          simp [isel] at hcmp
      · have impossible := congrArg (fun t : TypeAttr => t.val) hd
        change Attribute.integerType ty = Attribute.llvmPointerType ptr at impossible
        cases impossible
  case true =>
    cases zeroFalse <;> cases neq
    all_goals simpIselPattern
    all_goals
      intro ty opTy a ha rp hrVerified b hb condTy cp hp hcmpVerified cmp hcmp v hv zp hzeroVerified zero hzero sp hselectVerified rhsMatch legalCmp zeroMatch legalSelect
      obtain ⟨hd, ⟨cs, hc⟩⟩ := isLegal_g_select_types
        (TypeAttr.of IntegerType ty) (TypeAttr.of IntegerType condTy) sp legalSelect
      have hct : condTy = ⟨64, cs⟩ := IsTypeAttr.of_injective hc
      cases hct
      rcases hd with ⟨ds, hd⟩ | ⟨ptr, _, hd⟩
      · have hty : ty = ⟨64, ds⟩ := IsTypeAttr.of_injective hd
        cases hty
        obtain ⟨_, (⟨os, rfl⟩ | ⟨ptr, _, rfl⟩)⟩ := isLegal_g_icmp_types
          (TypeAttr.of IntegerType ⟨64, cs⟩) opTy cp legalCmp
        · simp [isel] at ha hv
          obtain ⟨a, rfl⟩ := ha
          obtain ⟨v, rfl⟩ := hv
          have hrType := IsFromVerifiedOp.gmir_constant_type hrVerified
          unfold GMIRConstantProperties.isZero GMIRConstantProperties.bits at rhsMatch
          rw [hrType] at rhsMatch
          change (BitVec.ofInt 64 rp.value.value == 0#64) = true at rhsMatch
          simp only [beq_iff_eq] at rhsMatch
          simp [isel, ←Attribute.integerType_eq_of, rhsMatch] at hb
          subst b
          have hzeroType := IsFromVerifiedOp.gmir_constant_type hzeroVerified
          unfold GMIRConstantProperties.isZero GMIRConstantProperties.bits at zeroMatch
          rw [hzeroType] at zeroMatch
          change (BitVec.ofInt 64 zp.value.value == 0#64) = true at zeroMatch
          simp only [beq_iff_eq] at zeroMatch
          simp [isel, ←Attribute.integerType_eq_of, hp] at hcmp hzero
          subst cmp
          subst zero
          simp [isel, zeroMatch]
          intro rv hv ra ha
          cases a <;> cases v <;> simp_all [RuntimeValue.isRefinedBy]
          all_goals veir_bv_normalize
          all_goals simp -failIfUnchanged only [*]
          all_goals veir_bv_decide
        · simp [isel, ←Attribute.llvmPointerType_eq_of] at ha hb
          obtain ⟨a, rfl⟩ := ha
          obtain ⟨_, rfl⟩ := hb
          simp [isel] at hcmp
      · have impossible := congrArg (fun t : TypeAttr => t.val) hd
        change Attribute.integerType ty = Attribute.llvmPointerType ptr at impossible
        cases impossible

theorem gmirSelectZeroOfSetcc_false_eq_false_valid :
    Puddle.CTree.Pattern.Valid (gmirSelectZeroOfSetcc_pattern false .eq false) :=
  gmirSelectZeroOfSetcc_valid false false false

theorem gmirSelectZeroOfSetcc_false_eq_true_valid :
    Puddle.CTree.Pattern.Valid (gmirSelectZeroOfSetcc_pattern false .eq true) :=
  gmirSelectZeroOfSetcc_valid false false true

theorem gmirSelectZeroOfSetcc_false_ne_false_valid :
    Puddle.CTree.Pattern.Valid (gmirSelectZeroOfSetcc_pattern false .ne false) :=
  gmirSelectZeroOfSetcc_valid false true false

theorem gmirSelectZeroOfSetcc_false_ne_true_valid :
    Puddle.CTree.Pattern.Valid (gmirSelectZeroOfSetcc_pattern false .ne true) :=
  gmirSelectZeroOfSetcc_valid false true true

theorem gmirSelectZeroOfSetcc_true_eq_false_valid :
    Puddle.CTree.Pattern.Valid (gmirSelectZeroOfSetcc_pattern true .eq false) :=
  gmirSelectZeroOfSetcc_valid true false false

theorem gmirSelectZeroOfSetcc_true_eq_true_valid :
    Puddle.CTree.Pattern.Valid (gmirSelectZeroOfSetcc_pattern true .eq true) :=
  gmirSelectZeroOfSetcc_valid true false true

theorem gmirSelectZeroOfSetcc_true_ne_false_valid :
    Puddle.CTree.Pattern.Valid (gmirSelectZeroOfSetcc_pattern true .ne false) :=
  gmirSelectZeroOfSetcc_valid true true false

theorem gmirSelectZeroOfSetcc_true_ne_true_valid :
    Puddle.CTree.Pattern.Valid (gmirSelectZeroOfSetcc_pattern true .ne true) :=
  gmirSelectZeroOfSetcc_valid true true true

end Selects

/-! ## Constants and freeze -/

section Constants

/-! Constant materialization and freeze. -/

@[local simp, local isel]
private theorem forall_gmirConstantProperties (P : propertiesOf (OpCode.gmir GMIR.g_constant) → Prop) :
    (∀ (property : propertiesOf (OpCode.gmir GMIR.g_constant)), P property) ↔
    (∀ (value : IntegerAttr), P { value := value }) := by
  constructor
  · grind
  · intro h ⟨prop⟩
    grind

theorem constant_pattern_valid :
    Puddle.CTree.Pattern.Valid constant_pattern := by
  simpIselSemantics [←Attribute.integerType_eq_of]
  intro x xBw property hProperty _hVerified
  obtain ⟨propVal, rfl⟩ : exists value, property = { value := LLVMConstantValue.integer value } := by
    cases property; grind
  simp [isel]
  simp only [Data.RISCV.val_li]
  ext i hi
  simp [BitVec.getElem_signExtend, hi, Nat.lt_of_lt_of_le hi xBw]

theorem gmirPoison_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirPoison_pattern := by
  simpIselSemantics
  intro ⟨attr, hattr⟩
  cases attr <;> simp [isel, RuntimeValue.isRefinedBy,
    Data.RISCV.val_li, MemoryState.ptrFromInt,
    MemoryState.decode, Data.LLVM.Ptr.isRefinedBy]

-- The simp arguments below are each needed on some of the goals the `cases` produce.
set_option linter.unusedSimpArgs false in
theorem freeze_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirFreeze_pattern := by
  simpIselSemantics
  intro src dst value hc props hv hlegal
  obtain rfl := hv.gmir_freeze_type_eq
  obtain ⟨s, rfl⟩ := isLegal_g_freeze_types _ props hlegal
  cases value <;> simp [RuntimeValue.Conforms] at hc
  cases hc
  rename_i bits
  cases bits <;> simp [isel, ←Attribute.integerType_eq_of, Builtin.interpretUnrealizedConversionCastCTree, ←Attribute.registerType_eq_of]
  all_goals intros
  all_goals simp_all [isel, RISCV.Reg.toInt, BitVec.setWidth_eq, ←Attribute.integerType_eq_of,
    ←Attribute.registerType_eq_of, Functor.map, CTree.choose_def, CTree.tau_def, Bind.bind,
    Builtin.intToRegCTree]

theorem gmirConstant_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirConstant_pattern := by
  simpIselSemantics
  intro ⟨attr, hattr⟩ value _hVerified legal
  -- `riscv64LegalizerInfo` makes `g_constant` legal only for `i64` and pointers.
  cases attr <;> simp [isel, RuntimeValue.isRefinedBy,
    Data.RISCV.val_li, MemoryState.ptrFromInt, MemoryState.decode]
  rename_i type
  by_cases h : type.bitwidth = 64
  · rcases type with ⟨width, signedness⟩
    cases h
    rfl
  · cbv at legal
    by_cases hw : type.bitwidth < 64 <;>
      simp [h, hw, LegalizeRule.minScalar, LegalizeRule.widenScalarIf,
        LegalityPredicate.scalarNarrowerThan, LegalityQuery.getLLT!] at legal

end Constants

/-! ## Casts -/

section Casts

/-! Truncation, bitcasts, and integer extensions. -/

namespace Data.RISCV

/--
  Prove the correctness of the `trunc` lowering pattern at every pair of widths `w₂ < w₁ ≤ 64`:
  the operand is zero-extended into a register and the low `w₂` bits are read back. The
  `nsw`/`nuw` flags only add poison cases, which any register value refines.
-/
theorem trunc_refinement_le64 {w₁ w₂ : Nat} (hw : w₁ ≤ 64) {x : LLVM.Int w₁} {nsw nuw : Bool}
    {h : w₁ > w₂} :
    (Data.LLVM.Int.trunc x w₂ nsw nuw h) ⊒ (RISCV.Reg.toInt (LLVM.Int.toReg x) w₂) := by
  veir_bv_normalize
  pbv_decide 64

/--
  Prove the correctness of the `gmirAnyextOfReg` lowering pattern, at every width: the high bits of
  `g_anyext` may be chosen as those of the register, so it is refined by a single cast from it.
-/
theorem anyext_of_reg_refinement (n m : Nat) (h : n < m) (r : Reg) :
    ∃ ext : BitVec (m - n),
      LLVM.Int.ext (RISCV.Reg.toInt r n) m ext h ⊒ RISCV.Reg.toInt r m :=
  ⟨(r.val.zeroExtend m).extractLsb' n (m - n), by
    veir_bv_normalize
    simp [BitVec.eq_of_getElem_eq_iff, BitVec.getElem_append]
    grind⟩

end Data.RISCV

private theorem legalTrunc_types (src dst : TypeAttr) (h : isLegalTrunc src dst = true) :
    (∃ a b : IntegerType, src = .of IntegerType a ∧ dst = .of IntegerType b ∧ b.bitwidth < a.bitwidth ∧ a.bitwidth ≤ 64) ∨
    (∃ a b : LLVM.ByteType, src = .of LLVM.ByteType a ∧ dst = .of LLVM.ByteType b ∧ b.bitwidth < a.bitwidth ∧ a.bitwidth ≤ 64) := by
  rcases src with ⟨src, hs⟩
  rcases dst with ⟨dst, hd⟩
  cases src <;> simp [isLegalTrunc, getIntByteTypeBitwidth] at h
  all_goals cases dst <;> simp  at h
  all_goals simp_all [←Attribute.integerType_eq_of, ←Attribute.byteType_eq_of]
  all_goals first | exact .inl ⟨_,rfl,_,rfl,h.1,h.2⟩ | exact .inr ⟨_,rfl,_,rfl,h.1,h.2⟩

private theorem bitcastType_cases (ty : TypeAttr) (h : checkBitcastType ty = true) :
    (∃ a : IntegerType, ty = .of IntegerType a) ∨
    (∃ a : LLVM.ByteType, ty = .of LLVM.ByteType a) ∨
    (∃ a : LLVM.PointerType, ty = .of LLVM.PointerType a) := by
  rcases ty with ⟨ty, ht⟩
  cases ty <;> simp [checkBitcastType] at h
  · exact .inl ⟨_,rfl⟩
  · exact .inr (.inl ⟨_,rfl⟩)
  · exact .inr (.inr ⟨_,rfl⟩)

theorem trunc_pattern_valid :
    Puddle.CTree.Pattern.Valid trunc_pattern := by
  simpIselSemantics
  intro src dst value hc props hv hlegal
  rcases legalTrunc_types src dst hlegal with ⟨a,b,rfl,rfl,hlt,hle⟩ | ⟨a,b,rfl,rfl,hlt,hle⟩
  · simp only [RuntimeValue.Conforms.integerType] at hc
    rcases hc with ⟨x,rfl⟩
    simp [isel, ←Attribute.integerType_eq_of, Nat.not_le.mpr hlt]
    intro r hr
    have h := Data.RISCV.trunc_refinement_le64 hle (x := x) (nsw := props.nsw) (nuw := props.nuw) (h := hlt)
    cases x <;> simp_all [isel, Data.LLVM.Int.trunc, RISCV.Reg.toInt, LLVM.Int.toReg, Id.run, RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy]
  · simp only [RuntimeValue.Conforms.byteType] at hc
    rcases hc with ⟨x,rfl⟩
    simp [isel,  ←Attribute.byteType_eq_of, Nat.not_le.mpr hlt]
    intro r
    simp [isel, RuntimeValue.isRefinedBy]
    ext i
    simp [Data.LLVM.Byte.trunc, BitVec.getLsbD_setWidth]
    grind

@[local simp]
private theorem xor_not_and_allOnes (x : BitVec w) :
    (x ^^^ ~~~x) &&& BitVec.allOnes w = BitVec.allOnes w := by
  ext i
  simp

private theorem byte_resolved_mask (v p b : BitVec w) (h : v &&& p = 0)
    (h' : (v ||| p &&& b) &&& 0#w = 0) :
    (⟨v, p, h⟩ : Data.LLVM.Byte w) ⊒ ⟨v ||| p &&& b, 0#w, h'⟩ := by
  simp only [Data.LLVM.Byte.isRefinedBy]
  ext i
  simp
  veir_bv_decide

section

attribute [local isel] Llvm.bitcastValue

/-- Normalize a strict singleton bitcast without unfolding its array/list destructors
    in each of the type and width cases below. -/
@[local isel]
private theorem llvm_bitcast_singleton (props : propertiesOf (OpCode.llvm .bitcast))
    (type : TypeAttr) (val : RuntimeValue) (mem : MemoryState) (layout : DataLayout) :
    Llvm.interpretOp' .bitcast props #[type] #[val] #[] mem layout = (do
    let result ← Llvm.bitcastValue mem val type.val
    return (#[result], mem, none)) := by
  rcases type with ⟨type, ht⟩
  rfl

attribute [-isel] Llvm.interpretOp'

theorem bitcast_pattern_valid :
    Puddle.CTree.Pattern.Valid bitcast_pattern := by
  simpIselSemantics
  intro src dst value hc props hv hlegal
  have hs : checkBitcastType src = true := by simp only [isLegalBitcast, Bool.and_eq_true] at hlegal; exact hlegal.1.1.1
  have hd : checkBitcastType dst = true := by simp only [isLegalBitcast, Bool.and_eq_true] at hlegal; exact hlegal.1.1.2
  rcases bitcastType_cases src hs with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases bitcastType_cases dst hd with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    simp [isLegalBitcast, checkBitcastType, isBitcastByteToPtr, Attribute.bitwidthOfType, ←Attribute.integerType_eq_of, ←Attribute.byteType_eq_of, ←Attribute.llvmPointerType_eq_of] at hlegal
  all_goals simp only [RuntimeValue.Conforms.integerType, RuntimeValue.Conforms.byteType,
    RuntimeValue.Conforms.llvmPointerType] at hc
  all_goals rcases hc with ⟨x,rfl⟩
  all_goals cases a
  all_goals cases b
  all_goals dsimp -failIfUnchanged at *
  all_goals try
    rcases hlegal with ⟨ha,hb⟩
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl
  all_goals try rcases hlegal with rfl | rfl | rfl | rfl
  all_goals simp [isel, ←Attribute.integerType_eq_of, ←Attribute.byteType_eq_of,
    ←Attribute.llvmPointerType_eq_of]
  all_goals intros
  all_goals cases x <;> simp_all [isel, RuntimeValue.isRefinedBy,
    Data.LLVM.Byte.fromInt, Data.LLVM.Byte.toInt, Data.LLVM.Ptr.toInt,
    Data.LLVM.Ptr.toByte]
  all_goals try (split <;> simp_all [Data.LLVM.Int.isRefinedBy])
  all_goals try (ext i; simp; all_goals veir_bv_decide)
  all_goals exact byte_resolved_mask _ _ _ _ _

end

/-- A register round trip preserves every low result bit that fits in the register,
    even when the source integer is wider than a register. -/
private theorem trunc_reg_refinement {src dst : Nat} (hw : dst ≤ 64) (hlt : dst < src)
    (x : Data.LLVM.Int src) (reg : Data.RISCV.Reg)
    (hr : ∀ bits, x = .val bits → reg.val = bits.setWidth 64) (nsw nuw : Bool) :
    x.trunc dst nsw nuw hlt ⊒ RISCV.Reg.toInt reg dst := by
  cases x with
  | poison => simp [Data.LLVM.Int.trunc, Data.LLVM.Int.isRefinedBy, Id.run]
  | val bits =>
    have hreg := hr bits rfl
    simp [Data.LLVM.Int.trunc, RISCV.Reg.toInt, hreg, Id.run,
      BitVec.setWidth_setWidth_of_le bits hw]
    by_cases hs : nsw = true ∧ ¬(bits.setWidth dst).signExtend src = bits
    · simp [hs, Data.LLVM.Int.isRefinedBy, pure]
    · by_cases hu : nuw = true ∧ ¬(bits.setWidth dst).setWidth src = bits <;>
        simp [hs,hu,Data.LLVM.Int.isRefinedBy,pure]

/-- If the source fits in a register, any-extension may choose the register's
    existing high bits, including for results wider than a register. -/
private theorem anyext_reg_refinement {src dst : Nat} (hw : src ≤ 64) (hlt : src < dst)
    (x : Data.LLVM.Int src) (reg : Data.RISCV.Reg)
    (hr : ∀ bits, x = .val bits → reg.val = bits.setWidth 64) :
    ∃ msb, x.ext dst msb hlt ⊒ RISCV.Reg.toInt reg dst := by
  cases x with
  | poison => exact ⟨0,by simp [Data.LLVM.Int.ext, Data.LLVM.Int.isRefinedBy, Id.run]⟩
  | val bits =>
    have hreg := hr bits rfl
    have hx : RISCV.Reg.toInt reg src = .val bits := by
      simp [RISCV.Reg.toInt, hreg, BitVec.setWidth_setWidth_of_le bits hw]
    simpa only [hx] using Data.RISCV.anyext_of_reg_refinement src dst hlt reg

theorem gmirTrunc_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirTrunc_pattern := by
  simpIselSemantics
  intro ⟨src,hs⟩ ⟨dst,hd⟩ value hc props hv hguard
  cases src <;> dsimp only at hguard <;> try contradiction
  cases dst <;> dsimp only at hguard <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
  obtain ⟨hw,hlegal⟩ := hguard
  rename_i srcType dstType
  cases value <;> simp [RuntimeValue.Conforms] at hc
  cases hc
  rename_i x
  simp [isel]
  intro mem
  by_cases hle : srcType.bitwidth ≤ dstType.bitwidth
  · simp [hle]
  · simp [hle]
    intro reg hr
    simpa [RuntimeValue.isRefinedBy, RISCV.Reg.toInt] using
      trunc_reg_refinement hw (Nat.lt_of_not_ge hle) x reg hr props.nsw props.nuw

theorem gmirAnyext_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirAnyext_pattern := by
  simpIselSemantics
  intro ⟨src,hs⟩ ⟨dst,hd⟩ value hc props hv hguard
  cases src <;> dsimp only at hguard <;> try contradiction
  cases dst <;> dsimp only at hguard <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
  obtain ⟨hw,hlegal⟩ := hguard
  rename_i srcType dstType
  cases value <;> simp [RuntimeValue.Conforms] at hc
  cases hc
  rename_i x
  simp [isel]
  intro mem reg hr
  by_cases hle : dstType.bitwidth ≤ srcType.bitwidth
  · simp [hle]
  · simp [hle,
      isel, CTree.tau_def, Sim.pure_tau]
    simp [RuntimeValue.isRefinedBy]
    exact
      anyext_reg_refinement hw
        (GMIR.interpretOpCTree._proof_1 srcType.bitwidth dstType
          (Eq.mpr_not (Eq.refl (dstType.bitwidth ≤ srcType.bitwidth)) (of_eq_false (eq_false hle))))
        x reg hr

/-! ## Pointer casts

`gmirPtrIntCast_pattern` lowers `g_ptrtoint` and `g_inttoptr` to a round trip through a register.
The legalizer accepts only the pointer and the 64-bit integer, which the register holds exactly:
a defined address is the register's bits, and a poison one may become any register. -/

theorem gmirPtrToInt_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirPtrIntCast_pattern .g_ptrtoint) := by
  simpIselSemantics
  intro src dst value hc props hv hlegal
  obtain ⟨⟨s, rfl⟩, ⟨p, rfl⟩⟩ := isLegal_ptrtoint_types dst src props hlegal
  simp only [RuntimeValue.Conforms.llvmPointerType] at hc
  rcases hc with ⟨x, rfl⟩
  simp [isel, ←Attribute.integerType_eq_of]
  intro reg hr
  cases x <;> simp_all [RuntimeValue.isRefinedBy, Data.LLVM.Ptr.toInt, Data.LLVM.Int.isRefinedBy]

theorem   gmirIntToPtr_pattern_valid :
    Puddle.CTree.Pattern.Valid (gmirPtrIntCast_pattern .g_inttoptr) := by
  simpIselSemantics
  intro src dst value hc props hv hlegal
  obtain ⟨⟨p, rfl⟩, ⟨s, rfl⟩⟩ := isLegal_inttoptr_types dst src props hlegal
  simp only [RuntimeValue.Conforms.integerType] at hc
  rcases hc with ⟨x, rfl⟩
  simp [isel]
  intro mem reg hr
  cases x <;> simp_all [RuntimeValue.isRefinedBy, MemoryState.ptrFromInt, MemoryState.decode,
    Data.LLVM.Ptr.isRefinedBy]

/- The checked wide witnesses below document failures of the unguarded register
   round trips. The selector guards exclude precisely the widths that lose defined bits. -/

theorem gmirAnyextOfReg_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirAnyextOfReg_pattern := by
  simpIselSemantics
  intro regType reg src _castprops _hcastVerified value mem mem' hcast dst p
    _hanyVerified hlegal memory
  cases value <;> simp [isel]
  rcases src with ⟨sa, hs⟩
  cases sa <;> dsimp [Builtin.interpretUnrealizedConversionCastCTree] at hcast
  all_goals simp -failIfUnchanged [isel] at hcast
  all_goals try simp [fail, CTree.trigger_def, Bind.bind, _root_.CTree.CTree.bind_vis] at hcast
  rcases hcast with ⟨⟨rfl, h⟩, rfl⟩
  cases h
  rcases dst with ⟨da, hd⟩
  cases da <;> simp -failIfUnchanged [isel]
  split
  · simp [isel]
  · simp [isel, RISCV.Reg.toInt, Data.LLVM.Int.ext, Id.run]
    simp only [CTree.tau_def, Sim.pure_tau]
    rename_i srcTy dstTy hlt
    refine ⟨reg.val.extractLsb' srcTy.bitwidth (dstTy.bitwidth - srcTy.bitwidth), ?_⟩
    simp [isel, RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy]
    simp only [Data.LLVM.Int.cast]
    ext i
    simp
    grind

theorem sext16_pattern_valid :
    Puddle.CTree.Pattern.Valid sext16_pattern := by
  simpIselSemantics
  intro sign ⟨width, sign'⟩ a p _hverified hwidth hlegal
  have hw : width = 32 ∨ width = 64 := by
    rcases isLegal_ext_result .g_sext (by simp) _ _ _ hlegal with ⟨t, h⟩ | ⟨t, h⟩ <;>
      first
      | exact Or.inl (congrArg IntegerType.bitwidth (IsTypeAttr.of_injective h))
      | exact Or.inr (congrArg IntegerType.bitwidth (IsTypeAttr.of_injective h))
  rcases hw with rfl | rfl <;>
    simp [isel, ←Attribute.integerType_eq_of, RuntimeValue.isRefinedBy] <;>
    intros <;> cases a <;> simp_all <;> veir_bv_decide

theorem sext32_pattern_valid :
    Puddle.CTree.Pattern.Valid sext32_pattern := by
  simpIselSemantics
  intro sign ⟨width, sign'⟩ a p _hverified hwidth hlegal
  have hw : width = 32 ∨ width = 64 := by
    rcases isLegal_ext_result .g_sext (by simp) _ _ _ hlegal with ⟨t, h⟩ | ⟨t, h⟩ <;>
      first
      | exact Or.inl (congrArg IntegerType.bitwidth (IsTypeAttr.of_injective h))
      | exact Or.inr (congrArg IntegerType.bitwidth (IsTypeAttr.of_injective h))
  rcases hw with rfl | rfl <;>
    simp [isel, ←Attribute.integerType_eq_of, RuntimeValue.isRefinedBy] <;>
    intros <;> cases a <;> simp_all <;> veir_bv_decide

theorem sextInReg8_valid :
    Puddle.CTree.Pattern.Valid (sextInRegExt_pattern 8 .sextb ()) := by
  simpIselSemantics
  intro src sign value hc props hsz hv hlegal mem
  have ht := hv.gmir_sext_inreg_type_eq
  subst src
  rcases props with ⟨sz⟩
  have hs : sz = 8#64 := BitVec.eq_of_toNat_eq hsz
  subst sz
  simp at hc
  rcases hc with ⟨x, rfl⟩
  simp [isel, hsz, RuntimeValue.isRefinedBy]
  intro r hr
  cases x <;> simp_all [Data.LLVM.Int.trunc, Data.LLVM.Int.sext, Id.run] <;> veir_bv_decide

theorem sextInReg16_valid :
    Puddle.CTree.Pattern.Valid (sextInRegExt_pattern 16 .sexth ()) := by
  simpIselSemantics
  intro src sign value hc props hsz hv hlegal mem
  have ht := hv.gmir_sext_inreg_type_eq
  subst src
  rcases props with ⟨sz⟩
  have hs : sz = 16#64 := BitVec.eq_of_toNat_eq hsz
  subst sz
  simp at hc
  rcases hc with ⟨x, rfl⟩
  simp [isel, hsz, RuntimeValue.isRefinedBy]
  intro r hr
  cases x <;> simp_all [Data.LLVM.Int.trunc, Data.LLVM.Int.sext, Id.run] <;> veir_bv_decide

theorem sextInReg32_valid :
    Puddle.CTree.Pattern.Valid (sextInRegExt_pattern 32 .sextw ()) := by
  simpIselSemantics
  intro src sign value hc props hsz hv hlegal mem
  have ht := hv.gmir_sext_inreg_type_eq
  subst src
  rcases props with ⟨sz⟩
  have hs : sz = 32#64 := BitVec.eq_of_toNat_eq hsz
  subst sz
  simp at hc
  rcases hc with ⟨x, rfl⟩
  simp [isel, hsz, RuntimeValue.isRefinedBy]
  intro r hr
  cases x <;> simp_all [Data.LLVM.Int.trunc, Data.LLVM.Int.sext, Id.run] <;> veir_bv_decide

private theorem sext_low_shift (x : BitVec 64) (w : Nat) (hpos : 0 < w) (hle : w ≤ 64) :
    (x.setWidth w).signExtend 64 = (x <<< (64 - w)).sshiftRight (64 - w) := by
  ext i
  simp [BitVec.getElem_signExtend, BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft]
  grind

theorem sextInRegShift_pattern_valid :
    Puddle.CTree.Pattern.Valid sextInRegShift_pattern := by
  simpIselSemantics
  intro src sign value hc props h8 h16 h32 hv hlegal mem
  have ht := hv.gmir_sext_inreg_type_eq
  subst src
  have hb := hv.gmir_sext_inreg_size_bounds
  simp at hc
  rcases hc with ⟨x, rfl⟩
  simp [isel]
  have hlo : (1#64).sle props.sz = true := BitVec.sle_iff_toInt_le.mpr hb.1
  have hhi : props.sz.slt (64#64) = true := BitVec.slt_iff_toInt_lt.mpr hb.2
  have hbits : (0#64).ult props.sz = true ∧ props.sz.ult (64#64) = true := by veir_bv_decide
  have hpos : 0 < props.sz.toNat := BitVec.ult_iff_toNat_lt.mp hbits.1
  have hlt : props.sz.toNat < 64 := BitVec.ult_iff_toNat_lt.mp hbits.2
  simp [isel, RuntimeValue.isRefinedBy, Nat.not_le.mpr hlt]
  intro r hr
  have himm : (mkRISCVImm (64 - ↑props.sz.toNat)).immField 6 = (64#64 - props.sz).setWidth 6 := by
    simp only [mkRISCVImm, RISCVImmediateProperties.immField, Int.sub_eq_add_neg,
      BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
    veir_bv_decide
  have hamount : ((64#64 - props.sz).setWidth 6).toNat = 64 - props.sz.toNat := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hlt))]
    exact Nat.mod_eq_of_lt (Nat.sub_lt (by veir_bv_decide) hpos)
  cases x <;> simp_all [Data.LLVM.Int.trunc, Data.LLVM.Int.sext, Id.run, Data.LLVM.Int.isRefinedBy]
  all_goals rw [sext_low_shift _ _ hpos (Nat.le_of_lt hlt)]
  all_goals simp [Data.RISCV.srai, Data.RISCV.slli, hamount, hr]

theorem zext16_pattern_valid :
    Puddle.CTree.Pattern.Valid zext16_pattern := by
  simpIselSemantics
  intro sign ⟨width, sign'⟩ a p _hverified hwidth hlegal
  have hw : width = 32 ∨ width = 64 := by
    rcases isLegal_ext_result .g_zext (by simp) _ _ _ hlegal with ⟨t, h⟩ | ⟨t, h⟩ <;>
      first
      | exact Or.inl (congrArg IntegerType.bitwidth (IsTypeAttr.of_injective h))
      | exact Or.inr (congrArg IntegerType.bitwidth (IsTypeAttr.of_injective h))
  rcases hw with rfl | rfl <;>
    simp [isel, ←Attribute.integerType_eq_of, RuntimeValue.isRefinedBy] <;>
    intros <;> cases a <;> simp_all <;> veir_bv_decide

theorem zext32_pattern_valid :
    Puddle.CTree.Pattern.Valid zext32_pattern := by
  simpIselSemantics
  intro sign ⟨width, sign'⟩ a p _hverified hwidth hlegal
  have hw : width = 32 ∨ width = 64 := by
    rcases isLegal_ext_result .g_zext (by simp) _ _ _ hlegal with ⟨t, h⟩ | ⟨t, h⟩ <;>
      first
      | exact Or.inl (congrArg IntegerType.bitwidth (IsTypeAttr.of_injective h))
      | exact Or.inr (congrArg IntegerType.bitwidth (IsTypeAttr.of_injective h))
  rcases hw with rfl | rfl <;>
    simp [isel, ←Attribute.integerType_eq_of, RuntimeValue.isRefinedBy] <;>
    intros <;> cases a <;> simp_all <;> veir_bv_decide

/-- Truncation through a 64-bit register loses a defined bit above bit 63. -/
theorem gmirTrunc_wide_counterexample :
    ¬ (RuntimeValue.int 128
      ((Data.LLVM.Int.val (1#129 <<< 100)).trunc 128 false false (by veir_bv_decide)) ⊒
      RuntimeValue.int 128 (.val 0)) := by
  simp [RuntimeValue.isRefinedBy]
  veir_bv_decide

/-- Any extension must preserve the defined low source bits, including bit 100. -/
theorem gmirAnyext_wide_counterexample (msb : BitVec 1) :
    ¬ (RuntimeValue.int 129
      ((Data.LLVM.Int.val (1#128 <<< 100)).ext 129 msb (by veir_bv_decide)) ⊒
      RuntimeValue.int 129 (.val 0)) := by
  simp [RuntimeValue.isRefinedBy]
  veir_bv_decide

/-- A raw width-mismatched operation fails refinement; verification excludes it. -/
theorem sextInReg_width_counterexample :
    ¬ (RuntimeValue.int 128
      (((Data.LLVM.Int.val (1#128)).trunc 8 false false (by veir_bv_decide)).sext 128 (by veir_bv_decide)) ⊒
      RuntimeValue.int 64 (.val 1)) := by
  simp [RuntimeValue.isRefinedBy]

theorem sextInReg16_width_counterexample :
    ¬ (RuntimeValue.int 128
      (((Data.LLVM.Int.val (1#128)).trunc 16 false false (by veir_bv_decide)).sext 128 (by veir_bv_decide)) ⊒
      RuntimeValue.int 64 (.val 1)) := by
  simp [RuntimeValue.isRefinedBy]

theorem sextInReg32_width_counterexample :
    ¬ (RuntimeValue.int 128
      (((Data.LLVM.Int.val (1#128)).trunc 32 false false (by veir_bv_decide)).sext 128 (by veir_bv_decide)) ⊒
      RuntimeValue.int 64 (.val 1)) := by
  simp [RuntimeValue.isRefinedBy]

theorem sextInRegShift_width_counterexample :
    ¬ (RuntimeValue.int 128
      (((Data.LLVM.Int.val (1#128)).trunc 7 false false (by veir_bv_decide)).sext 128 (by veir_bv_decide)) ⊒
      RuntimeValue.int 64 (.val 1)) := by
  simp [RuntimeValue.isRefinedBy]

end Casts

/-! ## RISC-V loads refine LLVM loads -/

section MemoryLemmas

-- The load and store proofs both bitblast successful alignment checks. Realize
-- the unit encoding here so their generated SAT helpers have a shared owner.
run_meta do
  discard <| Lean.Meta.Tactic.BVDecide.Normalize.getEnumToBitVecFor ``PUnit
  discard <| Lean.Meta.Tactic.BVDecide.Normalize.getEqIffEnumToBitVecEqFor ``PUnit
  discard <| Lean.Meta.Tactic.BVDecide.Normalize.getEnumToBitVecLeFor ``PUnit

/-- The memory-width matcher accepts only full-byte integers and 64-bit pointers. -/
theorem memAccessWidth_cases {type : TypeAttr} {bytes : Nat}
    (h : memAccessWidth? type = some bytes) :
    (∃ sign, type = TypeAttr.of IntegerType ⟨8 * bytes, sign⟩) ∨
    (∃ pointer : LLVM.PointerType, type = TypeAttr.of LLVM.PointerType pointer ∧ bytes = 8) := by
  rcases type with ⟨attr, ht⟩
  cases attr <;> simp only [memAccessWidth?] at h <;>
    simp only [Option.bind_eq_bind, Option.bind_none, 
      Option.pure_def] at h <;> try contradiction
  case integerType t =>
    rcases t with ⟨w, sign⟩
    by_cases hm : w % 8 = 0
    · by_cases hz : w = 0
      · simp [failure, guard, hz, DataLayout.getTypeSize, DataLayout.riscv64,
          DataLayout.queryRISCV64, -Attribute.integerType_eq_of] at h
      · simp [failure, guard, hm, hz, DataLayout.getTypeSize, DataLayout.riscv64,
          DataLayout.queryRISCV64, DataLayout.scalarInfo, -Attribute.integerType_eq_of] at h
        split at h
        · simp only [Option.bind_some, Option.some.injEq] at h
          have hw : w = 8 * bytes := by omega
          subst w
          exact .inl ⟨sign, rfl⟩
        · simp at h
    · simp [failure, guard, hm] at h
  case llvmPointerType p =>
    have hb : 8 = bytes := by
      simpa [DataLayout.getTypeSize, DataLayout.riscv64, DataLayout.queryRISCV64,
        DataLayout.scalarInfo, guard, failure, instAlternativeOption,
        -Attribute.llvmPointerType_eq_of] using h
    cases hb
    exact .inr ⟨p, rfl, rfl⟩

/-- A successful 16-bit LLVM load is refined by the low bits of the matching RISC-V load. -/
theorem llvmLoad16_riscvLoad (memory : MemoryState) (p : Data.Pointer)
    (sign : IntegerType.Signedness) (value : RuntimeValue)
    (h : memory.llvmLoad p (TypeAttr.of IntegerType ⟨16, sign⟩) = .ok value)
    (ext : LoadExtension) :
    ∃ bits : BitVec 64, riscvLoad memory p.address.toBitVec 2 ext = .ok (bits, memory) ∧
      value ⊒ RuntimeValue.int 16 (.val (bits.setWidth 16)) := by
  simp only [MemoryState.llvmLoad, TypeAttr.of_val, ←Attribute.integerType_eq_of] at h
  split at h
  · contradiction
  cases hl : memory.load p 2 <;> simp only [hl, Interp.bind_ok, Interp.bind_ub, Interp.bind_fail] at h
  all_goals try contradiction
  rename_i bytes
  cases hp : memory.hasPoison p 2 <;>
    simp only [hp, Interp.bind_ok, Interp.bind_ub, Interp.bind_fail] at h
  all_goals try contradiction
  rename_i poison
  cases poison <;> simp only [Bool.false_eq_true, ↓reduceIte, Interp.pure_eq, Interp.ok.injEq] at h <;>
    subst value
  all_goals refine ⟨(match ext with
      | .signExt => (bytes.toBitVecLE 16).signExtend 64
      | .zeroExt => (bytes.toBitVecLE 16).setWidth 64), ?_, ?_⟩
  all_goals try simp [riscvLoad, MemoryState.decode, hl]
  all_goals cases ext <;> simp [RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy]
  all_goals veir_bv_decide

/-- A successful 32-bit LLVM load is refined by the low bits of the matching RISC-V load. -/
theorem llvmLoad32_riscvLoad (memory : MemoryState) (p : Data.Pointer)
    (sign : IntegerType.Signedness) (value : RuntimeValue)
    (h : memory.llvmLoad p (TypeAttr.of IntegerType ⟨32, sign⟩) = .ok value)
    (ext : LoadExtension) :
    ∃ bits : BitVec 64, riscvLoad memory p.address.toBitVec 4 ext = .ok (bits, memory) ∧
      value ⊒ RuntimeValue.int 32 (.val (bits.setWidth 32)) := by
  simp only [MemoryState.llvmLoad, TypeAttr.of_val, ←Attribute.integerType_eq_of] at h
  split at h
  · contradiction
  cases hl : memory.load p 4 <;> simp only [hl, Interp.bind_ok, Interp.bind_ub, Interp.bind_fail] at h
  all_goals try contradiction
  rename_i bytes
  cases hp : memory.hasPoison p 4 <;>
    simp only [hp, Interp.bind_ok, Interp.bind_ub, Interp.bind_fail] at h
  all_goals try contradiction
  rename_i poison
  cases poison <;> simp only [Bool.false_eq_true, ↓reduceIte, Interp.pure_eq, Interp.ok.injEq] at h <;>
    subst value
  all_goals refine ⟨(match ext with
      | .signExt => (bytes.toBitVecLE 32).signExtend 64
      | .zeroExt => (bytes.toBitVecLE 32).setWidth 64), ?_, ?_⟩
  all_goals try simp [riscvLoad, MemoryState.decode, hl]
  all_goals cases ext <;> simp [RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy]
  all_goals veir_bv_decide

/-- A successful 8-bit LLVM load is refined by the low bits of the matching RISC-V load. -/
theorem llvmLoad8_riscvLoad (memory : MemoryState) (p : Data.Pointer)
    (sign : IntegerType.Signedness) (value : RuntimeValue)
    (h : memory.llvmLoad p (TypeAttr.of IntegerType ⟨8, sign⟩) = .ok value)
    (ext : LoadExtension) :
    ∃ bits : BitVec 64, riscvLoad memory p.address.toBitVec 1 ext = .ok (bits, memory) ∧
      value ⊒ RuntimeValue.int 8 (.val (bits.setWidth 8)) := by
  simp only [MemoryState.llvmLoad, TypeAttr.of_val, ←Attribute.integerType_eq_of] at h
  split at h
  · contradiction
  cases hl : memory.load p 1 <;> simp only [hl, Interp.bind_ok, Interp.bind_ub, Interp.bind_fail] at h
  all_goals try contradiction
  rename_i bytes
  have hsize := MemoryState.load_size hl
  cases hp : memory.hasPoison p 1 <;>
    simp only [hp, Interp.bind_ok, Interp.bind_ub, Interp.bind_fail] at h
  all_goals try contradiction
  rename_i poison
  cases poison <;> simp only [Bool.false_eq_true, ↓reduceIte, Interp.pure_eq, Interp.ok.injEq] at h <;>
    subst value
  all_goals refine ⟨(match ext with
      | .signExt => (bytes.toBitVecLE 8).signExtend 64
      | .zeroExt => (bytes.toBitVecLE 8).setWidth 64), ?_, ?_⟩
  all_goals try simp [riscvLoad, MemoryState.decode, hl]
  all_goals cases ext <;> simp [RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy, byteArray_toBitVecLE8 bytes hsize]
  all_goals veir_bv_decide

/-- A successful 64-bit LLVM load is refined by the low bits of the matching RISC-V load. -/
theorem llvmLoad64_riscvLoad (memory : MemoryState) (p : Data.Pointer)
    (sign : IntegerType.Signedness) (value : RuntimeValue)
    (h : memory.llvmLoad p (TypeAttr.of IntegerType ⟨64, sign⟩) = .ok value)
    (ext : LoadExtension) :
    ∃ bits : BitVec 64, riscvLoad memory p.address.toBitVec 8 ext = .ok (bits, memory) ∧
      value ⊒ RuntimeValue.int 64 (.val (bits.setWidth 64)) := by
  simp only [MemoryState.llvmLoad, TypeAttr.of_val, ←Attribute.integerType_eq_of] at h
  split at h
  · contradiction
  cases hl : memory.load p 8 <;> simp only [hl, Interp.bind_ok, Interp.bind_ub, Interp.bind_fail] at h
  all_goals try contradiction
  rename_i bytes
  have hsize := MemoryState.load_size hl
  cases hp : memory.hasPoison p 8 <;>
    simp only [hp, Interp.bind_ok, Interp.bind_ub, Interp.bind_fail] at h
  all_goals try contradiction
  rename_i poison
  cases poison <;> simp only [Bool.false_eq_true, ↓reduceIte, Interp.pure_eq, Interp.ok.injEq] at h <;>
    subst value
  all_goals refine ⟨(match ext with
      | .signExt => (bytes.toBitVecLE 64).signExtend 64
      | .zeroExt => (bytes.toBitVecLE 64).setWidth 64), ?_, ?_⟩
  all_goals try simp [riscvLoad, MemoryState.decode, hl]
  all_goals cases ext <;> simp [RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy, byteArray_toBitVecLE64 bytes hsize]
  all_goals veir_bv_decide

theorem llvmLoad_integer_riscvLoad (memory : MemoryState) (p : Data.Pointer)
    (bytes : Nat) (hb : bytes ∈ [1, 2, 4, 8]) (sign : IntegerType.Signedness)
    (value : RuntimeValue)
    (h : memory.llvmLoad p (TypeAttr.of IntegerType ⟨8 * bytes, sign⟩) = .ok value)
    (ext : LoadExtension) :
    ∃ bits : BitVec 64, riscvLoad memory p.address.toBitVec bytes ext = .ok (bits, memory) ∧
      value ⊒ RuntimeValue.int (8 * bytes) (.val (bits.setWidth (8 * bytes))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact llvmLoad8_riscvLoad memory p sign value h ext
  · exact llvmLoad16_riscvLoad memory p sign value h ext
  · exact llvmLoad32_riscvLoad memory p sign value h ext
  · exact llvmLoad64_riscvLoad memory p sign value h ext

/-- Pointer loads use the same physical bits; a poisoned source pointer permits any target. -/
theorem llvmLoad_pointer_riscvLoad (memory : MemoryState) (p : Data.Pointer)
    (pointer : LLVM.PointerType) (value : RuntimeValue)
    (h : memory.llvmLoad p (TypeAttr.of LLVM.PointerType pointer) = .ok value) :
    ∃ bits : BitVec 64, riscvLoad memory p.address.toBitVec 8 .zeroExt = .ok (bits, memory) ∧
      value ⊒ RuntimeValue.addr (memory.ptrFromInt (.val bits)) := by
  simp only [MemoryState.llvmLoad, TypeAttr.of_val, ←Attribute.llvmPointerType_eq_of] at h
  split at h
  · contradiction
  simp only [MemoryState.loadByte, Nat.reduceMod, ne_eq, not_true_eq_false, ↓reduceIte,
    Nat.reduceDiv] at h
  cases hp : memory.loadPoison p 8 <;> simp [hp] at h
  all_goals try contradiction
  rename_i mask
  cases hl : memory.load p 8 <;> simp [hl] at h
  all_goals try contradiction
  rename_i bytes
  subst value
  refine ⟨bytes.toBitVecLE 64, ?_, ?_⟩
  · simp [riscvLoad, MemoryState.decode, hl]
  · by_cases hm : mask.toBitVecLE 64 = 0#64
    all_goals simp [MemoryState.ptrOfByte, RuntimeValue.isRefinedBy, Data.LLVM.Ptr.isRefinedBy,
      MemoryState.ptrFromInt, MemoryState.decode, Data.LLVM.Byte.toUInt64, hm]
    change (UInt64.ofBitVec (bytes.toBitVecLE 64)) =
      UInt64.ofBitVec (bytes.toBitVecLE 64) &&& (-1 : UInt64)
    simp only [UInt64.and_neg_one]

end MemoryLemmas

/-! ## Addresses -/

section MemoryAddressLemmas

private def mapIndex (f : α → β) : GEPIndex α → GEPIndex β
  | .const c => .const c
  | .dynamic x => .dynamic (f x)

private def decodeStep [Inhabited α] (dynamic : Array α)
    (s : Nat × Array (GEPIndex α)) (raw : Int) : Nat × Array (GEPIndex α) :=
  if raw = -2147483648 then (s.1 + 1, s.2.push (.dynamic dynamic[s.1]!))
  else (s.1, s.2.push (.const raw))

private theorem decode_fold [Inhabited α] (raw : Array Int) (dynamic : Array α) :
    GEPIndex.decode raw dynamic = (raw.foldl (decodeStep dynamic) (0, #[])).2 := by
  unfold GEPIndex.decode
  simp only [←apply_ite (pure (f := Id)), ←apply_ite ForInStep.yield,
    Array.forIn_pure_yield_eq_foldl]
  rfl

private theorem decode_fold_map [Inhabited α] [Inhabited β] (f : α → β)
    (raw : List Int) (dynamic : Array α) (n : Nat) (out : Array (GEPIndex α))
    (h : n + (raw.filter (· == -2147483648)).length ≤ dynamic.size) :
    raw.foldl (decodeStep (dynamic.map f)) (n, out.map (mapIndex f)) =
      let result := raw.foldl (decodeStep dynamic) (n, out)
      (result.1, result.2.map (mapIndex f)) := by
  induction raw generalizing n out with
  | nil => rfl
  | cons a raw ih =>
    by_cases ha : a = -2147483648
    · have hn : n < dynamic.size := by simp [ha] at h; grind
      simp only [List.foldl_cons, decodeStep, ha, ↓reduceIte]
      simpa [mapIndex, Array.map_push, getElem!_pos, hn] using
        ih (n + 1) (out.push (.dynamic dynamic[n]!)) (by simp [ha] at h; grind)
    · simp only [List.foldl_cons, decodeStep, ha, ↓reduceIte]
      simpa [mapIndex, Array.map_push] using
        ih n (out.push (.const a)) (by simpa [ha] using h)

private theorem decode_map [Inhabited α] [Inhabited β] (f : α → β)
    (raw : Array Int) (dynamic : Array α)
    (h : (raw.filter (· == -2147483648)).size ≤ dynamic.size) :
    GEPIndex.decode raw (dynamic.map f) = (GEPIndex.decode raw dynamic).map (mapIndex f) := by
  simp only [decode_fold, ←Array.foldl_toList]
  have hm := decode_fold_map f raw.toList dynamic 0 #[]
    (by simpa only [←Array.toList_filter, Array.length_toList, Nat.zero_add] using h)
  simpa using congrArg Prod.snd hm

private def mapStep (f : σ → τ) : ForInStep σ → ForInStep τ
  | .done s => .done (f s)
  | .yield s => .yield (f s)

private theorem forIn_state_map (xs : List α) (f : σ → τ)
    (step : α → σ → Option (ForInStep σ)) (step' : α → τ → Option (ForInStep τ))
    (h : ∀ a s, step' a (f s) = (step a s).map (mapStep f)) (init : σ) :
    forIn xs (f init) step' = (forIn xs init step).map f := by
  induction xs generalizing init with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons, h]
    cases he : step a init with
    | none => simp
    | some s => cases s <;> simp [mapStep, ih]

private def gepStep (layout : DataLayout) (index : GEPIndex α)
    (s : Int × Array (α × Nat) × Attribute) : Option (ForInStep (Int × Array (α × Nat) × Attribute)) := do
  match s.2.2, index with
  | .llvmArrayType {type, ..}, index =>
    let stride ← layout.getTypeAllocSize type
    match index with
    | .const c => return .yield (s.1 + c * stride, s.2.1, type)
    | .dynamic v => return .yield (s.1, s.2.1.push (v, stride), type)
  | .llvmStructType {packed, body, ..}, .const c =>
    let (offsets, _) := structLayout (←body.mapM layout.query) packed
    return .yield (s.1 + offsets[c.toNat]!, s.2.1, body[c.toNat]!)
  | _, _ => none

private theorem gepOffsets_forIn (layout : DataLayout) (ty : Attribute) (xs : Array (GEPIndex α)) :
    layout.gepOffsets ty xs = do
      let s ← forIn xs (0, #[], Attribute.llvmArrayType {size := 0, type := ty}) (gepStep layout)
      return (s.1, s.2.1) := by
  unfold DataLayout.gepOffsets gepStep
  rfl

private def mapGepState (f : α → β) (s : Int × Array (α × Nat) × Attribute) :
    Int × Array (β × Nat) × Attribute :=
  (s.1, s.2.1.map (fun (a, n) => (f a, n)), s.2.2)

private theorem gepStep_map (f : α → β) (layout : DataLayout) (index : GEPIndex α)
    (s : Int × Array (α × Nat) × Attribute) :
    gepStep layout (mapIndex f index) (mapGepState f s) =
      (gepStep layout index s).map (mapStep (mapGepState f)) := by
  rcases s with ⟨offset, dynamic, ty⟩
  cases ty <;> cases index <;>
    simp only [gepStep, mapIndex, mapGepState, 
      Option.map_none, pure]
  all_goals rename_i type value
  all_goals cases type
  all_goals simp only [
    Bind.bind, Option.bind]
  all_goals split <;> simp_all only [Option.map_none, Option.map_some,
    mapStep, mapGepState, Array.map_push]

private theorem gepOffsets_map (f : α → β) (layout : DataLayout)
    (ty : Attribute) (xs : Array (GEPIndex α)) :
    layout.gepOffsets ty (xs.map (mapIndex f)) =
      (layout.gepOffsets ty xs).map
        (fun (offset, dynamic) => (offset, dynamic.map (fun (a, n) => (f a, n)))) := by
  simp only [gepOffsets_forIn, ←Array.forIn_toList]
  simp only [Array.toList_map, List.forIn_map]
  let init : Int × Array (α × Nat) × Attribute :=
    (0, #[], .llvmArrayType {size := 0, type := ty})
  have hm := forIn_state_map xs.toList (mapGepState f) (gepStep layout)
    (fun index => gepStep layout (mapIndex f index)) (gepStep_map f layout) init
  have hm' :
      forIn xs.toList (0, #[], Attribute.llvmArrayType {size := 0, type := ty})
        (fun index => gepStep layout (mapIndex f index)) =
      (forIn xs.toList init (gepStep layout)).map (mapGepState f) := by
    simpa only [init, mapGepState, Array.map_empty] using hm
  rw [hm']
  cases hloop : forIn xs.toList init (gepStep layout) <;> rfl

private def constantBits (idxs : Array GMIRConstantProperties) : Array (BitVec 64) :=
  idxs.map (fun idx => BitVec.ofInt 64 idx.value.value)

private theorem decode_fold_valid [Inhabited α] (P : α → Prop) (raw : List Int)
    (dynamic : Array α) (n : Nat) (out : Array (GEPIndex α))
    (hd : ∀ x ∈ dynamic, P x)
    (ho : ∀ x, GEPIndex.dynamic x ∈ out → P x)
    (h : n + (raw.filter (· == -2147483648)).length ≤ dynamic.size) :
    ∀ x, GEPIndex.dynamic x ∈ (raw.foldl (decodeStep dynamic) (n, out)).2 → P x := by
  induction raw generalizing n out with
  | nil => exact ho
  | cons a raw ih =>
    by_cases ha : a = -2147483648
    · have hn : n < dynamic.size := by simp [ha] at h; omega
      simp only [List.foldl_cons, decodeStep, ha, ↓reduceIte]
      apply ih (n + 1) (out.push (.dynamic dynamic[n]!))
      · intro x hx
        simp only [Array.mem_push, GEPIndex.dynamic.injEq] at hx
        rcases hx with hx | rfl
        · exact ho x hx
        · exact hd _ (by simp [getElem!_pos, hn])
      · simp [ha] at h; omega
    · simp only [List.foldl_cons, decodeStep, ha, ↓reduceIte]
      apply ih n (out.push (.const a))
      · intro x hx
        simp only [Array.mem_push, reduceCtorEq, or_false] at hx
        exact ho x hx
      · simpa [ha] using h

private theorem decode_valid [Inhabited α] (P : α → Prop) (raw : Array Int)
    (dynamic : Array α) (hd : ∀ x ∈ dynamic, P x)
    (h : (raw.filter (· == -2147483648)).size ≤ dynamic.size) :
    ∀ x, GEPIndex.dynamic x ∈ GEPIndex.decode raw dynamic → P x := by
  simp only [decode_fold, ←Array.foldl_toList]
  exact decode_fold_valid P raw.toList dynamic 0 #[] hd (by simp)
    (by simpa only [←Array.toList_filter, Array.length_toList, Nat.zero_add] using h)

private theorem gepStep_valid (P : α → Prop) (layout : DataLayout) (index : GEPIndex α)
    (s : Int × Array (α × Nat) × Attribute) (next : ForInStep (Int × Array (α × Nat) × Attribute))
    (hi : ∀ x, index = .dynamic x → P x)
    (hs : ∀ pair ∈ s.2.1, P pair.1) (h : gepStep layout index s = some next) :
    ∀ pair ∈ next.value.2.1, P pair.1 := by
  rcases s with ⟨offset, dynamic, ty⟩
  cases ty <;> cases index <;> simp only [gepStep, reduceCtorEq] at h
  all_goals rename_i type value
  all_goals cases type
  all_goals simp only [Bind.bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  all_goals obtain ⟨_, _, rfl⟩ := h
  all_goals simp_all
  all_goals grind

private theorem gepLoop_valid (P : α → Prop) (layout : DataLayout) (xs : List (GEPIndex α))
    (s t : Int × Array (α × Nat) × Attribute)
    (hi : ∀ index ∈ xs, ∀ x, index = .dynamic x → P x)
    (hs : ∀ pair ∈ s.2.1, P pair.1)
    (h : forIn xs s (gepStep layout) = some t) :
    ∀ pair ∈ t.2.1, P pair.1 := by
  induction xs generalizing s with
  | nil => cases h; exact hs
  | cons index xs ih =>
    simp only [List.forIn_cons] at h
    cases he : gepStep layout index s with
    | none => simp [he] at h
    | some next =>
      have hn := gepStep_valid P layout index s next (hi index (by simp)) hs he
      cases next with
      | done t' => simp [he] at h; cases h; exact hn
      | yield s' =>
        simp [he] at h
        exact ih s' (fun index hx => hi index (by simp [hx])) hn h

private theorem gepOffsets_valid (P : α → Prop) (layout : DataLayout) (ty : Attribute)
    (xs : Array (GEPIndex α)) (base : Int) (dynamic : Array (α × Nat))
    (hi : ∀ x, GEPIndex.dynamic x ∈ xs → P x)
    (h : layout.gepOffsets ty xs = some (base, dynamic)) :
    ∀ pair ∈ dynamic, P pair.1 := by
  rw [gepOffsets_forIn, ←Array.forIn_toList] at h
  cases he : forIn xs.toList (0, #[], Attribute.llvmArrayType {size := 0, type := ty})
      (gepStep layout) with
  | none => simp only [he, Bind.bind, Option.bind_none, reduceCtorEq] at h
  | some t =>
    simp only [he, Bind.bind, pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact gepLoop_valid P layout xs.toList _ t (by
      intro index hmem x heq
      subst index
      exact hi x (by simpa using hmem))
      (by simp) he

/-- Selection exposes the same offset decomposition as execution of constant indices. -/
theorem selectAddrRegImm_decomposition (gep : GetelementptrProperties)
    (idxs : Array GMIRConstantProperties) (off : Int)
    (hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ idxs.size)
    (hselect : selectAddrRegImm gep idxs = some off) :
    ∃ base dynamic,
      DataLayout.riscv64.gepOffsets gep.elem_type.val
        (GEPIndex.decode gep.rawConstantIndices.values (constantBits idxs)) = some (base, dynamic) ∧
      dynamic.foldl (fun n (b, stride) => n + b.toInt * stride) base = off ∧
      -2048 ≤ off ∧ off ≤ 2047 := by
  unfold selectAddrRegImm at hselect
  have hbits : idxs.map (fun idx => (BitVec.ofInt 64 idx.value.value).toInt) =
      (constantBits idxs).map BitVec.toInt := by
    simp only [constantBits, Array.map_map, Function.comp_def]
  rw [hbits] at hselect
  dsimp only at hselect
  rw [decode_map _ _ _ (by simpa only [constantBits, Array.size_map] using hcount),
    gepOffsets_map] at hselect
  cases hparts : DataLayout.riscv64.gepOffsets gep.elem_type.val
      (GEPIndex.decode gep.rawConstantIndices.values (constantBits idxs)) with
  | none => simp [hparts] at hselect
  | some parts =>
    rcases parts with ⟨base, dynamic⟩
    simp only [hparts, Option.map_some, Bind.bind, Option.bind] at hselect
    simp only [Array.foldl_map] at hselect
    by_cases bounds : -2048 ≤ dynamic.foldl (fun n (b, stride) => n + b.toInt * stride) base ∧
        dynamic.foldl (fun n (b, stride) => n + b.toInt * stride) base ≤ 2047
    · simp [guard, bounds, pure] at hselect
      exact ⟨base, dynamic, rfl, hselect, hselect ▸ bounds⟩
    · simp [guard, bounds, pure] at hselect

private theorem selectedGEP_positions (gep : GetelementptrProperties)
    (idxs : Array GMIRConstantProperties) (off : Int)
    (hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ idxs.size)
    (hselect : selectAddrRegImm gep idxs = some off) :
    ∃ base dynamic,
      DataLayout.riscv64.gepOffsets gep.elem_type.val
        (GEPIndex.decode gep.rawConstantIndices.values (Array.range idxs.size)) = some (base, dynamic) ∧
      (∀ pair ∈ dynamic, pair.1 < idxs.size) ∧
      dynamic.foldl (fun n (i, stride) => n + (constantBits idxs)[i]!.toInt * stride) base = off := by
  obtain ⟨base, values, hparts, hoff, _⟩ := selectAddrRegImm_decomposition gep idxs off hcount hselect
  have hbits : (Array.range idxs.size).map (fun i => (constantBits idxs)[i]!) = constantBits idxs := by
    apply Array.ext
    · simp [constantBits]
    · intro i hi hj
      have hidx : i < idxs.size := by simpa [constantBits] using hj
      simp [constantBits, getElem!_pos, hidx]
  rw [←hbits, decode_map _ _ _ (by simpa using hcount), gepOffsets_map] at hparts
  cases hp : DataLayout.riscv64.gepOffsets gep.elem_type.val
      (GEPIndex.decode gep.rawConstantIndices.values (Array.range idxs.size)) with
  | none => simp [hp] at hparts
  | some parts =>
    rcases parts with ⟨offset, dynamic⟩
    simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hparts
    obtain ⟨rfl, rfl⟩ := hparts
    refine ⟨offset, dynamic, rfl, ?_, ?_⟩
    · exact gepOffsets_valid (· < idxs.size) _ _ _ _ _
        (decode_valid _ _ _ (by simp) (by simpa using hcount)) hp
    · simpa only [Array.foldl_map] using hoff

private theorem interpretGEP_selected_ptr (gep : GetelementptrProperties)
    (idxs : Array GMIRConstantProperties) (off : Int) (types : Array TypeAttr)
    (memory : MemoryState) (ptr : Data.LLVM.Ptr)
    (hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ idxs.size)
    (hselect : selectAddrRegImm gep idxs = some off) :
    Llvm.interpretOp' .getelementptr gep types
      (#[.addr ptr] ++ idxs.map (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))))
      #[] memory DataLayout.riscv64 =
      Interp.ok (#[.addr (match ptr with
        | .poison => .poison
        | .val p => .val ⟨UInt64.ofInt (p.address.toNat + off)⟩)], memory, none) := by
  obtain ⟨base, dynamic, hparts, hbound, hoff⟩ := selectedGEP_positions gep idxs off hcount hselect
  let operands := #[RuntimeValue.addr ptr] ++
    idxs.map (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value)))
  have hindices : (dynamic.map (fun (i, stride) => (some i, stride))).mapM
      (Llvm.gepIndex operands) =
      some (dynamic.map (fun (i, stride) => (some (constantBits idxs)[i]!.toInt, stride))) := by
    apply (Array.mapM_eq_some_iff_of_size_eq (by simp)).mpr
    intro i hi
    have hid : i < dynamic.size := by simpa using hi
    have hb := hbound dynamic[i] (by simp)
    simp [Llvm.gepIndex, Llvm.gepOperand, operands, Array.extract_append,
      getElem!_pos, hid, hb, constantBits]
  have hsum : base + (dynamic.map (fun (i, stride) =>
      (constantBits idxs)[i]!.toInt * (stride : Int))).foldl (· + ·) 0 = off := by
    simp only [Array.foldl_map]
    rw [←Array.foldl_hom (fun n : Int => base + n)
      (g₁ := fun (n : Int) (pair : Nat × Nat) => n + (constantBits idxs)[pair.1]!.toInt * pair.2)
      (g₂ := fun (n : Int) (pair : Nat × Nat) => n + (constantBits idxs)[pair.1]!.toInt * pair.2)
      (by intros; simp only [Int.add_assoc])]
    simpa using hoff
  have hpos := decode_map some gep.rawConstantIndices.values (Array.range idxs.size)
    (by simpa using hcount)
  have hscaled := Array.mapM_pure (m := Option) (xs := dynamic)
    (f := fun pair => (constantBits idxs)[pair.1]!.toInt * (pair.2 : Int))
  simp only [pure] at hscaled
  dsimp only at hsum
  simp only [Array.size_map] at hsum
  dsimp only [operands] at hindices
  cases ptr <;>
    simp [Llvm.interpretOp', hpos, gepOffsets_map, hparts, hindices,
      Array.mapM_map, hscaled, Function.comp_def,
      hsum, Int.add_assoc, -UInt64.ofInt_add]

/-- The selected immediate computes the same address as the matched constant-index GEP. -/
theorem interpretGEP_selected (gep : GetelementptrProperties) (idxs : Array GMIRConstantProperties)
    (off : Int) (types : Array TypeAttr) (memory : MemoryState) (p : Data.Pointer)
    (hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ idxs.size)
    (hselect : selectAddrRegImm gep idxs = some off) :
    Llvm.interpretOp' .getelementptr gep types
      (#[.addr (.val p)] ++ idxs.map (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))))
      #[] memory DataLayout.riscv64 =
      Interp.ok (#[.addr (.val ⟨UInt64.ofInt (p.address.toNat + off)⟩)], memory, none) :=
  interpretGEP_selected_ptr gep idxs off types memory (.val p) hcount hselect

/-- A selected GEP preserves a poison base, so a following memory access has source UB. -/
theorem interpretGEP_selected_poison (gep : GetelementptrProperties) (idxs : Array GMIRConstantProperties)
    (off : Int) (types : Array TypeAttr) (memory : MemoryState)
    (hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ idxs.size)
    (hselect : selectAddrRegImm gep idxs = some off) :
    Llvm.interpretOp' .getelementptr gep types
      (#[.addr .poison] ++ idxs.map (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))))
      #[] memory DataLayout.riscv64 = Interp.ok (#[.addr .poison], memory, none) :=
  interpretGEP_selected_ptr gep idxs off types memory .poison hcount hselect

/-- A selected signed twelve-bit offset is unchanged by the memory instruction field. -/
theorem selectedOffset_signExtend (gep : GetelementptrProperties) (idxs : Array GMIRConstantProperties)
    (off : Int) (hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ idxs.size)
    (hselect : selectAddrRegImm gep idxs = some off) :
    ((BitVec.ofInt 64 off).setWidth 12).signExtend 64 = BitVec.ofInt 64 off := by
  obtain ⟨_, _, _, _, lo, hi⟩ := selectAddrRegImm_decomposition gep idxs off hcount hselect
  have hmod : off.bmod (2 ^ 64) = off := Int.bmod_eq_of_le
    (by change -9223372036854775808 ≤ off; grind)
    (by change off < 9223372036854775808; grind)
  have lo' : (-2048#64).sle (BitVec.ofInt 64 off) := by
    simpa [BitVec.sle_iff_toInt_le, BitVec.toInt_ofInt, hmod] using lo
  have hi' : (BitVec.ofInt 64 off).sle 2047#64 := by
    simpa [BitVec.sle_iff_toInt_le, BitVec.toInt_ofInt, hmod] using hi
  generalize BitVec.ofInt 64 off = bits at lo' hi' ⊢
  veir_bv_decide

/-- The LLVM integer-address calculation and RISC-V modular addition agree. -/
theorem pointer_add_offset (address : UInt64) (off : Int) :
    UInt64.ofInt (address.toNat + off) =
      UInt64.ofBitVec (address.toBitVec + BitVec.ofInt 64 off) := by
  have ofInt_bits (n : Int) : UInt64.ofInt n = UInt64.ofBitVec (BitVec.ofInt 64 n) := by
    apply UInt64.toNat_inj.mp
    simp [UInt64.ofInt, BitVec.ofInt]
    exact Int.emod_lt_of_pos n (by veir_bv_decide)
  rw [ofInt_bits, BitVec.ofInt_add]
  simp

end MemoryAddressLemmas

/-! ## Loads as CTrees -/

section LoadCTreeLemmas

private theorem loadPoison_size {memory : MemoryState} {p : Data.Pointer} {size : UInt64}
    {bytes : ByteArray} (h : memory.loadPoison p size = .ok bytes) : bytes.size = size.toNat := by
  unfold MemoryState.loadPoison at h
  cases hc : memory.checkAccess p size <;> simp [hc] at h
  subst bytes
  simp [ByteArray.size]

private theorem hasPoison_mask_zero (memory : MemoryState) (p : Data.Pointer) (bytes : UInt64)
    (hbytes : bytes = 1 ∨ bytes = 2 ∨ bytes = 4 ∨ bytes = 8)
    (h : memory.hasPoison p bytes = .ok false) :
    ∃ mask, memory.loadPoison p bytes = .ok mask ∧ mask.toBitVecLE (8 * bytes.toNat) = 0 := by
  unfold MemoryState.hasPoison at h
  cases hp : memory.loadPoison p bytes <;> simp only [hp, Interp.bind_ok,
    Interp.bind_fail, Interp.bind_ub, reduceCtorEq] at h
  rename_i mask
  refine ⟨mask, rfl, ?_⟩
  have hs := loadPoison_size hp
  rcases hbytes with rfl | rfl | rfl | rfl
  all_goals simp [forIn, ByteArray.forIn, ByteArray.forIn.loop, hs] at h
  all_goals repeat' split at h <;> simp_all [-byteArray_toBitVecLE8, -byteArray_toBitVecLE64]
  all_goals simp_all -failIfUnchanged [ByteArray.toBitVecLE, ByteSlice.foldr, ByteSlice.foldrM,
    ByteSlice.foldrM.loop, ByteArray.toByteSlice, ByteSlice.size, ByteSlice.start,
    ByteSlice.stop, ByteSlice.byteArray, ByteSlice.instGetElemNatUInt8LtSize, ByteSlice.get,
    -byteArray_toBitVecLE8, -byteArray_toBitVecLE64]
  all_goals grind

private theorem hasPoison_mask_exists (memory : MemoryState) (p : Data.Pointer) (size : UInt64)
    (poison : Bool) (h : memory.hasPoison p size = .ok poison) :
    ∃ mask, memory.loadPoison p size = .ok mask := by
  unfold MemoryState.hasPoison at h
  cases hp : memory.loadPoison p size <;> simp only [hp, Interp.bind_ok,
    Interp.bind_fail, Interp.bind_ub, reduceCtorEq] at h
  exact ⟨_, rfl⟩

/-- Every resolution of a loaded byte refines a successful integer load. -/
theorem llvmLoad_integer_loadByte (memory : MemoryState) (p : Data.Pointer)
    (sign : IntegerType.Signedness) (bytes : Nat)
    (hbytes : bytes = 1 ∨ bytes = 2 ∨ bytes = 4 ∨ bytes = 8) (value : RuntimeValue)
    (h : memory.llvmLoad p (TypeAttr.of IntegerType ⟨8 * bytes, sign⟩) = .ok value) :
    ∃ b, memory.loadByte p (8 * bytes) = .ok b ∧
      ∀ choice, value ⊒ RuntimeValue.int (8 * bytes) (.val (b.val ||| (b.poison &&& choice))) := by
  rcases hbytes with rfl | rfl | rfl | rfl
  all_goals
    simp only [MemoryState.llvmLoad, TypeAttr.of_val, ←Attribute.integerType_eq_of] at h
    split at h
    · contradiction
    first
    | (cases hl : memory.load p 1 <;> simp only [hl, Interp.bind_ok,
        Interp.bind_ub, Interp.bind_fail, reduceCtorEq] at h)
    | (cases hl : memory.load p 2 <;> simp only [hl, Interp.bind_ok,
        Interp.bind_ub, Interp.bind_fail, reduceCtorEq] at h)
    | (cases hl : memory.load p 4 <;> simp only [hl, Interp.bind_ok,
        Interp.bind_ub, Interp.bind_fail, reduceCtorEq] at h)
    | (cases hl : memory.load p 8 <;> simp only [hl, Interp.bind_ok,
        Interp.bind_ub, Interp.bind_fail, reduceCtorEq] at h)
    rename_i data
    first
    | (cases hp : memory.hasPoison p 1 <;> simp only [hp, Interp.bind_ok,
        Interp.bind_ub, Interp.bind_fail, reduceCtorEq] at h)
    | (cases hp : memory.hasPoison p 2 <;> simp only [hp, Interp.bind_ok,
        Interp.bind_ub, Interp.bind_fail, reduceCtorEq] at h)
    | (cases hp : memory.hasPoison p 4 <;> simp only [hp, Interp.bind_ok,
        Interp.bind_ub, Interp.bind_fail, reduceCtorEq] at h)
    | (cases hp : memory.hasPoison p 8 <;> simp only [hp, Interp.bind_ok,
        Interp.bind_ub, Interp.bind_fail, reduceCtorEq] at h)
    rename_i poison
    obtain ⟨mask, hm⟩ := hasPoison_mask_exists memory p _ poison hp
    refine ⟨⟨data.toBitVecLE _ &&& ~~~mask.toBitVecLE _, mask.toBitVecLE _, by ext; simp⟩, ?_, ?_⟩
    · simp [MemoryState.loadByte, hm, hl]
    · cases poison <;> simp only [Bool.false_eq_true, ↓reduceIte, Interp.pure_eq,
        Interp.ok.injEq] at h <;> subst value
      · obtain ⟨mask', hm', hz⟩ := hasPoison_mask_zero memory p _ (by simp) hp
        rw [hm] at hm'
        cases hm'
        simp only [UInt64.reduceToNat, Nat.reduceMul] at hz
        have hs := MemoryState.load_size hl
        simp [hz, RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy, hs]
        veir_bv_decide
      · simp [RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy]

/-- Every resolution of a loaded pointer's bytes refines the source pointer. -/
theorem llvmLoad_pointer_loadByte (memory : MemoryState) (p : Data.Pointer)
    (pointer : LLVM.PointerType) (value : RuntimeValue)
    (h : memory.llvmLoad p (TypeAttr.of LLVM.PointerType pointer) = .ok value) :
    ∃ b, memory.loadByte p 64 = .ok b ∧ ∀ choice,
      value ⊒ RuntimeValue.addr (memory.ptrFromInt (.val (b.val ||| (b.poison &&& choice)))) := by
  simp only [MemoryState.llvmLoad, TypeAttr.of_val, ←Attribute.llvmPointerType_eq_of] at h
  split at h
  · contradiction
  cases hb : memory.loadByte p 64 <;> simp [hb] at h
  rename_i b
  subst value
  refine ⟨b, rfl, ?_⟩
  by_cases hz : b.poison = 0#64
  · simp [MemoryState.ptrOfByte, RuntimeValue.isRefinedBy, Data.LLVM.Ptr.isRefinedBy,
      MemoryState.ptrFromInt, MemoryState.decode, Data.LLVM.Byte.toUInt64, hz]
  · simp [MemoryState.ptrOfByte, RuntimeValue.isRefinedBy, Data.LLVM.Ptr.isRefinedBy,
      hz]

def loadResolvedBits (b : Data.LLVM.Byte w) (choice : BitVec w) (ext : LoadExtension) : BitVec 64 :=
  let bits := b.val ||| (b.poison &&& choice)
  match ext with
  | .signExt => bits.signExtend 64
  | .zeroExt => bits.setWidth 64

/-- Extending a resolved load preserves its low source bits. -/
@[simp]
theorem load_signExtend_low (bits : BitVec w) (hw : w ≤ 64) :
    (bits.signExtend 64).setWidth w = bits := by
  ext i hi
  simp [BitVec.getElem_signExtend, hi, Nat.lt_of_lt_of_le hi hw]

@[simp]
theorem loadResolvedBits_low (b : Data.LLVM.Byte w) (choice : BitVec w) (ext : LoadExtension)
    (hw : w ≤ 64) :
    (loadResolvedBits b choice ext).setWidth w = b.val ||| (b.poison &&& choice) := by
  cases ext <;> simp [loadResolvedBits, hw, BitVec.setWidth_setWidth_of_le _ hw]

end LoadCTreeLemmas

/-! ## LLVM loads -/

section Loads

attribute [local isel] riscvLoadCTree

/- These proofs step through the lifted memory accesses by hand. -/
attribute [-isel] Sim.bind_monadLift_left_iff

/- Keep the register that a cast introduces a variable, for the proofs to `intro`. -/
theorem lowerLoad_reg_lbu_valid :
    Puddle.CTree.Pattern.Valid (lowerLoad .reg 1 .lbu) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro argType arg harg resultType props verified width memory
  obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
  · cases arg <;> simp [isel]
    rename_i pointer
    cases pointer with
    | poison => simp
    | val p =>
        simp only [Data.LLVM.Ptr.toInt]
        cases ha : p.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType ⟨8, sign⟩)) <;>
          simp [isel]
        cases hl : memory.llvmLoad p (TypeAttr.of IntegerType ⟨8, sign⟩) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_integer_loadByte memory p sign 1 (by simp) value hl
        simp [hr, riscvEffectiveAddr, RISCVMemProperties.imm12, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href
  · contradiction

theorem lowerLoad_reg_lh_valid :
    Puddle.CTree.Pattern.Valid (lowerLoad .reg 2 .lh) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro argType arg harg resultType props verified width memory
  obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
  · cases arg <;> simp [isel]
    rename_i pointer
    cases pointer with
    | poison => simp
    | val p =>
        simp only [Data.LLVM.Ptr.toInt]
        cases ha : p.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType ⟨16, sign⟩)) <;>
          simp [isel]
        cases hl : memory.llvmLoad p (TypeAttr.of IntegerType ⟨16, sign⟩) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_integer_loadByte memory p sign 2 (by simp) value hl
        simp [hr, riscvEffectiveAddr, RISCVMemProperties.imm12, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href
  · contradiction

theorem lowerLoad_reg_lw_valid :
    Puddle.CTree.Pattern.Valid (lowerLoad .reg 4 .lw) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro argType arg harg resultType props verified width memory
  obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
  · cases arg <;> simp [isel]
    rename_i pointer
    cases pointer with
    | poison => simp
    | val p =>
        simp only [Data.LLVM.Ptr.toInt]
        cases ha : p.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType ⟨32, sign⟩)) <;>
          simp [isel]
        cases hl : memory.llvmLoad p (TypeAttr.of IntegerType ⟨32, sign⟩) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_integer_loadByte memory p sign 4 (by simp) value hl
        simp [hr, riscvEffectiveAddr, RISCVMemProperties.imm12, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href
  · contradiction

theorem lowerLoad_reg_ld_valid :
    Puddle.CTree.Pattern.Valid (lowerLoad .reg 8 .ld) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro argType arg harg resultType props verified width memory
  obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
  · cases arg <;> simp [isel]
    rename_i pointer
    cases pointer with
    | poison => simp
    | val p =>
        simp only [Data.LLVM.Ptr.toInt]
        cases ha : p.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType ⟨64, sign⟩)) <;>
          simp [isel]
        cases hl : memory.llvmLoad p (TypeAttr.of IntegerType ⟨64, sign⟩) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_integer_loadByte memory p sign 8 (by simp) value hl
        simp [hr, riscvEffectiveAddr, RISCVMemProperties.imm12, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href
  · cases arg <;> simp [isel]
    rename_i address
    cases address with
    | poison => simp
    | val p =>
        simp only [Data.LLVM.Ptr.toInt]
        cases ha : p.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of LLVM.PointerType pointer)) <;>
          simp [isel]
        cases hl : memory.llvmLoad p (TypeAttr.of LLVM.PointerType pointer) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_pointer_loadByte memory p pointer value hl
        simp [hreg, riscvEffectiveAddr, RISCVMemProperties.imm12, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind
          , RuntimeValue.arrayIsRefinedBy]
        exact href

theorem lowerLoad_gepConst_lbu_valid :
    Puddle.CTree.Pattern.Valid (lowerLoad .gepConst 1 .lbu) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro argType arg harg gepType gep verifiedGEP address before after hinterp
    resultType props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [Array.size_singleton, Array.size_empty] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison] = #[.addr .poison] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p)] = #[.addr (.val p)] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType ⟨8, sign⟩)) <;> simp [ha, isel]
        cases hl : memory.llvmLoad addr (TypeAttr.of IntegerType ⟨8, sign⟩) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        try simp only [Data.LLVM.Ptr.toInt] at hreg
        try simp only [Data.LLVM.Int.val.injEq] at hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_integer_loadByte memory addr sign 1 (by simp) value hl
        have heffective : riscvEffectiveAddr reg.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hr, selectedOffset_signExtend gep #[] offset hcount hselect]
        simp [hselect, isel] at hreg ⊢
        simp [heffective, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href
      · contradiction

theorem lowerLoad_gepConst_lh_valid :
    Puddle.CTree.Pattern.Valid (lowerLoad .gepConst 2 .lh) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro argType arg harg gepType gep verifiedGEP address before after hinterp
    resultType props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [Array.size_singleton, Array.size_empty] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison] = #[.addr .poison] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p)] = #[.addr (.val p)] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType ⟨16, sign⟩)) <;> simp [ha, isel]
        cases hl : memory.llvmLoad addr (TypeAttr.of IntegerType ⟨16, sign⟩) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        try simp only [Data.LLVM.Ptr.toInt] at hreg
        try simp only [Data.LLVM.Int.val.injEq] at hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_integer_loadByte memory addr sign 2 (by simp) value hl
        have heffective : riscvEffectiveAddr reg.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hr, selectedOffset_signExtend gep #[] offset hcount hselect]
        simp [hselect, isel] at hreg ⊢
        simp [heffective, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href
      · contradiction

theorem lowerLoad_gepConst_lw_valid :
    Puddle.CTree.Pattern.Valid (lowerLoad .gepConst 4 .lw) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro argType arg harg gepType gep verifiedGEP address before after hinterp
    resultType props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [Array.size_singleton, Array.size_empty] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison] = #[.addr .poison] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p)] = #[.addr (.val p)] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType ⟨32, sign⟩)) <;> simp [ha, isel]
        cases hl : memory.llvmLoad addr (TypeAttr.of IntegerType ⟨32, sign⟩) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        try simp only [Data.LLVM.Ptr.toInt] at hreg
        try simp only [Data.LLVM.Int.val.injEq] at hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_integer_loadByte memory addr sign 4 (by simp) value hl
        have heffective : riscvEffectiveAddr reg.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hr, selectedOffset_signExtend gep #[] offset hcount hselect]
        simp [hselect, isel] at hreg ⊢
        simp [heffective, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href
      · contradiction

theorem lowerLoad_gepConst_ld_valid :
    Puddle.CTree.Pattern.Valid (lowerLoad .gepConst 8 .ld) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro argType arg harg gepType gep verifiedGEP address before after hinterp
    resultType props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [Array.size_singleton, Array.size_empty] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison] = #[.addr .poison] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p)] = #[.addr (.val p)] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType ⟨64, sign⟩)) <;> simp [ha, isel]
        cases hl : memory.llvmLoad addr (TypeAttr.of IntegerType ⟨64, sign⟩) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        try simp only [Data.LLVM.Ptr.toInt] at hreg
        try simp only [Data.LLVM.Int.val.injEq] at hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_integer_loadByte memory addr sign 8 (by simp) value hl
        have heffective : riscvEffectiveAddr reg.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hr, selectedOffset_signExtend gep #[] offset hcount hselect]
        simp [hselect, isel] at hreg ⊢
        simp [heffective, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href
      · cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of LLVM.PointerType pointer)) <;> simp [ha, isel]
        cases hl : memory.llvmLoad addr (TypeAttr.of LLVM.PointerType pointer) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        try simp only [Data.LLVM.Ptr.toInt] at hreg
        try simp only [Data.LLVM.Int.val.injEq] at hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_pointer_loadByte memory addr pointer value hl
        have heffective : riscvEffectiveAddr reg.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hr, selectedOffset_signExtend gep #[] offset hcount hselect]
        simp [hselect, isel] at hreg ⊢
        simp [heffective, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href

theorem lowerLoad_gepIndex_lbu_valid :
    Puddle.CTree.Pattern.Valid (lowerLoad .gepIndex 1 .lbu) := by
  simpIselSemantics [←Attribute.integerType_eq_of, -UInt64.ofInt_add]
  intro argType arg harg indexSign index verifiedIndex gepType gep verifiedGEP address before after hinterp
    resultType props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg, .int 64 (.val (BitVec.ofInt 64 index.value.value))] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[index] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [List.size_toArray, List.length_cons, List.length_nil,] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison, .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr .poison] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[index] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p), .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr (.val p)] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[index] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType ⟨8, sign⟩)) <;> simp [ha, isel]
        cases hl : memory.llvmLoad addr (TypeAttr.of IntegerType ⟨8, sign⟩) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        try simp only [Data.LLVM.Ptr.toInt] at hreg
        try simp only [Data.LLVM.Int.val.injEq] at hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_integer_loadByte memory addr sign 1 (by simp) value hl
        have heffective : riscvEffectiveAddr reg.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hr, selectedOffset_signExtend gep #[index] offset hcount hselect]
        simp [hselect, isel] at hreg ⊢
        simp [heffective, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href
      · contradiction


theorem lowerLoad_gepIndex_lh_valid :
    Puddle.CTree.Pattern.Valid (lowerLoad .gepIndex 2 .lh) := by
  simpIselSemantics [←Attribute.integerType_eq_of, -UInt64.ofInt_add]
  intro argType arg harg indexSign index verifiedIndex gepType gep verifiedGEP address before after hinterp
    resultType props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg, .int 64 (.val (BitVec.ofInt 64 index.value.value))] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[index] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [List.size_toArray, List.length_cons, List.length_nil,] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison, .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr .poison] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[index] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p), .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr (.val p)] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[index] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType ⟨16, sign⟩)) <;> simp [ha, isel]
        cases hl : memory.llvmLoad addr (TypeAttr.of IntegerType ⟨16, sign⟩) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        try simp only [Data.LLVM.Ptr.toInt] at hreg
        try simp only [Data.LLVM.Int.val.injEq] at hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_integer_loadByte memory addr sign 2 (by simp) value hl
        have heffective : riscvEffectiveAddr reg.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hr, selectedOffset_signExtend gep #[index] offset hcount hselect]
        simp [hselect, isel] at hreg ⊢
        simp [heffective, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href
      · contradiction


theorem lowerLoad_gepIndex_lw_valid :
    Puddle.CTree.Pattern.Valid (lowerLoad .gepIndex 4 .lw) := by
  simpIselSemantics [←Attribute.integerType_eq_of, -UInt64.ofInt_add]
  intro argType arg harg indexSign index verifiedIndex gepType gep verifiedGEP address before after hinterp
    resultType props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg, .int 64 (.val (BitVec.ofInt 64 index.value.value))] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[index] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [Int.reduceNeg, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, ge_iff_le] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison, .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr .poison] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[index] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p), .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr (.val p)] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[index] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType ⟨32, sign⟩)) <;> simp [ha, isel]
        cases hl : memory.llvmLoad addr (TypeAttr.of IntegerType ⟨32, sign⟩) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        try simp only [Data.LLVM.Ptr.toInt] at hreg
        try simp only [Data.LLVM.Int.val.injEq] at hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_integer_loadByte memory addr sign 4 (by simp) value hl
        have heffective : riscvEffectiveAddr reg.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hr, selectedOffset_signExtend gep #[index] offset hcount hselect]
        simp [hselect, isel] at hreg ⊢
        simp [heffective, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href
      · contradiction


theorem lowerLoad_gepIndex_ld_valid :
    Puddle.CTree.Pattern.Valid (lowerLoad .gepIndex 8 .ld) := by
  simpIselSemantics [←Attribute.integerType_eq_of, -UInt64.ofInt_add]
  intro argType arg harg indexSign index verifiedIndex gepType gep verifiedGEP address before after hinterp
    resultType props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg, .int 64 (.val (BitVec.ofInt 64 index.value.value))] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[index] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [List.size_toArray, List.length_cons, List.length_nil,] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison, .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr .poison] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[index] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p), .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr (.val p)] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[index] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType ⟨64, sign⟩)) <;> simp [ha, isel]
        cases hl : memory.llvmLoad addr (TypeAttr.of IntegerType ⟨64, sign⟩) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        try simp only [Data.LLVM.Ptr.toInt] at hreg
        try simp only [Data.LLVM.Int.val.injEq] at hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_integer_loadByte memory addr sign 8 (by simp) value hl
        have heffective : riscvEffectiveAddr reg.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hr, selectedOffset_signExtend gep #[index] offset hcount hselect]
        simp [hselect, isel] at hreg ⊢
        simp [heffective, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href
      · cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of LLVM.PointerType pointer)) <;> simp [ha, isel]
        cases hl : memory.llvmLoad addr (TypeAttr.of LLVM.PointerType pointer) <;>
          simp [isel]
        rename_i value
        intro reg hreg
        try simp only [Data.LLVM.Ptr.toInt] at hreg
        try simp only [Data.LLVM.Int.val.injEq] at hreg
        have hr := hreg
        obtain ⟨bits, hload, href⟩ := llvmLoad_pointer_loadByte memory addr pointer value hl
        have heffective : riscvEffectiveAddr reg.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hr, selectedOffset_signExtend gep #[index] offset hcount hselect]
        simp [hselect, isel] at hreg ⊢
        simp [heffective, hload, isel, monadLift, MonadLift.monadLift, MemoryState.decode, CTree.choose_def, CTree.tau_def, Functor.map, Bind.bind,
          RuntimeValue.arrayIsRefinedBy]
        exact href

end Loads

/-! ## gMIR loads -/

section GMIRLoads

/- Keep the register that a cast introduces a variable, for the proofs to `intro`. -/
theorem intLoad_loadByte (memory : MemoryState) (p : Data.Pointer)
    (bytes : Nat) (value : Data.LLVM.Int (8 * bytes))
    (h : memory.intLoad p (8 * bytes) = .ok value) :
    ∃ b, memory.loadByte p (8 * bytes) = .ok b ∧
      ∀ choice, value ⊒ Data.LLVM.Int.val (b.val ||| (b.poison &&& choice)) := by
  unfold MemoryState.intLoad at h
  split at h
  · contradiction
  cases hb : memory.loadByte p (8 * bytes) <;> simp [hb] at h
  rename_i b
  subst value
  refine ⟨b, rfl, ?_⟩
  by_cases hz : b.poison = 0#(8 * bytes)
  · simp [Data.LLVM.Byte.toInt, hz, Data.LLVM.Int.isRefinedBy]
  · simp [Data.LLVM.Byte.toInt, hz, Data.LLVM.Int.isRefinedBy]


/-- The target memory read and result cast shared by all GMIR load addressing modes. -/
def gmirLoad_target (memory : MemoryState) (address : BitVec 64) (resultType : TypeAttr)
    (bytes : Nat) (ext : LoadExtension) :
    FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction) := do
  let b ← monadLift (memory.loadByte (memory.decode (UInt64.ofBitVec address)) (8 * bytes))
  let choice : FreezeC (.mk (8 * bytes)) ← CTree.choose (FreezeCIn.mk (8 * bytes))
  let bits := loadResolvedBits b choice ext
  let result ← Builtin.interpretUnrealizedConversionCastCTree #[resultType]
    #[RuntimeValue.reg ⟨bits⟩] memory
  pure (#[result.1[0]!], result.2.1, none)

private def loadHighBits {n : Nat} (bits : BitVec 64) : BitVec n :=
  bits.extractLsb' (64 - n) n

theorem gmirLoad_integer_sim (memory : MemoryState) (p : Data.Pointer)
    (sign : IntegerType.Signedness) (props : MachineMemOperand) (bytes : Nat)
    (hbytes : bytes = 1 ∨ bytes = 2 ∨ bytes = 4 ∨ bytes = 8)
    (hsize : props.size.toNat = 8 * bytes) (ext : LoadExtension) :
    Sim (fun (target source : Array RuntimeValue × MemoryState × Option ControlFlowAction) => source.1 ⊒ target.1 ∧ source.2.1 ⊒ target.2.1 ∧
      ControlFlowAction.optionIsRefinedBy source.2.2 target.2.2)
      (gmirLoad_target memory p.address.toBitVec (TypeAttr.of IntegerType ⟨64,sign⟩) bytes ext)
      (GMIR.interpretOpCTree .g_load props #[TypeAttr.of IntegerType ⟨64,sign⟩]
        #[RuntimeValue.addr (.val p)] #[] memory) := by
  rcases props with ⟨size,alignment,volatile_,nontemporal,invariant⟩
  have hs : size = BitVec.ofNat 64 (8 * bytes) := by
    apply BitVec.eq_of_toNat_eq
    rcases hbytes with rfl | rfl | rfl | rfl <;> simpa using hsize
  subst size
  rcases hbytes with rfl | rfl | rfl | rfl
  all_goals
    simp only [GMIR.interpretOpCTree, GMIR.interpretOp']
    cases ha : p.checkAlignment alignment.toNat <;>
      simp [monadLift, MonadLift.monadLift, Bind.bind, isel, ←Attribute.integerType_eq_of]
    cases hl : memory.intLoad p _ <;>
      simp [isel]
    rename_i value
    obtain ⟨b,hload,href⟩ := (by
      first
      | exact intLoad_loadByte memory p 1 value hl
      | exact intLoad_loadByte memory p 2 value hl
      | exact intLoad_loadByte memory p 4 value hl
      | exact intLoad_loadByte memory p 8 value hl)
    simp [gmirLoad_target, MemoryState.decode, hload, isel,
      ←Attribute.integerType_eq_of, Builtin.interpretUnrealizedConversionCastCTree,
      Bind.bind, CTree.choose_def, CTree.tau_def]
    intro choice
    have href := href choice
    have href' : value ⊒ Data.LLVM.Int.val ((loadResolvedBits b choice ext).setWidth _) := by
      simpa only [loadResolvedBits_low b choice ext (by decide)] using href
    clear href
    generalize loadResolvedBits b choice ext = bits at *
    cases value <;> simp_all [isel, Data.LLVM.Int.isRefinedBy]
    all_goals simp [isel, RISCV.Reg.toInt,
      Data.LLVM.Int.trunc, Data.LLVM.Int.ext, RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy]
    all_goals refine ⟨loadHighBits bits, ?_⟩
    all_goals simp [Id.run, loadHighBits]
    all_goals veir_bv_decide

/-- A one-bit load reads one byte. It is poison unless the byte is defined and its padding is
zero, so the low bit of the byte, with its poison resolved in any way, refines it. -/
theorem intLoad_bit_loadByte (memory : MemoryState) (p : Data.Pointer)
    (value : Data.LLVM.Int 1) (h : memory.intLoad p 1 = .ok value) :
    ∃ b, memory.loadByte p 8 = .ok b ∧
      ∀ choice, value ⊒ Data.LLVM.Int.val ((b.val ||| (b.poison &&& choice)).setWidth 1) := by
  unfold MemoryState.intLoad at h
  split at h
  · contradiction
  simp only [Nat.reduceMod, Nat.one_ne_zero, ↓reduceDIte] at h
  cases hb : memory.loadByte p 8 <;> simp [hb] at h
  rename_i b
  subst value
  refine ⟨b, rfl, ?_⟩
  intro choice
  by_cases hz : b.poison = 0#8
  · simp only [Data.LLVM.Byte.toInt, hz, Data.LLVM.Int.trunc, Data.LLVM.Int.isRefinedBy]
    split <;> simp_all [Id.run, pure] <;> grind
  · simp [Data.LLVM.Byte.toInt, hz, Data.LLVM.Int.trunc, Data.LLVM.Int.isRefinedBy, Id.run]

/-- A one-bit `g_load` into an `i64` is refined by a one-byte load: the high bits of the result
are unspecified, and nonzero or poison padding makes the `g_load` poison. -/
theorem gmirLoad_bit_sim (memory : MemoryState) (p : Data.Pointer)
    (sign : IntegerType.Signedness) (props : MachineMemOperand)
    (hsize : props.size.toNat = 1) (ext : LoadExtension) :
    Sim (fun (target source : Array RuntimeValue × MemoryState × Option ControlFlowAction) => source.1 ⊒ target.1 ∧ source.2.1 ⊒ target.2.1 ∧
      ControlFlowAction.optionIsRefinedBy source.2.2 target.2.2)
      (gmirLoad_target memory p.address.toBitVec (TypeAttr.of IntegerType ⟨64,sign⟩) 1 ext)
      (GMIR.interpretOpCTree .g_load props #[TypeAttr.of IntegerType ⟨64,sign⟩]
        #[RuntimeValue.addr (.val p)] #[] memory) := by
  rcases props with ⟨size,alignment,volatile_,nontemporal,invariant⟩
  have hs : size = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    simpa using hsize
  subst size
  simp only [GMIR.interpretOpCTree, GMIR.interpretOp']
  cases ha : p.checkAlignment alignment.toNat <;>
    simp [monadLift, MonadLift.monadLift, Bind.bind, isel, ←Attribute.integerType_eq_of]
  cases hl : memory.intLoad p _ <;>
    simp [isel]
  rename_i value
  obtain ⟨b, hload, href⟩ := intLoad_bit_loadByte memory p value hl
  simp [gmirLoad_target, MemoryState.decode, hload, isel,
    ←Attribute.integerType_eq_of, Builtin.interpretUnrealizedConversionCastCTree,
    Bind.bind, CTree.choose_def, CTree.tau_def]
  intro choice
  have href := href choice
  have href' : value ⊒ Data.LLVM.Int.val ((loadResolvedBits b choice ext).setWidth 1) := by
    rw [← BitVec.setWidth_setWidth_of_le (loadResolvedBits b choice ext) (show 1 ≤ 8 by decide),
      loadResolvedBits_low b choice ext (by decide)]
    exact href
  clear href
  generalize loadResolvedBits b choice ext = bits at *
  cases value <;> simp_all [isel, Data.LLVM.Int.isRefinedBy]
  all_goals simp [isel, RISCV.Reg.toInt,
    Data.LLVM.Int.trunc, Data.LLVM.Int.ext, RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy]
  all_goals refine ⟨loadHighBits bits, ?_⟩
  all_goals simp [Id.run, loadHighBits]
  all_goals veir_bv_decide

theorem gmirLoad_pointer_sim (memory : MemoryState) (p : Data.Pointer)
    (ptr : LLVM.PointerType) (props : MachineMemOperand) (ext : LoadExtension) :
    Sim (fun (target source : Array RuntimeValue × MemoryState × Option ControlFlowAction) =>
      source.1 ⊒ target.1 ∧ source.2.1 ⊒ target.2.1 ∧
      ControlFlowAction.optionIsRefinedBy source.2.2 target.2.2)
      (gmirLoad_target memory p.address.toBitVec (TypeAttr.of LLVM.PointerType ptr) 8 ext)
      (GMIR.interpretOpCTree .g_load props #[TypeAttr.of LLVM.PointerType ptr]
        #[RuntimeValue.addr (.val p)] #[] memory) := by
  simp only [GMIR.interpretOpCTree, GMIR.interpretOp']
  cases ha : p.checkAlignment props.alignment.toNat <;>
    simp [monadLift, MonadLift.monadLift, Bind.bind, isel,
      ←Attribute.llvmPointerType_eq_of]
  cases hl : memory.llvmLoad p (TypeAttr.of LLVM.PointerType ptr) <;>
    simp [isel]
  rename_i value
  obtain ⟨b, hload, href⟩ := llvmLoad_pointer_loadByte memory p ptr value hl
  cases value <;> simp [RuntimeValue.isRefinedBy] at href
  simp [gmirLoad_target, MemoryState.decode, hload, isel,
    Builtin.interpretUnrealizedConversionCastCTree, ←Attribute.llvmPointerType_eq_of,
    Bind.bind, CTree.choose_def, CTree.tau_def]
  cases ext <;> simpa [loadResolvedBits, isel, RuntimeValue.isRefinedBy] using href


theorem gmirLoad_sim (memory : MemoryState) (p : Data.Pointer)
    (resultType addrType : TypeAttr) (props : MachineMemOperand) (bytes : Nat)
    (hbytes : bytes = 1 ∨ bytes = 2 ∨ bytes = 4 ∨ bytes = 8)
    (hlegal : riscv64LegalizerInfo.isLegal .g_load #[resultType,addrType] props = true)
    (hsize : (props.size.toNat + 7) / 8 = bytes) (ext : LoadExtension) :
    Sim (fun (target source : Array RuntimeValue × MemoryState × Option ControlFlowAction) =>
      source.1 ⊒ target.1 ∧ source.2.1 ⊒ target.2.1 ∧
      ControlFlowAction.optionIsRefinedBy source.2.2 target.2.2)
      (gmirLoad_target memory p.address.toBitVec resultType bytes ext)
      (GMIR.interpretOpCTree .g_load props #[resultType]
        #[RuntimeValue.addr (.val p)] #[] memory) := by
  obtain ⟨htypes, _⟩ := isLegal_g_load_types resultType addrType props hlegal
  /- A legal load of `bytes` bytes reads `8 * bytes` bits, or one bit of one byte. -/
  have hlegalSize := isLegal_g_load_size resultType addrType props hlegal
  have hbits : props.size.toNat = 8 * bytes ∨ (props.size.toNat = 1 ∧ bytes = 1) := by omega
  rcases htypes with ⟨sign,rfl⟩ | ⟨ptr,hptr,rfl⟩
  · rcases hbits with hbits | ⟨hbit, rfl⟩
    · exact gmirLoad_integer_sim memory p sign props bytes hbytes hbits ext
    · exact gmirLoad_bit_sim memory p sign props hbit ext
  · have hs := isLegal_g_load_pointer_size ptr addrType props hlegal
    obtain rfl : bytes = 8 := by omega
    exact gmirLoad_pointer_sim memory p ptr props ext

theorem gmirLoad_target_expanded (memory : MemoryState) (imm : BitVec 12) (reg : Data.RISCV.Reg)
    (resultType : TypeAttr) (bytes : Nat) (ext : LoadExtension) :
    CTree.bind (riscvLoadCTree imm #[.reg reg] memory bytes ext)
      (fun r => CTree.bind (Builtin.interpretUnrealizedConversionCastCTree #[resultType] #[r.1[0]!] r.2.1)
        (fun r => pure (#[r.1[0]!],r.2.1,none))) =
      gmirLoad_target memory (riscvEffectiveAddr reg.val imm) resultType bytes ext := by
  have hassoc {α β γ : Type} (x : FunctionTree α) (f : α → FunctionTree β) (g : β → FunctionTree γ) :
      CTree.bind (CTree.bind x f) g = CTree.bind x (fun x => CTree.bind (f x) g) :=
    _root_.CTree.bind_assoc x f g
  simp [riscvLoadCTree, gmirLoad_target, riscvEffectiveAddr, loadResolvedBits,
    Data.LLVM.Byte.fillPoison, Bind.bind, hassoc]
  rfl


theorem gmirLoad_reg_lbu_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .reg 1 .lbu) := by
  simpIselSemantics
  intro argType arg hc resultType props hv hlegal hsize memory
  obtain ⟨_, p, hp, rfl⟩ := isLegal_g_load_types resultType argType props hlegal
  simp only [RuntimeValue.Conforms.llvmPointerType] at hc
  rcases hc with ⟨pointer,rfl⟩
  cases pointer with
  | poison => simp [isel, Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
    simp [isel, Data.LLVM.Ptr.toInt]
    intro reg hr
    have hs := gmirLoad_sim memory p resultType (TypeAttr.of LLVM.PointerType _) props 1
      (by simp) hlegal hsize .zeroExt
    cases reg with
    | mk regVal =>
      change regVal = p.address.toBitVec at hr
      subst regVal
      simp only [RISCVMemProperties.imm12]
      simp only [BitVec.setWidth_zero]
      rw [gmirLoad_target_expanded]
      simpa [isel, riscvEffectiveAddr] using hs

theorem gmirLoad_reg_lh_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .reg 2 .lh) := by
  simpIselSemantics
  intro argType arg hc resultType props hv hlegal hsize memory
  obtain ⟨_, p, hp, rfl⟩ := isLegal_g_load_types resultType argType props hlegal
  simp only [RuntimeValue.Conforms.llvmPointerType] at hc
  rcases hc with ⟨pointer,rfl⟩
  cases pointer with
  | poison => simp [isel, Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
    simp [isel, Data.LLVM.Ptr.toInt]
    intro reg hr
    have hs := gmirLoad_sim memory p resultType (TypeAttr.of LLVM.PointerType _) props 2
      (by simp) hlegal hsize .signExt
    cases reg with
    | mk regVal =>
      change regVal = p.address.toBitVec at hr
      subst regVal
      simp only [RISCVMemProperties.imm12]
      simp only [BitVec.setWidth_zero]
      rw [gmirLoad_target_expanded]
      simpa [isel, riscvEffectiveAddr] using hs

theorem gmirLoad_reg_lw_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .reg 4 .lw) := by
  simpIselSemantics
  intro argType arg hc resultType props hv hlegal hsize memory
  obtain ⟨_, p, hp, rfl⟩ := isLegal_g_load_types resultType argType props hlegal
  simp only [RuntimeValue.Conforms.llvmPointerType] at hc
  rcases hc with ⟨pointer,rfl⟩
  cases pointer with
  | poison => simp [isel, Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
    simp [isel, Data.LLVM.Ptr.toInt]
    intro reg hr
    have hs := gmirLoad_sim memory p resultType (TypeAttr.of LLVM.PointerType _) props 4
      (by simp) hlegal hsize .signExt
    cases reg with
    | mk regVal =>
      change regVal = p.address.toBitVec at hr
      subst regVal
      simp only [RISCVMemProperties.imm12]
      simp only [BitVec.setWidth_zero]
      rw [gmirLoad_target_expanded]
      simpa [isel, riscvEffectiveAddr] using hs

theorem gmirLoad_reg_ld_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .reg 8 .ld) := by
  simpIselSemantics
  intro argType arg hc resultType props hv hlegal hsize memory
  obtain ⟨_, p, hp, rfl⟩ := isLegal_g_load_types resultType argType props hlegal
  simp only [RuntimeValue.Conforms.llvmPointerType] at hc
  rcases hc with ⟨pointer,rfl⟩
  cases pointer with
  | poison => simp [isel, Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
    simp [isel, Data.LLVM.Ptr.toInt]
    intro reg hr
    have hs := gmirLoad_sim memory p resultType (TypeAttr.of LLVM.PointerType _) props 8
      (by simp) hlegal hsize .zeroExt
    cases reg with
    | mk regVal =>
      change regVal = p.address.toBitVec at hr
      subst regVal
      simp only [RISCVMemProperties.imm12]
      simp only [BitVec.setWidth_zero]
      rw [gmirLoad_target_expanded]
      simpa [isel, riscvEffectiveAddr] using hs

end GMIRLoads

/-! ## gMIR loads with a folded offset -/

section GMIRFoldedLoads

/- Keep the register that a cast introduces a variable, for the proofs to `intro`. -/
theorem gmirLoad_gepConst_lbu_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .gepConst 1 .lbu) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro argType arg harg gepType gep verifiedGEP address before after hinterp
    resultType props verified selected legal size memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [Array.size_singleton, Array.size_empty] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison] = #[.addr .poison] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp [Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p)] = #[.addr (.val p)] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      simp [hselect, isel, Data.LLVM.Ptr.toInt]
      intro reg hreg
      have heffective : riscvEffectiveAddr reg.val
          ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
          addr.address.toBitVec := by
        dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
        rw [pointer_add_offset]
        simp [hreg, selectedOffset_signExtend gep #[] offset hcount hselect]
      rw [gmirLoad_target_expanded, heffective]
      exact gmirLoad_sim memory addr resultType argType props 1 (.inl rfl) legal size .zeroExt

theorem gmirLoad_gepConst_lh_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .gepConst 2 .lh) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro argType arg harg gepType gep verifiedGEP address before after hinterp
    resultType props verified selected legal size memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [Array.size_singleton, Array.size_empty] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison] = #[.addr .poison] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp [Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p)] = #[.addr (.val p)] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      simp [hselect, isel, Data.LLVM.Ptr.toInt]
      intro reg hreg
      have heffective : riscvEffectiveAddr reg.val
          ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
          addr.address.toBitVec := by
        dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
        rw [pointer_add_offset]
        simp [hreg, selectedOffset_signExtend gep #[] offset hcount hselect]
      rw [gmirLoad_target_expanded, heffective]
      exact gmirLoad_sim memory addr resultType argType props 2 (by simp) legal size .signExt

theorem gmirLoad_gepConst_lw_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .gepConst 4 .lw) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro argType arg harg gepType gep verifiedGEP address before after hinterp
    resultType props verified selected legal size memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [Array.size_singleton, Array.size_empty] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison] = #[.addr .poison] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp [Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p)] = #[.addr (.val p)] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      simp [hselect, isel, Data.LLVM.Ptr.toInt]
      intro reg hreg
      have heffective : riscvEffectiveAddr reg.val
          ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
          addr.address.toBitVec := by
        dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
        rw [pointer_add_offset]
        simp [hreg, selectedOffset_signExtend gep #[] offset hcount hselect]
      rw [gmirLoad_target_expanded, heffective]
      exact gmirLoad_sim memory addr resultType argType props 4 (by simp) legal size .signExt

theorem gmirLoad_gepConst_ld_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .gepConst 8 .ld) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro argType arg harg gepType gep verifiedGEP address before after hinterp
    resultType props verified selected legal size memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [Array.size_singleton, Array.size_empty] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison] = #[.addr .poison] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp [Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p)] = #[.addr (.val p)] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      simp [hselect, isel, Data.LLVM.Ptr.toInt]
      intro reg hreg
      have heffective : riscvEffectiveAddr reg.val
          ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
          addr.address.toBitVec := by
        dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
        rw [pointer_add_offset]
        simp [hreg, selectedOffset_signExtend gep #[] offset hcount hselect]
      rw [gmirLoad_target_expanded, heffective]
      exact gmirLoad_sim memory addr resultType argType props 8 (by simp) legal size .zeroExt

theorem gmirLoad_gepIndex_lbu_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .gepIndex 1 .lbu) := by
  simpIselSemantics [←Attribute.integerType_eq_of, -UInt64.ofInt_add]
  intro argType arg harg indexSign index verifiedIndex gepType gep verifiedGEP address before after hinterp
    resultType props verified selected legal size memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg, .int 64 (.val (BitVec.ofInt 64 index.value.value))] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[index] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [List.size_toArray, List.length_cons, List.length_nil] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison, .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr .poison] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[index] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp [Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p), .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr (.val p)] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[index] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      simp [hselect, isel, Data.LLVM.Ptr.toInt]
      intro reg hreg
      have heffective : riscvEffectiveAddr reg.val
          ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
          addr.address.toBitVec := by
        dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
        rw [pointer_add_offset]
        simp [hreg, selectedOffset_signExtend gep #[index] offset hcount hselect]
      rw [gmirLoad_target_expanded, heffective]
      exact gmirLoad_sim memory addr resultType argType props 1 (by simp) legal size .zeroExt

theorem gmirLoad_gepIndex_lh_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .gepIndex 2 .lh) := by
  simpIselSemantics [←Attribute.integerType_eq_of, -UInt64.ofInt_add]
  intro argType arg harg indexSign index verifiedIndex gepType gep verifiedGEP address before after hinterp
    resultType props verified selected legal size memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg, .int 64 (.val (BitVec.ofInt 64 index.value.value))] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[index] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [List.size_toArray, List.length_cons, List.length_nil] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison, .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr .poison] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[index] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp [Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p), .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr (.val p)] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[index] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      simp [hselect, isel, Data.LLVM.Ptr.toInt]
      intro reg hreg
      have heffective : riscvEffectiveAddr reg.val
          ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
          addr.address.toBitVec := by
        dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
        rw [pointer_add_offset]
        simp [hreg, selectedOffset_signExtend gep #[index] offset hcount hselect]
      rw [gmirLoad_target_expanded, heffective]
      exact gmirLoad_sim memory addr resultType argType props 2 (by simp) legal size .signExt

theorem gmirLoad_gepIndex_lw_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .gepIndex 4 .lw) := by
  simpIselSemantics [←Attribute.integerType_eq_of, -UInt64.ofInt_add]
  intro argType arg harg indexSign index verifiedIndex gepType gep verifiedGEP address before after hinterp
    resultType props verified selected legal size memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg, .int 64 (.val (BitVec.ofInt 64 index.value.value))] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[index] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [List.size_toArray, List.length_cons, List.length_nil] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison, .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr .poison] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[index] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp [Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p), .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr (.val p)] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[index] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      simp [hselect, isel, Data.LLVM.Ptr.toInt]
      intro reg hreg
      have heffective : riscvEffectiveAddr reg.val
          ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
          addr.address.toBitVec := by
        dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
        rw [pointer_add_offset]
        simp [hreg, selectedOffset_signExtend gep #[index] offset hcount hselect]
      rw [gmirLoad_target_expanded, heffective]
      exact gmirLoad_sim memory addr resultType argType props 4 (by simp) legal size .signExt

theorem gmirLoad_gepIndex_ld_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .gepIndex 8 .ld) := by
  simpIselSemantics [←Attribute.integerType_eq_of, -UInt64.ofInt_add]
  intro argType arg harg indexSign index verifiedIndex gepType gep verifiedGEP address before after hinterp
    resultType props verified selected legal size memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg, .int 64 (.val (BitVec.ofInt 64 index.value.value))] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[index] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [List.size_toArray, List.length_cons, List.length_nil] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison, .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr .poison] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[index] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp [Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p), .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr (.val p)] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[index] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      simp [hselect, isel, Data.LLVM.Ptr.toInt]
      intro reg hreg
      have heffective : riscvEffectiveAddr reg.val
          ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
          addr.address.toBitVec := by
        dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
        rw [pointer_add_offset]
        simp [hreg, selectedOffset_signExtend gep #[index] offset hcount hselect]
      rw [gmirLoad_target_expanded, heffective]
      exact gmirLoad_sim memory addr resultType argType props 8 (by simp) legal size .zeroExt

end GMIRFoldedLoads

/-! ## Stored values -/

section StoreValueLemmas

def StoreValueRefines (value : RuntimeValue) (reg : Data.RISCV.Reg) : Prop :=
  match value with
  | .int w x => x ⊒ Data.LLVM.Int.val (reg.val.setWidth w)
  | .addr p => p ⊒ Data.LLVM.Ptr.val ⟨UInt64.ofBitVec reg.val⟩
  | _ => False

def StorePrimitiveRefines (n : Nat) : Prop :=
  ∀ (memory : MemoryState) (p : Data.Pointer) (ty : TypeAttr)
    (value : RuntimeValue) (reg : Data.RISCV.Reg),
    memAccessWidth? ty = some n → value.Conforms ty → StoreValueRefines value reg →
    Interp.isRefinedBy MemoryState.isRefinedBy
      (memory.llvmStore p value)
      (memory.store p ((UInt64.ofBitVec reg.val).toByteArrayLE.extract 0 n))

/-- Normalize a full-width store, including its dependent default poison mask. -/
theorem store_fullWidth (memory : MemoryState) (p : Data.Pointer) (u : UInt64) :
    memory.store p (u.toByteArrayLE.extract 0 8) = memory.store p u.toByteArrayLE := by
  have he : u.toByteArrayLE.extract 0 8 = u.toByteArrayLE := by
    rw [←UInt64.toByteArrayLE_size u, ByteArray.extract_zero_size]
  exact congrArg (fun data : ByteArray => memory.store p data) he

/-- A successful source store is simulated by a raw store with refined memory. -/
theorem rawStore_sim (memory source : MemoryState) (p : Data.Pointer) (data : ByteArray)
    (href : Interp.isRefinedBy MemoryState.isRefinedBy (.ok source) (memory.store p data)) :
    CTree.Sim (fun target source => OperationResult.isRefinedBy source target)
      (CTree.bind
        (monadLift (do
          let mem ← memory.store p data
          pure ((#[] : Array RuntimeValue), mem, (none : Option ControlFlowAction))))
        (fun result => pure (#[], result.2.1, none)) : FunctionTree _)
      (pure (#[], source, none) : FunctionTree _) := by
  cases h : memory.store p data <;> rw [h] at href
  all_goals simp only [Interp.isRefinedBy] at href
  all_goals simp [isel, href]

end StoreValueLemmas

/-! ## Stores -/

section Stores

/-! Stores to indexed, constant-offset, and register addresses. -/

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem memory_insert_refines (source target : MemoryState) (addr : UInt64)
    (sb tb : MemoryByte) (hm : source ⊒ target) (hb : sb ⊒ tb) :
    ({ source with bytes := source.bytes.insert addr sb } : MemoryState) ⊒
      ({ target with bytes := target.bytes.insert addr tb } : MemoryState) := by
  refine ⟨⟨hm.1.1, ?_⟩, hm.2⟩
  intro key
  simp only [MemoryState.byte, Std.ExtHashMap.getD_insert]
  split <;> first | exact hb | exact hm.1.2 key

private theorem rawStore1 (memory : MemoryState) (p : Data.Pointer) (v poison : UInt8) :
    memory.store p ⟨#[v]⟩ ⟨#[poison]⟩ (by simp [ByteArray.size]) =
      (do memory.checkAccess p 1
          return {memory with bytes := memory.bytes.insert p.address ⟨v, poison⟩}) := by
  unfold MemoryState.store
  simp only [ByteArray.size]
  simp [ByteArray.getElem_eq_getElem_data]

private theorem rawStore_refines (memory : MemoryState) (p : Data.Pointer)
    (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (sv sp tv tp : ByteArray) (hsv : sv.size = n) (hsp : sp.size = n)
    (htv : tv.size = n) (htp : tp.size = n)
    (hb : ∀ i (hi : i < n), (⟨sv[i]'(hsv ▸ hi), sp[i]'(hsp ▸ hi)⟩ : MemoryByte) ⊒
      (⟨tv[i]'(htv ▸ hi), tp[i]'(htp ▸ hi)⟩ : MemoryByte)) :
    Interp.isRefinedBy MemoryState.isRefinedBy
      (memory.store p sv sp (hsp.trans hsv.symm))
      (memory.store p tv tp (htp.trans htv.symm)) := by
  unfold MemoryState.store
  simp only [hsv, htv]
  cases hc : memory.checkAccess p n.toUInt64 <;>
    simp only [Interp.bind_ok, Interp.bind_ub, Interp.bind_fail, Interp.isRefinedBy]
  rcases hn with rfl | rfl | rfl | rfl
  all_goals simp +zetaDelta [hsv, htv]
  all_goals simp -failIfUnchanged only [List.range'_succ, List.range'_zero, List.forIn'_cons,
    List.forIn'_nil, Interp.bind_ok, Interp.pure_eq]
  all_goals refine ⟨⟨rfl, ?_⟩, rfl⟩
  all_goals intro key
  all_goals simp only [MemoryState.byte, Std.ExtHashMap.getD_insert]
  all_goals repeat' first
    | split <;> simp_all -failIfUnchanged only []
    | exact hb _ (by veir_bv_decide)
    | exact MemoryByte.isRefinedBy_refl _

private theorem emptyArray_size (α : Type) : (Array.empty : Array α).size = 0 := rfl
private theorem emptyCapacity_size (α : Type) (n : Nat) :
    (Array.emptyWithCapacity n : Array α).size = 0 := rfl

theorem llvmStoreInt_refines (memory : MemoryState) (p : Data.Pointer)
    (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (x : Data.LLVM.Int (8 * n)) (v : BitVec 64)
    (hx : x ⊒ Data.LLVM.Int.val (v.setWidth (8 * n))) :
    Interp.isRefinedBy MemoryState.isRefinedBy
      (memory.llvmStore p (.int (8 * n) x))
      (memory.store p ((UInt64.ofBitVec v).toByteArrayLE.extract 0 n)) := by
  unfold MemoryState.llvmStore
  split
  · simp [Interp.isRefinedBy]
  cases x
  case val bits =>
    have he : bits = v.setWidth (8 * n) := by simpa [Data.LLVM.Int.isRefinedBy] using hx
    subst bits
    rcases hn with rfl | rfl | rfl | rfl
    · unfold MemoryState.storeBits
      apply rawStore_refines memory p 1 (.inl rfl)
      all_goals try rfl
      all_goals try simp only [ByteArray.replicate_size, ByteArray.size_extract, UInt64.toByteArrayLE_size,
        Nat.sub_zero]
      all_goals try rfl
      all_goals intro i hi
      all_goals have hc : i = 0 := by omega
      all_goals rcases hc with rfl
      all_goals simp only [ByteArray.getElem_extract]
      all_goals simp [ByteArray.replicate, ByteArray.extend, ByteArray.emptyWithCapacity,
        Nat.fold_succ, Nat.fold_zero, Nat.min_def, ByteArray.getElem_eq_getElem_data,
        Array.getElem_push, UInt64.toByteArrayLE, MemoryByte.isRefinedBy]
      all_goals simp -failIfUnchanged []
      all_goals veir_bv_normalize
      all_goals simp -failIfUnchanged only [emptyArray_size, Nat.lt_irrefl, ↓reduceDIte]
      all_goals veir_bv_decide
    · unfold MemoryState.storeBits
      apply rawStore_refines memory p 2 (.inr (.inl rfl))
      all_goals try rfl
      all_goals try simp only [ByteArray.replicate_size, ByteArray.size_extract, UInt64.toByteArrayLE_size,
        Nat.sub_zero]
      all_goals try rfl
      all_goals intro i hi
      all_goals have hc : i = 0 ∨ i = 1 := by omega
      all_goals rcases hc with rfl | rfl
      all_goals simp only [ByteArray.getElem_extract]
      all_goals simp [ByteArray.replicate, ByteArray.extend, ByteArray.emptyWithCapacity,
        Nat.fold_succ, Nat.fold_zero, Nat.min_def, ByteArray.getElem_eq_getElem_data,
        Array.size_push, Array.getElem_push, UInt64.toByteArrayLE, MemoryByte.isRefinedBy]
      all_goals simp -failIfUnchanged []
      all_goals veir_bv_normalize
      all_goals simp -failIfUnchanged only [emptyArray_size, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      all_goals veir_bv_decide
    · unfold MemoryState.storeBits
      apply rawStore_refines memory p 4 (.inr (.inr (.inl rfl)))
      all_goals try rfl
      all_goals try simp only [ByteArray.replicate_size, ByteArray.size_extract, UInt64.toByteArrayLE_size,
        Nat.sub_zero]
      all_goals try rfl
      all_goals intro i hi
      all_goals have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals rcases hc with rfl | rfl | rfl | rfl
      all_goals simp only [ByteArray.getElem_extract]
      all_goals simp [ByteArray.replicate, ByteArray.extend, ByteArray.emptyWithCapacity,
        Nat.fold_succ, Nat.fold_zero, Nat.min_def, ByteArray.getElem_eq_getElem_data,
        Array.size_push, Array.getElem_push, UInt64.toByteArrayLE, MemoryByte.isRefinedBy]
      all_goals simp -failIfUnchanged []
      all_goals veir_bv_normalize
      all_goals simp -failIfUnchanged only [emptyArray_size, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      all_goals veir_bv_decide
    · unfold MemoryState.storeBits
      apply rawStore_refines memory p 8 (.inr (.inr (.inr rfl)))
      all_goals try rfl
      all_goals try simp only [ByteArray.replicate_size, ByteArray.size_extract, UInt64.toByteArrayLE_size,
        Nat.sub_zero]
      all_goals try rfl
      all_goals intro i hi
      all_goals have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      all_goals rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [ByteArray.getElem_extract]
      all_goals simp [ByteArray.replicate, ByteArray.extend, ByteArray.emptyWithCapacity,
        Nat.fold_succ, Nat.fold_zero, Nat.min_def, ByteArray.getElem_eq_getElem_data,
        Array.size_push, Array.getElem_push, UInt64.toByteArrayLE, MemoryByte.isRefinedBy]
      all_goals simp -failIfUnchanged []
      all_goals veir_bv_normalize
      all_goals simp -failIfUnchanged only [emptyArray_size, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      all_goals veir_bv_decide
  case poison =>
    rcases hn with rfl | rfl | rfl | rfl
    · unfold MemoryState.empoison
      apply rawStore_refines memory p 1 (.inl rfl)
      all_goals try rfl
      all_goals try simp only [ByteArray.replicate_size, ByteArray.size_extract, UInt64.toByteArrayLE_size,
        Nat.sub_zero]
      all_goals try rfl
      all_goals intro i hi
      all_goals have hc : i = 0 := by omega
      all_goals rcases hc with rfl
      all_goals simp only [ByteArray.getElem_extract]
      all_goals simp [ByteArray.replicate, ByteArray.extend, ByteArray.emptyWithCapacity,
        Nat.fold_succ, Nat.fold_zero, Nat.min_def, ByteArray.getElem_eq_getElem_data,
        Array.getElem_push, UInt64.toByteArrayLE, MemoryByte.isRefinedBy]
      all_goals simp -failIfUnchanged []
      all_goals veir_bv_normalize
      all_goals simp -failIfUnchanged only [emptyArray_size, Nat.lt_irrefl, ↓reduceDIte]
      all_goals veir_bv_decide
    · unfold MemoryState.empoison
      apply rawStore_refines memory p 2 (.inr (.inl rfl))
      all_goals try rfl
      all_goals try simp only [ByteArray.replicate_size, ByteArray.size_extract, UInt64.toByteArrayLE_size,
        Nat.sub_zero]
      all_goals try rfl
      all_goals intro i hi
      all_goals have hc : i = 0 ∨ i = 1 := by omega
      all_goals rcases hc with rfl | rfl
      all_goals simp only [ByteArray.getElem_extract]
      all_goals simp [ByteArray.replicate, ByteArray.extend, ByteArray.emptyWithCapacity,
        Nat.fold_succ, Nat.fold_zero, Nat.min_def, ByteArray.getElem_eq_getElem_data,
        Array.size_push, Array.getElem_push, UInt64.toByteArrayLE, MemoryByte.isRefinedBy]
      all_goals simp -failIfUnchanged []
      all_goals veir_bv_normalize
      all_goals simp -failIfUnchanged only [emptyArray_size, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      all_goals veir_bv_decide
    · unfold MemoryState.empoison
      apply rawStore_refines memory p 4 (.inr (.inr (.inl rfl)))
      all_goals try rfl
      all_goals try simp only [ByteArray.replicate_size, ByteArray.size_extract, UInt64.toByteArrayLE_size,
        Nat.sub_zero]
      all_goals try rfl
      all_goals intro i hi
      all_goals have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals rcases hc with rfl | rfl | rfl | rfl
      all_goals simp only [ByteArray.getElem_extract]
      all_goals simp [ByteArray.replicate, ByteArray.extend, ByteArray.emptyWithCapacity,
        Nat.fold_succ, Nat.fold_zero, Nat.min_def, ByteArray.getElem_eq_getElem_data,
        Array.size_push, Array.getElem_push, UInt64.toByteArrayLE, MemoryByte.isRefinedBy]
      all_goals simp -failIfUnchanged []
      all_goals veir_bv_normalize
      all_goals simp -failIfUnchanged only [emptyArray_size, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      all_goals veir_bv_decide
    · unfold MemoryState.empoison
      apply rawStore_refines memory p 8 (.inr (.inr (.inr rfl)))
      all_goals try rfl
      all_goals try simp only [ByteArray.replicate_size, ByteArray.size_extract, UInt64.toByteArrayLE_size,
        Nat.sub_zero]
      all_goals try rfl
      all_goals intro i hi
      all_goals have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      all_goals rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [ByteArray.getElem_extract]
      all_goals simp [ByteArray.replicate, ByteArray.extend, ByteArray.emptyWithCapacity,
        Nat.fold_succ, Nat.fold_zero, Nat.min_def, ByteArray.getElem_eq_getElem_data,
        Array.size_push, Array.getElem_push, UInt64.toByteArrayLE, MemoryByte.isRefinedBy]
      all_goals simp -failIfUnchanged []
      all_goals veir_bv_normalize
      all_goals simp -failIfUnchanged only [emptyArray_size, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      all_goals veir_bv_decide

private theorem llvmStorePtr_toInt_refines (memory : MemoryState) (p : Data.Pointer)
    (x : Data.LLVM.Ptr) (v : BitVec 64)
    (hx : x.toInt ⊒ Data.LLVM.Int.val v) :
    Interp.isRefinedBy MemoryState.isRefinedBy
      (memory.llvmStore p (.addr x))
      (memory.store p (UInt64.ofBitVec v).toByteArrayLE) := by
  unfold MemoryState.llvmStore
  split
  · simp [Interp.isRefinedBy]
  cases x
  case val q =>
    have he : q.address.toBitVec = v := by simpa [Data.LLVM.Ptr.toInt, Data.LLVM.Int.isRefinedBy] using hx
    subst v
    unfold MemoryState.storeByte64
    apply rawStore_refines memory p 8 (.inr (.inr (.inr rfl)))
    all_goals try simp only [UInt64.toByteArrayLE_size, ByteArray.replicate_size]
    all_goals intro i hi
    all_goals have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [Data.LLVM.Ptr.toByte, Data.LLVM.Byte.fromUInt64, MemoryByte.isRefinedBy,
      UInt64.toByteArrayLE, ByteArray.replicate, ByteArray.extend, ByteArray.emptyWithCapacity,
      Nat.fold_succ, Nat.fold_zero, ByteArray.getElem_eq_getElem_data, Array.getElem_push,
      emptyArray_size]
    all_goals veir_bv_normalize
    all_goals simp -failIfUnchanged only []
    all_goals veir_bv_decide
  case poison =>
    unfold MemoryState.storeByte64
    apply rawStore_refines memory p 8 (.inr (.inr (.inr rfl)))
    all_goals try simp only [UInt64.toByteArrayLE_size, ByteArray.replicate_size]
    all_goals intro i hi
    all_goals have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [Data.LLVM.Ptr.toByte, Data.LLVM.Byte.allPoison, MemoryByte.isRefinedBy,
      UInt64.toByteArrayLE, ByteArray.replicate, ByteArray.extend, ByteArray.emptyWithCapacity,
      Nat.fold_succ, Nat.fold_zero, ByteArray.getElem_eq_getElem_data, Array.getElem_push,
      emptyArray_size]
    all_goals veir_bv_normalize
    all_goals simp -failIfUnchanged only []
    all_goals change (255 : UInt8) ||| _ = 255
    all_goals veir_bv_decide

theorem llvmStorePtr_refines (memory : MemoryState) (p : Data.Pointer)
    (x : Data.LLVM.Ptr) (v : BitVec 64)
    (hx : x ⊒ Data.LLVM.Ptr.val ⟨UInt64.ofBitVec v⟩) :
    Interp.isRefinedBy MemoryState.isRefinedBy
      (memory.llvmStore p (.addr x))
      (memory.store p ((UInt64.ofBitVec v).toByteArrayLE.extract 0 8)) := by
  have hi : x.toInt ⊒ Data.LLVM.Int.val v := by
    cases x with
    | val q =>
      have hq : q = ⟨UInt64.ofBitVec v⟩ := by
        simpa [Data.LLVM.Ptr.isRefinedBy, Data.Pointer.isRefinedBy, eq_comm] using hx
      subst q
      simp [Data.LLVM.Ptr.toInt, Data.LLVM.Int.isRefinedBy]
    | poison => simp [Data.LLVM.Ptr.toInt, Data.LLVM.Int.isRefinedBy]
  have he : (UInt64.ofBitVec v).toByteArrayLE.extract 0 8 = (UInt64.ofBitVec v).toByteArrayLE := by
    simpa only [UInt64.toByteArrayLE_size] using (ByteArray.extract_zero_size (b := (UInt64.ofBitVec v).toByteArrayLE))
  simp only [he]
  exact llvmStorePtr_toInt_refines memory p x v hi

end Stores

/-! ## LLVM store patterns -/

section StorePatternLemmas

/- These proofs step through the lifted memory accesses by hand. -/
attribute [-isel] Sim.bind_monadLift_left_iff

/- Keep the register that a cast introduces a variable, for the proofs to `intro`. -/
theorem lowerStore_reg_sb_of (store_refines : StorePrimitiveRefines 1) :
    Puddle.CTree.Pattern.Valid (lowerStore .reg 1 .sb) := by
  simpIselSemantics
  intro ty value conforms argType arg harg props verified width memory
  have types := memAccessWidth_cases width
  rcases types with (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩)
  · simp only [RuntimeValue.Conforms.integerType] at conforms
    obtain ⟨x, rfl⟩ := conforms
    cases arg <;> simp [isel]
    rename_i pointer
    cases pointer with
    | poison => simp
    | val p =>
      simp only [Data.LLVM.Ptr.toInt, RuntimeValue.storedType]
      cases ha : p.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
          (Attribute.of IntegerType (IntegerType.signless 8))) <;> simp [ha, isel]
      cases hs : memory.llvmStore p (.int 8 x) <;> simp [isel]
      intro ra hra rv hrv
      have href := store_refines memory p (TypeAttr.of IntegerType ⟨8, sign⟩) (.int 8 x) rv width
        (by simp) (by cases x <;> simp_all [StoreValueRefines, Data.LLVM.Int.isRefinedBy])
      rw [hs] at href
      simpa [hra, riscvEffectiveAddr, RISCVMemProperties.imm12, MemoryState.decode,
        OperationResult.isRefinedBy] using
        rawStore_sim memory _ p ((UInt64.ofBitVec rv.val).toByteArrayLE.extract 0 1) href
  · contradiction

theorem lowerStore_reg_sh_of (store_refines : StorePrimitiveRefines 2) :
    Puddle.CTree.Pattern.Valid (lowerStore .reg 2 .sh) := by
  simpIselSemantics
  intro ty value conforms argType arg harg props verified width memory
  have types := memAccessWidth_cases width
  rcases types with (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩)
  · simp only [RuntimeValue.Conforms.integerType] at conforms
    obtain ⟨x, rfl⟩ := conforms
    cases arg <;> simp [isel]
    rename_i pointer
    cases pointer with
    | poison => simp
    | val p =>
      simp only [Data.LLVM.Ptr.toInt, RuntimeValue.storedType]
      cases ha : p.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
          (Attribute.of IntegerType (IntegerType.signless 16))) <;> simp [ha, isel]
      cases hs : memory.llvmStore p (.int 16 x) <;> simp [isel]
      intro ra hra rv hrv
      have href := store_refines memory p (TypeAttr.of IntegerType ⟨16, sign⟩) (.int 16 x) rv width
        (by simp) (by cases x <;> simp_all [StoreValueRefines, Data.LLVM.Int.isRefinedBy])
      rw [hs] at href
      simpa [hra, riscvEffectiveAddr, RISCVMemProperties.imm12, MemoryState.decode,
        OperationResult.isRefinedBy] using
        rawStore_sim memory _ p ((UInt64.ofBitVec rv.val).toByteArrayLE.extract 0 2) href
  · contradiction

theorem lowerStore_reg_sw_of (store_refines : StorePrimitiveRefines 4) :
    Puddle.CTree.Pattern.Valid (lowerStore .reg 4 .sw) := by
  simpIselSemantics
  intro ty value conforms argType arg harg props verified width memory
  have types := memAccessWidth_cases width
  rcases types with (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩)
  · simp only [RuntimeValue.Conforms.integerType] at conforms
    obtain ⟨x, rfl⟩ := conforms
    cases arg <;> simp [isel]
    rename_i pointer
    cases pointer with
    | poison => simp
    | val p =>
      simp only [Data.LLVM.Ptr.toInt, RuntimeValue.storedType]
      cases ha : p.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
          (Attribute.of IntegerType (IntegerType.signless 32))) <;> simp [ha, isel]
      cases hs : memory.llvmStore p (.int 32 x) <;> simp [isel]
      intro ra hra rv hrv
      have href := store_refines memory p (TypeAttr.of IntegerType ⟨32, sign⟩) (.int 32 x) rv width
        (by simp) (by cases x <;> simp_all [StoreValueRefines, Data.LLVM.Int.isRefinedBy])
      rw [hs] at href
      simpa [hra, riscvEffectiveAddr, RISCVMemProperties.imm12, MemoryState.decode,
        OperationResult.isRefinedBy] using
        rawStore_sim memory _ p ((UInt64.ofBitVec rv.val).toByteArrayLE.extract 0 4) href
  · contradiction

set_option maxHeartbeats 800000 in
theorem lowerStore_reg_sd_of (store_refines : StorePrimitiveRefines 8) :
    Puddle.CTree.Pattern.Valid (lowerStore .reg 8 .sd) := by
  simpIselSemantics
  intro ty value conforms argType arg harg props verified width memory
  have types := memAccessWidth_cases width
  rcases types with (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩)
  · simp only [RuntimeValue.Conforms.integerType] at conforms
    obtain ⟨x, rfl⟩ := conforms
    cases arg <;> simp [isel]
    rename_i pointer
    cases pointer with
    | poison => simp
    | val p =>
      simp only [Data.LLVM.Ptr.toInt, RuntimeValue.storedType]
      cases ha : p.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
          (Attribute.of IntegerType (IntegerType.signless 64))) <;> simp [ha, isel]
      cases hs : memory.llvmStore p (.int 64 x) <;> simp [isel]
      intro ra hra rv hrv
      have href := store_refines memory p (TypeAttr.of IntegerType ⟨64, sign⟩) (.int 64 x) rv width
        (by simp) (by cases x <;> simp_all [StoreValueRefines, Data.LLVM.Int.isRefinedBy])
      rw [hs] at href
      rw [store_fullWidth] at href
      simpa [hra, riscvEffectiveAddr, RISCVMemProperties.imm12, MemoryState.decode,
        OperationResult.isRefinedBy] using
        rawStore_sim memory _ p (UInt64.ofBitVec rv.val).toByteArrayLE href
  · simp only [RuntimeValue.Conforms.llvmPointerType] at conforms
    obtain ⟨x, rfl⟩ := conforms
    cases arg <;> simp [isel]
    rename_i base
    cases base with
    | poison => simp
    | val p =>
      simp only [Data.LLVM.Ptr.toInt, RuntimeValue.storedType]
      cases ha : p.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
          (Attribute.of LLVM.PointerType LLVM.PointerType.mk)) <;> simp [ha, isel]
      cases hs : memory.llvmStore p (.addr x) <;> simp [isel]
      intro ra hra rv hrv
      have href := store_refines memory p (TypeAttr.of LLVM.PointerType pointer) (.addr x) rv width
        (by simp) (by cases x <;> simp_all [StoreValueRefines, Data.LLVM.Ptr.isRefinedBy,
          Data.Pointer.isRefinedBy])
      rw [hs] at href
      rw [store_fullWidth] at href
      simpa [hra, riscvEffectiveAddr, RISCVMemProperties.imm12, MemoryState.decode,
        OperationResult.isRefinedBy] using
        rawStore_sim memory _ p (UInt64.ofBitVec rv.val).toByteArrayLE href

end StorePatternLemmas

/-! ## LLVM store patterns with a folded offset -/

section StoreFoldedPatternLemmas

/- These proofs step through the lifted memory accesses by hand. -/
attribute [-isel] Sim.bind_monadLift_left_iff

/- Keep the register that a cast introduces a variable, for the proofs to `intro`. -/
theorem lowerStore_gepConst_sb_of (store_refines : StorePrimitiveRefines 1) :
    Puddle.CTree.Pattern.Valid (lowerStore .gepConst 1 .sb) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro ty value conforms argType arg harg gepType gep verifiedGEP address before after hinterp props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [Array.size_singleton, Array.size_empty] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison] = #[.addr .poison] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p)] = #[.addr (.val p)] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · simp only [RuntimeValue.Conforms.integerType] at conforms
        obtain ⟨x, rfl⟩ := conforms
        simp only [RuntimeValue.storedType]
        cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType (IntegerType.signless 8))) <;> simp [ha, isel]
        cases hs : memory.llvmStore addr (.int 8 x) <;> simp [isel]
        simp [hselect, isel]
        intro ra hra rv hrv
        have heffective : riscvEffectiveAddr ra.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hra, selectedOffset_signExtend gep #[] offset hcount hselect]
        have href := store_refines memory addr (TypeAttr.of IntegerType ⟨8, sign⟩) (.int 8 x) rv width
          (by simp) (by cases x <;> simp_all [StoreValueRefines, Data.LLVM.Int.isRefinedBy])
        rw [hs] at href
        simpa [heffective, MemoryState.decode, OperationResult.isRefinedBy] using
          rawStore_sim memory _ addr ((UInt64.ofBitVec rv.val).toByteArrayLE.extract 0 1) href
      · contradiction

theorem lowerStore_gepConst_sh_of (store_refines : StorePrimitiveRefines 2) :
    Puddle.CTree.Pattern.Valid (lowerStore .gepConst 2 .sh) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro ty value conforms argType arg harg gepType gep verifiedGEP address before after hinterp props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [Array.size_singleton, Array.size_empty] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison] = #[.addr .poison] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p)] = #[.addr (.val p)] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · simp only [RuntimeValue.Conforms.integerType] at conforms
        obtain ⟨x, rfl⟩ := conforms
        simp only [RuntimeValue.storedType]
        cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType (IntegerType.signless 16))) <;> simp [ha, isel]
        cases hs : memory.llvmStore addr (.int 16 x) <;> simp [isel]
        simp [hselect, isel]
        intro ra hra rv hrv
        have heffective : riscvEffectiveAddr ra.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hra, selectedOffset_signExtend gep #[] offset hcount hselect]
        have href := store_refines memory addr (TypeAttr.of IntegerType ⟨16, sign⟩) (.int 16 x) rv width
          (by simp) (by cases x <;> simp_all [StoreValueRefines, Data.LLVM.Int.isRefinedBy])
        rw [hs] at href
        simpa [heffective, MemoryState.decode, OperationResult.isRefinedBy] using
          rawStore_sim memory _ addr ((UInt64.ofBitVec rv.val).toByteArrayLE.extract 0 2) href
      · contradiction

theorem lowerStore_gepConst_sw_of (store_refines : StorePrimitiveRefines 4) :
    Puddle.CTree.Pattern.Valid (lowerStore .gepConst 4 .sw) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro ty value conforms argType arg harg gepType gep verifiedGEP address before after hinterp props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [Array.size_singleton, Array.size_empty] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison] = #[.addr .poison] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p)] = #[.addr (.val p)] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · simp only [RuntimeValue.Conforms.integerType] at conforms
        obtain ⟨x, rfl⟩ := conforms
        simp only [RuntimeValue.storedType]
        cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType (IntegerType.signless 32))) <;> simp [ha, isel]
        cases hs : memory.llvmStore addr (.int 32 x) <;> simp [isel]
        simp [hselect, isel]
        intro ra hra rv hrv
        have heffective : riscvEffectiveAddr ra.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hra, selectedOffset_signExtend gep #[] offset hcount hselect]
        have href := store_refines memory addr (TypeAttr.of IntegerType ⟨32, sign⟩) (.int 32 x) rv width
          (by simp) (by cases x <;> simp_all [StoreValueRefines, Data.LLVM.Int.isRefinedBy])
        rw [hs] at href
        simpa [heffective, MemoryState.decode, OperationResult.isRefinedBy] using
          rawStore_sim memory _ addr ((UInt64.ofBitVec rv.val).toByteArrayLE.extract 0 4) href
      · contradiction

set_option maxHeartbeats 800000 in
theorem lowerStore_gepConst_sd_of (store_refines : StorePrimitiveRefines 8) :
    Puddle.CTree.Pattern.Valid (lowerStore .gepConst 8 .sd) := by
  simpIselSemantics [-UInt64.ofInt_add]
  intro ty value conforms argType arg harg gepType gep verifiedGEP address before after hinterp props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [Array.size_singleton, Array.size_empty] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison] = #[.addr .poison] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p)] = #[.addr (.val p)] ++ (#[] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · simp only [RuntimeValue.Conforms.integerType] at conforms
        obtain ⟨x, rfl⟩ := conforms
        simp only [RuntimeValue.storedType]
        cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType (IntegerType.signless 64))) <;> simp [ha, isel]
        cases hs : memory.llvmStore addr (.int 64 x) <;> simp [isel]
        simp [hselect, isel]
        intro ra hra rv hrv
        have heffective : riscvEffectiveAddr ra.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hra, selectedOffset_signExtend gep #[] offset hcount hselect]
        have href := store_refines memory addr (TypeAttr.of IntegerType ⟨64, sign⟩) (.int 64 x) rv width
          (by simp) (by cases x <;> simp_all [StoreValueRefines, Data.LLVM.Int.isRefinedBy])
        rw [hs] at href
        rw [store_fullWidth] at href
        simpa [heffective, MemoryState.decode, OperationResult.isRefinedBy] using
          rawStore_sim memory _ addr (UInt64.ofBitVec rv.val).toByteArrayLE href
      · simp only [RuntimeValue.Conforms.llvmPointerType] at conforms
        obtain ⟨x, rfl⟩ := conforms
        simp only [RuntimeValue.storedType]
        cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of LLVM.PointerType LLVM.PointerType.mk)) <;> simp [ha, isel]
        cases hs : memory.llvmStore addr (.addr x) <;> simp [isel]
        simp [hselect, isel, Data.LLVM.Ptr.toInt]
        intro ra hra rv hrv
        have heffective : riscvEffectiveAddr ra.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hra, selectedOffset_signExtend gep #[] offset hcount hselect]
        have href := store_refines memory addr (TypeAttr.of LLVM.PointerType pointer) (.addr x) rv width
          (by simp) (by cases x <;> simp_all [StoreValueRefines])
        rw [hs] at href
        rw [store_fullWidth] at href
        simpa [heffective, MemoryState.decode, OperationResult.isRefinedBy] using
          rawStore_sim memory _ addr (UInt64.ofBitVec rv.val).toByteArrayLE href

theorem lowerStore_gepIndex_sb_of (store_refines : StorePrimitiveRefines 1) :
    Puddle.CTree.Pattern.Valid (lowerStore .gepIndex 1 .sb) := by
  simpIselSemantics [←Attribute.integerType_eq_of, -UInt64.ofInt_add]
  intro ty value conforms argType arg harg indexSign index verifiedIndex gepType gep verifiedGEP address before after hinterp props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg, .int 64 (.val (BitVec.ofInt 64 index.value.value))] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[index] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [List.size_toArray, List.length_cons, List.length_nil] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison, .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr .poison] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[index] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p), .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr (.val p)] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[index] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · simp only [RuntimeValue.Conforms.integerType] at conforms
        obtain ⟨x, rfl⟩ := conforms
        simp only [RuntimeValue.storedType]
        cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType (IntegerType.signless 8))) <;> simp [ha, isel]
        cases hs : memory.llvmStore addr (.int 8 x) <;> simp [isel]
        simp [hselect, isel]
        intro ra hra rv hrv
        have heffective : riscvEffectiveAddr ra.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hra, selectedOffset_signExtend gep #[index] offset hcount hselect]
        have href := store_refines memory addr (TypeAttr.of IntegerType ⟨8, sign⟩) (.int 8 x) rv width
          (by simp) (by cases x <;> simp_all [StoreValueRefines, Data.LLVM.Int.isRefinedBy])
        rw [hs] at href
        simpa [heffective, MemoryState.decode, OperationResult.isRefinedBy] using
          rawStore_sim memory _ addr ((UInt64.ofBitVec rv.val).toByteArrayLE.extract 0 1) href
      · contradiction

theorem lowerStore_gepIndex_sh_of (store_refines : StorePrimitiveRefines 2) :
    Puddle.CTree.Pattern.Valid (lowerStore .gepIndex 2 .sh) := by
  simpIselSemantics [←Attribute.integerType_eq_of, -UInt64.ofInt_add]
  intro ty value conforms argType arg harg indexSign index verifiedIndex gepType gep verifiedGEP address before after hinterp props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg, .int 64 (.val (BitVec.ofInt 64 index.value.value))] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[index] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [List.size_toArray, List.length_cons, List.length_nil] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison, .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr .poison] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[index] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p), .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr (.val p)] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[index] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · simp only [RuntimeValue.Conforms.integerType] at conforms
        obtain ⟨x, rfl⟩ := conforms
        simp only [RuntimeValue.storedType]
        cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType (IntegerType.signless 16))) <;> simp [ha, isel]
        cases hs : memory.llvmStore addr (.int 16 x) <;> simp [isel]
        simp [hselect, isel]
        intro ra hra rv hrv
        have heffective : riscvEffectiveAddr ra.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hra, selectedOffset_signExtend gep #[index] offset hcount hselect]
        have href := store_refines memory addr (TypeAttr.of IntegerType ⟨16, sign⟩) (.int 16 x) rv width
          (by simp) (by cases x <;> simp_all [StoreValueRefines, Data.LLVM.Int.isRefinedBy])
        rw [hs] at href
        simpa [heffective, MemoryState.decode, OperationResult.isRefinedBy] using
          rawStore_sim memory _ addr ((UInt64.ofBitVec rv.val).toByteArrayLE.extract 0 2) href
      · contradiction

theorem lowerStore_gepIndex_sw_of (store_refines : StorePrimitiveRefines 4) :
    Puddle.CTree.Pattern.Valid (lowerStore .gepIndex 4 .sw) := by
  simpIselSemantics [←Attribute.integerType_eq_of, -UInt64.ofInt_add]
  intro ty value conforms argType arg harg indexSign index verifiedIndex gepType gep verifiedGEP address before after hinterp props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg, .int 64 (.val (BitVec.ofInt 64 index.value.value))] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[index] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [List.size_toArray, List.length_cons, List.length_nil] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison, .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr .poison] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[index] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p), .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr (.val p)] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[index] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · simp only [RuntimeValue.Conforms.integerType] at conforms
        obtain ⟨x, rfl⟩ := conforms
        simp only [RuntimeValue.storedType]
        cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType (IntegerType.signless 32))) <;> simp [ha, isel]
        cases hs : memory.llvmStore addr (.int 32 x) <;> simp [isel]
        simp [hselect, isel]
        intro ra hra rv hrv
        have heffective : riscvEffectiveAddr ra.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hra, selectedOffset_signExtend gep #[index] offset hcount hselect]
        have href := store_refines memory addr (TypeAttr.of IntegerType ⟨32, sign⟩) (.int 32 x) rv width
          (by simp) (by cases x <;> simp_all [StoreValueRefines, Data.LLVM.Int.isRefinedBy])
        rw [hs] at href
        simpa [heffective, MemoryState.decode, OperationResult.isRefinedBy] using
          rawStore_sim memory _ addr ((UInt64.ofBitVec rv.val).toByteArrayLE.extract 0 4) href
      · contradiction

set_option maxHeartbeats 800000 in
theorem lowerStore_gepIndex_sd_of (store_refines : StorePrimitiveRefines 8) :
    Puddle.CTree.Pattern.Valid (lowerStore .gepIndex 8 .sd) := by
  simpIselSemantics [←Attribute.integerType_eq_of, -UInt64.ofInt_add]
  intro ty value conforms argType arg harg indexSign index verifiedIndex gepType gep verifiedGEP address before after hinterp props verified selected width memory
  change Llvm.interpretOp' .getelementptr gep #[gepType] #[arg, .int 64 (.val (BitVec.ofInt 64 index.value.value))] #[] before
    .riscv64 = .ok (#[address], after, none) at hinterp
  obtain ⟨offset, hselect⟩ := Option.isSome_iff_exists.mp selected
  have hcount : (gep.rawConstantIndices.values.filter (· == -2147483648)).size ≤ (#[index] : Array GMIRConstantProperties).size := by
    have := verifiedGEP.llvm_gep_dynamic_count
    simp only [List.size_toArray, List.length_cons, List.length_nil] at this ⊢
    omega
  cases arg <;> try (have h := hinterp; simp [Llvm.interpretOp'] at h)
  rename_i pointer
  cases pointer with
  | poison =>
      have h := hinterp
      rw [show #[RuntimeValue.addr .poison, .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr .poison] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected_poison gep #[index] offset #[gepType] before hcount hselect] at h
      have hv : address = .addr .poison := by have := h.symm; simp at this; exact this.1
      subst address
      simp
  | val p =>
      let addr : Data.Pointer := ⟨UInt64.ofInt (p.address.toNat + offset)⟩
      have h := hinterp
      rw [show #[RuntimeValue.addr (.val p), .int 64 (.val (BitVec.ofInt 64 index.value.value))] = #[.addr (.val p)] ++ (#[index] : Array GMIRConstantProperties).map
        (fun idx => RuntimeValue.int 64 (.val (BitVec.ofInt 64 idx.value.value))) from by simp,
        interpretGEP_selected gep #[index] offset #[gepType] before p hcount hselect] at h
      have hv : address = .addr (.val addr) := by have := h.symm; simp [-UInt64.ofInt_add] at this; exact this.1
      subst address
      obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, wrong⟩) := memAccessWidth_cases width
      · simp only [RuntimeValue.Conforms.integerType] at conforms
        obtain ⟨x, rfl⟩ := conforms
        simp only [RuntimeValue.storedType]
        cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of IntegerType (IntegerType.signless 64))) <;> simp [ha, isel]
        cases hs : memory.llvmStore addr (.int 64 x) <;> simp [isel]
        simp [hselect, isel]
        intro ra hra rv hrv
        have heffective : riscvEffectiveAddr ra.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hra, selectedOffset_signExtend gep #[index] offset hcount hselect]
        have href := store_refines memory addr (TypeAttr.of IntegerType ⟨64, sign⟩) (.int 64 x) rv width
          (by simp) (by cases x <;> simp_all [StoreValueRefines, Data.LLVM.Int.isRefinedBy])
        rw [hs] at href
        rw [store_fullWidth] at href
        simpa [heffective, MemoryState.decode, OperationResult.isRefinedBy] using
          rawStore_sim memory _ addr (UInt64.ofBitVec rv.val).toByteArrayLE href
      · simp only [RuntimeValue.Conforms.llvmPointerType] at conforms
        obtain ⟨x, rfl⟩ := conforms
        simp only [RuntimeValue.storedType]
        cases ha : addr.checkAlignment (Llvm.accessAlignment DataLayout.riscv64 props.alignment
            (Attribute.of LLVM.PointerType LLVM.PointerType.mk)) <;> simp [ha, isel]
        cases hs : memory.llvmStore addr (.addr x) <;> simp [isel]
        simp [hselect, isel, Data.LLVM.Ptr.toInt]
        intro ra hra rv hrv
        have heffective : riscvEffectiveAddr ra.val
            ({ value := BitVec.ofInt 64 offset, volatile_ := props.volatile_ } : RISCVMemProperties).imm12 =
            addr.address.toBitVec := by
          dsimp only [riscvEffectiveAddr, RISCVMemProperties.imm12, addr]
          rw [pointer_add_offset]
          simp [hra, selectedOffset_signExtend gep #[index] offset hcount hselect]
        have href := store_refines memory addr (TypeAttr.of LLVM.PointerType pointer) (.addr x) rv width
          (by simp) (by cases x <;> simp_all [StoreValueRefines])
        rw [hs] at href
        rw [store_fullWidth] at href
        simpa [heffective, MemoryState.decode, OperationResult.isRefinedBy] using
          rawStore_sim memory _ addr (UInt64.ofBitVec rv.val).toByteArrayLE href

end StoreFoldedPatternLemmas

/-! ## LLVM stores -/

section StorePatterns

/-- A register realization of an LLVM integer or pointer gives a refining raw store. -/
theorem storePrimitiveRefines (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) :
    StorePrimitiveRefines n := by
  intro memory p ty value reg width conforms href
  obtain (⟨sign, rfl⟩ | ⟨pointer, rfl, rfl⟩) := memAccessWidth_cases width
  · simp only [RuntimeValue.Conforms.integerType] at conforms
    obtain ⟨x, rfl⟩ := conforms
    exact llvmStoreInt_refines memory p n hn x reg.val href
  · simp only [RuntimeValue.Conforms.llvmPointerType] at conforms
    obtain ⟨x, rfl⟩ := conforms
    exact llvmStorePtr_refines memory p x reg.val href

theorem lowerStore_reg_sb_valid :
    Puddle.CTree.Pattern.Valid (lowerStore .reg 1 .sb) :=
  lowerStore_reg_sb_of (storePrimitiveRefines 1 (.inl rfl))

theorem lowerStore_reg_sh_valid :
    Puddle.CTree.Pattern.Valid (lowerStore .reg 2 .sh) :=
  lowerStore_reg_sh_of (storePrimitiveRefines 2 (.inr (.inl rfl)))

theorem lowerStore_reg_sw_valid :
    Puddle.CTree.Pattern.Valid (lowerStore .reg 4 .sw) :=
  lowerStore_reg_sw_of (storePrimitiveRefines 4 (.inr (.inr (.inl rfl))))

theorem lowerStore_reg_sd_valid :
    Puddle.CTree.Pattern.Valid (lowerStore .reg 8 .sd) :=
  lowerStore_reg_sd_of (storePrimitiveRefines 8 (.inr (.inr (.inr rfl))))

theorem lowerStore_gepConst_sb_valid :
    Puddle.CTree.Pattern.Valid (lowerStore .gepConst 1 .sb) :=
  lowerStore_gepConst_sb_of (storePrimitiveRefines 1 (.inl rfl))

theorem lowerStore_gepConst_sh_valid :
    Puddle.CTree.Pattern.Valid (lowerStore .gepConst 2 .sh) :=
  lowerStore_gepConst_sh_of (storePrimitiveRefines 2 (.inr (.inl rfl)))

theorem lowerStore_gepConst_sw_valid :
    Puddle.CTree.Pattern.Valid (lowerStore .gepConst 4 .sw) :=
  lowerStore_gepConst_sw_of (storePrimitiveRefines 4 (.inr (.inr (.inl rfl))))

theorem lowerStore_gepConst_sd_valid :
    Puddle.CTree.Pattern.Valid (lowerStore .gepConst 8 .sd) :=
  lowerStore_gepConst_sd_of (storePrimitiveRefines 8 (.inr (.inr (.inr rfl))))

theorem lowerStore_gepIndex_sb_valid :
    Puddle.CTree.Pattern.Valid (lowerStore .gepIndex 1 .sb) :=
  lowerStore_gepIndex_sb_of (storePrimitiveRefines 1 (.inl rfl))

theorem lowerStore_gepIndex_sh_valid :
    Puddle.CTree.Pattern.Valid (lowerStore .gepIndex 2 .sh) :=
  lowerStore_gepIndex_sh_of (storePrimitiveRefines 2 (.inr (.inl rfl)))

theorem lowerStore_gepIndex_sw_valid :
    Puddle.CTree.Pattern.Valid (lowerStore .gepIndex 4 .sw) :=
  lowerStore_gepIndex_sw_of (storePrimitiveRefines 4 (.inr (.inr (.inl rfl))))

theorem lowerStore_gepIndex_sd_valid :
    Puddle.CTree.Pattern.Valid (lowerStore .gepIndex 8 .sd) :=
  lowerStore_gepIndex_sd_of (storePrimitiveRefines 8 (.inr (.inr (.inr rfl))))

end StorePatterns

/-! ## Global addresses and lifetime markers -/

section Memory

/-! Address materialization, lifetime, and memory intrinsics. -/


/-- A zero-length memcpy succeeds even in empty memory, while the emitted call fails. -/
theorem memcpyCall_semantics_counterexample :
    Llvm.interpretOp' .intr__memcpy (default : LLVMMemIntrinsicProperties) #[]
      #[.addr (.val ⟨0⟩), .addr (.val ⟨0⟩), .int 64 (.val 0)] #[]
      MemoryState.empty DataLayout.riscv64 = Interp.ok (#[], MemoryState.empty, none) ∧
    Riscv_Cf.interpretOp' .call ⟨some ⟨"@memcpy"⟩⟩ #[]
      #[.reg ⟨0⟩, .reg ⟨0⟩, .reg ⟨0⟩] #[] = Interp.fail none := by
  constructor
  · rfl
  · rfl

/-- A zero-length memset succeeds even in empty memory, while the emitted call fails. -/
theorem memsetCall_semantics_counterexample :
    Llvm.interpretOp' .intr__memset (default : LLVMMemIntrinsicProperties) #[]
      #[.addr (.val ⟨0⟩), .int 8 (.val 0), .int 64 (.val 0)] #[]
      MemoryState.empty DataLayout.riscv64 = Interp.ok (#[], MemoryState.empty, none) ∧
    Riscv_Cf.interpretOp' .call ⟨some ⟨"@memset"⟩⟩ #[]
      #[.reg ⟨0⟩, .reg ⟨0⟩, .reg ⟨0⟩] #[] = Interp.fail none := by
  constructor
  · rfl
  · rfl

theorem lifetimeStart_valid :
    Puddle.CTree.Pattern.Valid (lowerLifetime .intr__lifetime__start) := by
  simpIselSemantics

theorem lifetimeEnd_valid :
    Puddle.CTree.Pattern.Valid (lowerLifetime .intr__lifetime__end) := by
  simpIselSemantics

theorem gmirGlobalValue_pattern_valid :
    Puddle.CTree.Pattern.Valid gmirGlobalValue_pattern := by
  simpIselSemantics
  intro ty props verified
  obtain ⟨p, rfl⟩ := verified.gmir_global_value_result_type
  intro _ memory
  cases hglobal : memory.pointerToGlobal props.global_name.value with
  | none => simp
  | some pointer =>
    rcases pointer with ⟨address⟩
    simp [isel, Builtin.interpretUnrealizedConversionCastCTree,
      Attribute.of_def, -Attribute.llvmPointerType_eq_of, MemoryState.ptrFromInt,
      MemoryState.decode, MemoryState.isRefinedBy_refl]

/- No validity theorem is exported for the call fallbacks: the checked
`memcpyCall_semantics_counterexample` and `memsetCall_semantics_counterexample`
above show that the emitted calls have no local interpreter semantics. -/

end Memory

end Veir
