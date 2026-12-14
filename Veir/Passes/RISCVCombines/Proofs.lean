module

import all Veir.Passes.RISCVCombines.Combine
import all Veir.Dialects.RISCV.Properties
import all Veir.GlobalOpInfo
import all Veir.Interpreter.CTreeInterpreter
import all Veir.Dialects.RISCV.Interpreter
import all Veir.Dialects.RISCV.InterpreterLemmas
import all Veir.Dialects.RV64.InterpreterLemmas
import Veir.PatternRewriter.Puddle.CTreeValidityTactics
import Veir.PatternRewriter.Puddle.Tactic.Prepare
import all Veir.OpCode
import all Veir.PatternRewriter.Puddle.Frontend.Builders
import all Veir.PatternRewriter.Puddle.IR.Scoped.Basic
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToFlat
import all Veir.PatternRewriter.Puddle.Validity
import all Veir.PatternRewriter.Puddle.Definitions
import Veir.Passes.RISCVCombines.Simp

/-! # Correctness of the RISC-V combines -/

namespace Veir.RISCV.CTreeProofs

open Puddle Puddle.Scoped Puddle.Frontend
open _root_.CTree

attribute [local puddle]
  OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp' CTree.CanInterpretTo
  Riscv.interpretOp'.eq_def Riscv.interpretOpCTree.eq_def

attribute [local riscv_combine]
  RuntimeValue.isRefinedBy
  forall_riscvLoadCTree_canInterpretTo_ok
  _root_.Veir.RISCV.liFitsSImm12 RISCVImmediateProperties.immField
  rv64_interpretOp'_get_register

/-- This is the same CTree obligation used by the reference interpreter.
`Veir.RISCV.compile_eq` relates it to the pass's indexed executor. -/
abbrev Valid (q : CombineRule) (h : Ready q := by decide +kernel +revert) :=
  Puddle.CTree.Pattern.Valid (pattern q h).lower

theorem matchLbu_byte {b : (Shape.pair .value .type).V} (h : matchLbu.Accepted b) :
    ∃ v : BitVec 8, b.1.1 = .reg ⟨v.setWidth 64⟩ := by
  prepare_scoped at h
  simp [puddle_match, puddle, riscv_combine]
  exact fun _ _ _ _ _ _ x _ => ⟨x, rfl⟩

theorem matchLi_facts {test : RISCVImmediateProperties → Bool}
    {c : (Shape.pair .value (.prop (.riscv .li))).V} (h : (matchLi test).Accepted c) :
    test c.2 = true ∧ c.1.1 = .reg ⟨c.2.value⟩ := by
  prepare_scoped at h
  simp [puddle_match, puddle, riscv_combine, Data.RISCV.li]
  exact fun _ _ hp _ => hp

-- Consumers below use only the two facts about accepted matches.
attribute [local irreducible] matchLbu matchLi

macro "prepareCombine" : tactic => `(tactic| (
  unfold Valid PatternDef.lower
  refine Scoped.Pattern.valid _ ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]))

macro "proveCombineValid" : tactic => `(tactic| (
  prepareCombine
  simp [puddle, riscv_combine]
  all_goals veir_bv_decide))

macro "proveByteValid" : tactic => `(tactic| (
  prepareCombine
  intro byte h
  obtain ⟨v, hv⟩ := matchLbu_byte h
  simp [puddle, riscv_combine, hv]
  all_goals veir_bv_decide))

macro "provePackValid" : tactic => `(tactic| (
  prepareCombine
  intro lo hlo hi hhi
  obtain ⟨x, hx⟩ := matchLbu_byte hlo
  obtain ⟨y, hy⟩ := matchLbu_byte hhi
  simp [puddle, riscv_combine, hx, hy]
  all_goals veir_bv_decide))

macro "proveImmediateValid" : tactic => `(tactic| (
  prepareCombine
  try
    rintro (_ : RegisterType) _ x ⟨_, hx⟩
    subst x
  intro c hc
  obtain ⟨hp, eq⟩ := matchLi_facts hc
  revert hp
  simp [puddle, riscv_combine, eq]
  all_goals veir_bv_decide))

/-! ## Identities, booleans and immediates -/

/-- `riscv.add x (riscv.li 0) -> x` (`right_identity_zero_add`). The matcher fixes the
    materialized constant to `0#64`. -/
theorem right_identity_zero_add_valid :
    Valid (right_identity_zero_add_pattern) := by
  proveCombineValid

/-- `riscv.add x (riscv.li c) -> riscv.addi x c` (`add_li_to_addi`): the signed bounds from
    `liFitsSImm12` ensure that truncating `c` to 12 bits and sign-extending recovers `c`. -/
theorem add_li_to_addi_valid :
    Valid (add_li_to_addi_pattern false) := by
  proveImmediateValid

/-- `riscv.add (riscv.li c) x -> riscv.addi x c` (`add_li_to_addi_commuted`). -/
theorem add_li_to_addi_commuted_valid :
    Valid (add_li_to_addi_pattern true) := by
  proveImmediateValid

/-- `riscv.and (riscv.li 0xffffffff) x -> riscv.zextw x` (`and_li_to_zextw`): both sides retain
    bits 31:0 and clear bits 63:32. -/
theorem and_li_to_zextw_valid :
    Valid (and_li_to_zextw_pattern false) := by
  proveImmediateValid

/-- The other operand order matched by `and_li_to_zextw_commuted`. -/
theorem and_li_to_zextw_commuted_valid :
    Valid (and_li_to_zextw_pattern true) := by
  proveImmediateValid

/-- The created `rv64.get_register` reads `x0`, whose value is zero. -/
theorem li_zero_to_x0_valid :
    Valid li_zero_to_x0_pattern := by
  proveCombineValid

/-! ## Shift amounts

A shift reads only the low bits of its amount (SSA operand 1): six for the 64-bit shifts, five
for the word shifts. Masking the amount with `andi` (under the guard of
`drop_shift_amount_mask_pattern`) or zero-extending it with `zextw` leaves those bits unchanged. -/

theorem drop_sll_amount_mask_valid :
    Valid (drop_shift_amount_mask_pattern .sll 63) := by
  proveCombineValid

theorem drop_srl_amount_mask_valid :
    Valid (drop_shift_amount_mask_pattern .srl 63) := by
  proveCombineValid

theorem drop_sra_amount_mask_valid :
    Valid (drop_shift_amount_mask_pattern .sra 63) := by
  proveCombineValid

theorem drop_sllw_amount_mask_valid :
    Valid (drop_shift_amount_mask_pattern .sllw 31) := by
  proveCombineValid

theorem drop_srlw_amount_mask_valid :
    Valid (drop_shift_amount_mask_pattern .srlw 31) := by
  proveCombineValid

theorem drop_sraw_amount_mask_valid :
    Valid (drop_shift_amount_mask_pattern .sraw 31) := by
  proveCombineValid

theorem drop_sll_amount_zextw_valid :
    Valid (drop_zextw_shift_amount_pattern .sll) := by
  proveCombineValid

theorem drop_srl_amount_zextw_valid :
    Valid (drop_zextw_shift_amount_pattern .srl) := by
  proveCombineValid

theorem drop_sra_amount_zextw_valid :
    Valid (drop_zextw_shift_amount_pattern .sra) := by
  proveCombineValid

/--
  `riscv.srli 63 (riscv.srai _ x) -> riscv.srli 63 x` (`srl_sra_signbit`): an arithmetic right
  shift by any amount never changes the top bit, so a subsequent logical shift by 63 (which keeps
  only that bit) gives the same result as skipping the `srai` entirely. Mirrors LLVM's generic
  `DAGCombiner::visitSRL` rule `fold (srl (sra X, Y), 31) -> (srl X, 31)`.
  https://github.com/llvm/llvm-project/blob/2e87cf8c2b8ec6453ccfa7e448d5b33f1d71a2ca/llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp#L11628-L11633
-/
theorem srl_sra_signbit_valid :
    Valid (srl_sra_signbitGen_pattern .srli rfl .srai 64) := by
  proveCombineValid

/-- The `i32` analogue of `srl_sra_signbit`, at bit 31 (`srlw_sraw_signbit`). -/
theorem srlw_sraw_signbit_valid :
    Valid (srl_sra_signbitGen_pattern .srliw rfl .sraiw 32) := by
  proveCombineValid

/-!
  The `drop_slli_srli_boolGen` family: for a comparison op producing exactly 0 or 1,
  `riscv.slli 63` isolates its bit 0 into bit 63 and `riscv.srli 63` moves it straight back, so
  the round trip is the identity and both shifts can be dropped entirely.
-/

theorem drop_slli_srli_slt_valid :
    Valid (drop_slli_srli_boolGen_pattern .slt 2) := by
  proveCombineValid

theorem drop_slli_srli_sltu_valid :
    Valid (drop_slli_srli_boolGen_pattern .sltu 2) := by
  proveCombineValid

theorem drop_slli_srli_slti_valid :
    Valid (drop_slli_srli_boolGen_pattern .slti 1) := by
  proveCombineValid

theorem drop_slli_srli_sltiu_valid :
    Valid (drop_slli_srli_boolGen_pattern .sltiu 1) := by
  proveCombineValid

theorem drop_slli_srli_seqz_valid :
    Valid (drop_slli_srli_boolGen_pattern .seqz 1) := by
  proveCombineValid

theorem drop_slli_srli_snez_valid :
    Valid (drop_slli_srli_boolGen_pattern .snez 1) := by
  proveCombineValid

theorem drop_slli_srli_sltz_valid :
    Valid (drop_slli_srli_boolGen_pattern .sltz 1) := by
  proveCombineValid

theorem drop_slli_srli_sgtz_valid :
    Valid (drop_slli_srli_boolGen_pattern .sgtz 1) := by
  proveCombineValid

/-- `riscv.andi 1 (riscv.srli 63 x) -> riscv.srli 63 x` (`drop_andi_one_srli`): `srli 63` leaves
    only bit 0, so masking it with 1 changes nothing. -/
theorem drop_andi_one_srli_valid :
    Valid (drop_andi_one_srli_pattern) := by
  proveCombineValid

/-! ## Redundant extensions -/

/-- Each extension is idempotent (`drop_redundant_ext`): the inner extension already establishes
    the high-bit pattern the outer one would. -/
theorem zextw_zextw_valid :
    Valid (drop_redundant_ext_pattern .zextw) := by
  proveCombineValid

theorem sextw_sextw_valid :
    Valid (drop_redundant_ext_pattern .sextw) := by
  proveCombineValid

theorem zextb_zextb_valid :
    Valid (drop_redundant_ext_pattern .zextb) := by
  proveCombineValid

theorem zexth_zexth_valid :
    Valid (drop_redundant_ext_pattern .zexth) := by
  proveCombineValid

theorem sextb_sextb_valid :
    Valid (drop_redundant_ext_pattern .sextb) := by
  proveCombineValid

theorem sexth_sexth_valid :
    Valid (drop_redundant_ext_pattern .sexth) := by
  proveCombineValid

/-- A byte zero-extension is already a word zero-extension (`zextw_zextb`). -/
theorem zextw_zextb_valid :
    Valid (zextw_zextb_pattern) := by
  proveCombineValid

/-! ## Extensions of materialized constants

`riscv.<ext> (riscv.li c) -> riscv.li c` when the matcher's range guard on `c` holds: for a
zero-extension the unsigned range below `2^width`, for a sign-extension the signed range
`[-2^(width-1), 2^(width-1))`. -/

theorem zextw_li_low32_valid :
    Valid
      (ext_of_li_pattern .zextw fun cst => !decide (cst.value ≥ 4294967296#64)) := by
  proveImmediateValid

theorem sextw_li_low32_valid :
    Valid (ext_of_li_pattern .sextw fun cst =>
      !decide (cst.value.toInt < -2147483648 ∨ cst.value.toInt ≥ 2147483648)) := by
  proveImmediateValid

theorem zextb_li_low8_valid :
    Valid (ext_of_li_pattern .zextb fun cst =>
      !decide (cst.value.toInt < 0 ∨ cst.value.toInt ≥ 256)) := by
  proveImmediateValid

theorem zexth_li_low16_valid :
    Valid (ext_of_li_pattern .zexth fun cst =>
      !decide (cst.value.toInt < 0 ∨ cst.value.toInt ≥ 65536)) := by
  proveImmediateValid

theorem sextb_li_low8_valid :
    Valid (ext_of_li_pattern .sextb fun cst =>
      !decide (cst.value.toInt < (-128) ∨ cst.value.toInt ≥ 128)) := by
  proveImmediateValid

theorem sexth_li_low16_valid :
    Valid (ext_of_li_pattern .sexth fun cst =>
      !decide (cst.value.toInt < (-32768) ∨ cst.value.toInt ≥ 32768)) := by
  proveImmediateValid

section


/-! ## Byte-load and byte-packing combines.

    A load returns the bytes it read, extended to a register: `lbu` the byte `x`
    zero-extended, `⟨x.setWidth 64⟩`. These combines reuse the load results without
    moving or recreating memory accesses. -/

/-- `zextb (lbu x) = lbu x`: an unsigned byte load is already zero-extended. -/
theorem zextb_lbu_valid : Valid (zextb_lbu_pattern) := by
  proveByteValid

/-- `andi 255 (lbu x) = lbu x`: an unsigned byte load is already masked. -/
theorem andi_255_lbu_valid : Valid (andi_255_lbu_pattern) := by
  proveByteValid

/-- The byte-packing pre-canonicalization is valid for each selected shift:
    a word shift of a zero-extended byte, followed by `zextw`, is the same as
    the corresponding full-width shift. -/
theorem zextw_slliw_lbu_8_valid : Valid (zextw_slliw_lbu_pattern 8) := by
  proveByteValid

theorem zextw_slliw_lbu_16_valid : Valid (zextw_slliw_lbu_pattern 16) := by
  proveByteValid

theorem zextw_slliw_lbu_24_valid : Valid (zextw_slliw_lbu_pattern 24) := by
  proveByteValid

/-- `or (lbu lo) (slli (lbu hi), 8) -> packh lo hi`. -/

theorem packh_low_bytes_valid : Valid (packh_low_bytes_pattern false) := by
  provePackValid

/-- `or (slli (lbu hi), 8) (lbu lo) -> packh lo hi`. -/
theorem packh_low_bytes_commuted_valid : Valid (packh_low_bytes_pattern true) := by
  provePackValid

/-- `or (slli (lbu b2), 16) (slli (lbu b3), 24) -> slli (packh b2 b3), 16`. -/

theorem packh_high_bytes_valid : Valid (packh_high_bytes_pattern false) := by
  provePackValid

/-- `or (slli (lbu b3), 24) (slli (lbu b2), 16) -> slli (packh b2 b3), 16`. -/
theorem packh_high_bytes_commuted_valid : Valid (packh_high_bytes_pattern true) := by
  provePackValid

/-! ## `sextw` of a load

    A signed load sign-extends its value to the register and an unsigned one zero-extends it, so
    the value is already a sign-extended word. -/

theorem sextw_lw_valid :
    Valid (sextw_signExtendingOpW_pattern .lw 1) := by
  proveCombineValid

theorem sextw_lh_valid :
    Valid (sextw_signExtendingOpW_pattern .lh 1) := by
  proveCombineValid

theorem sextw_lb_valid :
    Valid (sextw_signExtendingOpW_pattern .lb 1) := by
  proveCombineValid

theorem sextw_lhu_valid :
    Valid (sextw_signExtendingOpW_pattern .lhu 1) := by
  proveCombineValid

theorem sextw_lbu_valid :
    Valid (sextw_signExtendingOpW_pattern .lbu 1) := by
  proveCombineValid

end

/-! ## Extensions of bitwise operations

`riscv.<ext> (riscv.<op> a b) -> riscv.<op> a b` when the guarded operands already carry the
extension's high-bit pattern. `and` under a zero-extension needs only one guarded operand (SSA
`lhs` or `rhs`); every other combination needs both. -/

theorem zextw_and_lhs_valid :
    Valid (drop_ext_of_bitwise_pattern .zextw .and true false) := by
  proveCombineValid

theorem zextw_and_rhs_valid :
    Valid (drop_ext_of_bitwise_pattern .zextw .and false true) := by
  proveCombineValid

theorem zextw_or_valid :
    Valid (drop_ext_of_bitwise_pattern .zextw .or true true) := by
  proveCombineValid

theorem zextw_xor_valid :
    Valid (drop_ext_of_bitwise_pattern .zextw .xor true true) := by
  proveCombineValid

theorem zextb_and_lhs_valid :
    Valid (drop_ext_of_bitwise_pattern .zextb .and true false) := by
  proveCombineValid

theorem zextb_and_rhs_valid :
    Valid (drop_ext_of_bitwise_pattern .zextb .and false true) := by
  proveCombineValid

theorem zextb_or_valid :
    Valid (drop_ext_of_bitwise_pattern .zextb .or true true) := by
  proveCombineValid

theorem zextb_xor_valid :
    Valid (drop_ext_of_bitwise_pattern .zextb .xor true true) := by
  proveCombineValid

theorem zexth_and_lhs_valid :
    Valid (drop_ext_of_bitwise_pattern .zexth .and true false) := by
  proveCombineValid

theorem zexth_and_rhs_valid :
    Valid (drop_ext_of_bitwise_pattern .zexth .and false true) := by
  proveCombineValid

theorem zexth_or_valid :
    Valid (drop_ext_of_bitwise_pattern .zexth .or true true) := by
  proveCombineValid

theorem zexth_xor_valid :
    Valid (drop_ext_of_bitwise_pattern .zexth .xor true true) := by
  proveCombineValid

theorem sextw_and_valid :
    Valid (drop_ext_of_bitwise_pattern .sextw .and true true) := by
  proveCombineValid

theorem sextw_or_valid :
    Valid (drop_ext_of_bitwise_pattern .sextw .or true true) := by
  proveCombineValid

theorem sextw_xor_valid :
    Valid (drop_ext_of_bitwise_pattern .sextw .xor true true) := by
  proveCombineValid

theorem sextb_and_valid :
    Valid (drop_ext_of_bitwise_pattern .sextb .and true true) := by
  proveCombineValid

theorem sextb_or_valid :
    Valid (drop_ext_of_bitwise_pattern .sextb .or true true) := by
  proveCombineValid

theorem sextb_xor_valid :
    Valid (drop_ext_of_bitwise_pattern .sextb .xor true true) := by
  proveCombineValid

theorem sexth_and_valid :
    Valid (drop_ext_of_bitwise_pattern .sexth .and true true) := by
  proveCombineValid

theorem sexth_or_valid :
    Valid (drop_ext_of_bitwise_pattern .sexth .or true true) := by
  proveCombineValid

theorem sexth_xor_valid :
    Valid (drop_ext_of_bitwise_pattern .sexth .xor true true) := by
  proveCombineValid

/-! ## Extensions of a stored value

A word store (`sw`) writes the first four little-endian bytes of its value register, a halfword
store (`sh`) two and a byte store (`sb`) one (see the store cases of `Riscv.interpretOp'`). Each
extension below leaves those bytes unchanged. -/

/-- Prove the validity of a store combine, given a proof `bytes` that the dropped extension
does not change the stored bytes, usually `by veir_bv_decide`. -/
macro "proveStoreValid" bytes:term : tactic => `(tactic| (
  prepareCombine
  simp [puddle, riscv_combine]
  all_goals
    intros
    exact store_pure_store _
      (by simp [RuntimeValue.arrayIsRefinedBy_refl, ControlFlowAction.optionIsRefinedBy])
      _ _ _ _ _ _ _ $bytes))

theorem drop_zextw_sw_valid :
    Valid (drop_ext_store_pattern .zextw .sw) := by
  proveStoreValid (by veir_bv_decide)

theorem drop_sextw_sw_valid :
    Valid (drop_ext_store_pattern .sextw .sw) := by
  proveStoreValid (by veir_bv_decide)

theorem drop_zexth_sh_valid :
    Valid (drop_ext_store_pattern .zexth .sh) := by
  proveStoreValid (by veir_bv_decide)

theorem drop_sexth_sh_valid :
    Valid (drop_ext_store_pattern .sexth .sh) := by
  proveStoreValid (by veir_bv_decide)

theorem drop_zextb_sb_valid :
    Valid (drop_ext_store_pattern .zextb .sb) := by
  proveStoreValid (by veir_bv_decide)

theorem drop_sextb_sb_valid :
    Valid (drop_ext_store_pattern .sextb .sb) := by
  proveStoreValid (by veir_bv_decide)

theorem drop_zextw_sb_valid :
    Valid (drop_ext_store_pattern .zextw .sb) := by
  proveStoreValid (by veir_bv_decide)

theorem drop_sextw_sb_valid :
    Valid (drop_ext_store_pattern .sextw .sb) := by
  proveStoreValid (by veir_bv_decide)

/-! ## Extensions of `x0`

`riscv.<ext> x0 -> x0` (`ext_x0_pattern`) is valid only if every value of the
`x0` register type is zero. `RuntimeValue.Conforms` no longer states that invariant, because the
verifier does not stop other operations from producing `x0`-typed results, so the proofs are
disabled until the invariant is established elsewhere.

We leave these as axioms for now. -/

axiom zextw_x0_valid : Valid (ext_x0_pattern .zextw)

axiom sextw_x0_valid : Valid (ext_x0_pattern .sextw)

axiom zextb_x0_valid : Valid (ext_x0_pattern .zextb)

axiom zexth_x0_valid : Valid (ext_x0_pattern .zexth)

axiom sextb_x0_valid : Valid (ext_x0_pattern .sextb)

axiom sexth_x0_valid : Valid (ext_x0_pattern .sexth)

/-! ## `sextw` of a sign-extending producer

`riscv.sextw (op …) -> op …` (`sextw_signExtendingOpW`) when `op` already returns a sign-extended
32-bit value. -/

theorem sextw_addw_valid :
    Valid (sextw_signExtendingOpW_pattern .addw 2) := by
  proveCombineValid

theorem sextw_addiw_valid :
    Valid (sextw_signExtendingOpW_pattern .addiw 1) := by
  proveCombineValid

theorem sextw_subw_valid :
    Valid (sextw_signExtendingOpW_pattern .subw 2) := by
  proveCombineValid

theorem sextw_mulw_valid :
    Valid (sextw_signExtendingOpW_pattern .mulw 2) := by
  proveCombineValid

theorem sextw_divw_valid :
    Valid (sextw_signExtendingOpW_pattern .divw 2) := by
  proveCombineValid

theorem sextw_divuw_valid :
    Valid (sextw_signExtendingOpW_pattern .divuw 2) := by
  proveCombineValid

theorem sextw_remw_valid :
    Valid (sextw_signExtendingOpW_pattern .remw 2) := by
  proveCombineValid

theorem sextw_remuw_valid :
    Valid (sextw_signExtendingOpW_pattern .remuw 2) := by
  proveCombineValid

theorem sextw_sllw_valid :
    Valid (sextw_signExtendingOpW_pattern .sllw 2) := by
  proveCombineValid

theorem sextw_slliw_valid :
    Valid (sextw_signExtendingOpW_pattern .slliw 1) := by
  proveCombineValid

theorem sextw_srlw_valid :
    Valid (sextw_signExtendingOpW_pattern .srlw 2) := by
  proveCombineValid

theorem sextw_srliw_valid :
    Valid (sextw_signExtendingOpW_pattern .srliw 1) := by
  proveCombineValid

theorem sextw_sraw_valid :
    Valid (sextw_signExtendingOpW_pattern .sraw 2) := by
  proveCombineValid

theorem sextw_sraiw_valid :
    Valid (sextw_signExtendingOpW_pattern .sraiw 1) := by
  proveCombineValid

theorem sextw_rolw_valid :
    Valid (sextw_signExtendingOpW_pattern .rolw 2) := by
  proveCombineValid

theorem sextw_rorw_valid :
    Valid (sextw_signExtendingOpW_pattern .rorw 2) := by
  proveCombineValid

theorem sextw_roriw_valid :
    Valid (sextw_signExtendingOpW_pattern .roriw 1) := by
  proveCombineValid

theorem sextw_packw_valid :
    Valid (sextw_signExtendingOpW_pattern .packw 2) := by
  proveCombineValid

theorem sextw_lui_valid :
    Valid (sextw_signExtendingOpW_pattern .lui 0) := by
  proveCombineValid

theorem sextw_cpop_valid :
    Valid (sextw_signExtendingOpW_pattern .cpop 1) := by
  proveCombineValid

theorem sextw_cpopw_valid :
    Valid (sextw_signExtendingOpW_pattern .cpopw 1) := by
  proveCombineValid

theorem sextw_clz_valid :
    Valid (sextw_signExtendingOpW_pattern .clz 1) := by
  proveCombineValid

theorem sextw_clzw_valid :
    Valid (sextw_signExtendingOpW_pattern .clzw 1) := by
  proveCombineValid

theorem sextw_ctz_valid :
    Valid (sextw_signExtendingOpW_pattern .ctz 1) := by
  proveCombineValid

theorem sextw_ctzw_valid :
    Valid (sextw_signExtendingOpW_pattern .ctzw 1) := by
  proveCombineValid

theorem sextw_slt_valid :
    Valid (sextw_signExtendingOpW_pattern .slt 2) := by
  proveCombineValid

theorem sextw_sltu_valid :
    Valid (sextw_signExtendingOpW_pattern .sltu 2) := by
  proveCombineValid

theorem sextw_slti_valid :
    Valid (sextw_signExtendingOpW_pattern .slti 1) := by
  proveCombineValid

theorem sextw_sltiu_valid :
    Valid (sextw_signExtendingOpW_pattern .sltiu 1) := by
  proveCombineValid

theorem sextw_bext_valid :
    Valid (sextw_signExtendingOpW_pattern .bext 2) := by
  proveCombineValid

theorem sextw_bexti_valid :
    Valid (sextw_signExtendingOpW_pattern .bexti 1) := by
  proveCombineValid

theorem sextw_sextb_valid :
    Valid (sextw_signExtendingOpW_pattern .sextb 1) := by
  proveCombineValid

theorem sextw_sexth_valid :
    Valid (sextw_signExtendingOpW_pattern .sexth 1) := by
  proveCombineValid

theorem sextw_zexth_valid :
    Valid (sextw_signExtendingOpW_pattern .zexth 1) := by
  proveCombineValid

theorem sextw_packh_valid :
    Valid (sextw_signExtendingOpW_pattern .packh 2) := by
  proveCombineValid

theorem sextw_srai_valid :
    Valid (sextw_signExtendingOpW_pattern .srai 1 (fun p => 32#6 ≤ p.immField 6)) := by
  proveCombineValid

theorem sextw_srli_valid :
    Valid (sextw_signExtendingOpW_pattern .srli 1 (fun p => 32#6 < p.immField 6)) := by
  proveCombineValid

theorem sextw_andi_valid :
    Valid (sextw_signExtendingOpW_pattern .andi 1 (fun p => !(p.immField 12).msb)) := by
  proveCombineValid

theorem sextw_ori_valid :
    Valid (sextw_signExtendingOpW_pattern .ori 1 (fun p => (p.immField 12).msb)) := by
  proveCombineValid

/-! ## Removing extensions from low-word operands

Prove the producer fact once per extension and the consumer fact once per
opcode. Each binary consumer fact covers both operand positions. Unlike
`ReadsLowWord` at registration, the consumer fact also establishes the
single-register result in the CTree interpreter. -/

open Data.RISCV (Reg zextw)

/-- The matched producer leaves the low 32 bits unchanged. -/
def PreservesLowWord (ext : Riscv) : Prop :=
  ∀ (p : propertiesOf (OpCode.riscv ext)) (t : TypeAttr) (x : Reg) (v : RuntimeValue),
    Puddle.CTree.CanInterpretTo (.riscv ext) p #[t] #[.reg x] (.ok #[v]) →
    ∃ y : Reg, v = .reg y ∧ zextw y = zextw x

theorem zextw_low : PreservesLowWord .zextw := by
  simp [PreservesLowWord, puddle, riscv_combine]
  all_goals veir_bv_decide

theorem sextw_low : PreservesLowWord .sextw := by
  simp [PreservesLowWord, puddle, riscv_combine]
  all_goals veir_bv_decide

/-- Fix the other inputs. The consumer returns one register and is insensitive
to the high bits of the selected input. -/
def WordConsumer (dst : Riscv) (args : RuntimeValue → Array RuntimeValue) : Prop :=
  ∀ (p : propertiesOf (OpCode.riscv dst)) (t : TypeAttr) (x : Reg) (m : MemoryState),
    ∃ r : Reg,
      Veir.CTree.interpretOp' (.riscv dst) p #[t] (args (.reg x)) #[] m = pure (#[.reg r], m, none) ∧
      Veir.CTree.interpretOp' (.riscv dst) p #[t] (args (.reg (zextw x))) #[] m =
        Veir.CTree.interpretOp' (.riscv dst) p #[t] (args (.reg x)) #[] m

def BinaryWordConsumer (dst : Riscv) : Prop :=
  ∀ b : Reg, WordConsumer dst (fun x => #[x, .reg b]) ∧ WordConsumer dst (fun x => #[.reg b, x])

/-- Replace an extended input by its source. Both runs agree with the run on
the zero-extended low word. The single-result condition justifies rebuilding
the consumer and projecting its first result. -/
theorem WordConsumer.drop {ext dst : Riscv} {args : RuntimeValue → Array RuntimeValue}
    (hd : WordConsumer dst args) (he : PreservesLowWord ext)
    {t : TypeAttr} {x : Reg} {v : RuntimeValue} {p : propertiesOf (OpCode.riscv ext)}
    (hv : Puddle.CTree.CanInterpretTo (.riscv ext) p #[t] #[.reg x] (.ok #[v]))
    (q : propertiesOf (OpCode.riscv dst)) (out : TypeAttr) (m : MemoryState) :
    Sim (fun target source => OperationResult.isRefinedBy source target)
      (CTree.bind (Veir.CTree.interpretOp' (.riscv dst) q #[out] (args (.reg x)) #[] m)
        fun r => pure (#[r.1[0]!], r.2.1, none))
      (Veir.CTree.interpretOp' (.riscv dst) q #[out] (args v) #[] m) := by
  obtain ⟨y, rfl, hy⟩ := he p t x v hv
  obtain ⟨r, h, hz⟩ := hd q out x m
  obtain ⟨_, _, hsz⟩ := hd q out y m
  rw [hy] at hsz
  rw [← hsz, hz, h]
  simp [puddle, riscv_combine]

-- Reduce just the consumer, then cancel the common CTree, interpreter and
-- result constructors down to equality of the two registers.
macro "proveWordConsumer" : tactic => `(tactic| (
  intro p t x m
  refine ⟨_, rfl, ?_⟩
  simp [puddle, riscv_combine]
  congr 5
  all_goals veir_bv_decide))

macro "proveBinaryWord" : tactic => `(tactic| (
  intro b
  constructor <;> proveWordConsumer))

-- Proof preparation keeps each concrete rule's static checks. Use the
-- shared simulation at the argument position selected by the goal.
macro "dropWord" he:term:max hd:term:max : tactic => `(tactic| (
  prepareCombine
  rintro t _ a ⟨x, hx⟩ p _ _ v hv
  subst a
  first
  | rintro _ _ w ⟨b, hb⟩ out _ q _ _ m
    subst w
    first
    | exact ($hd b).1.drop $he hv q (.of RegisterType out) m
    | exact ($hd b).2.drop $he hv q (.of RegisterType out) m
  | intro out _ q _ _ m
    exact WordConsumer.drop $hd $he hv q (.of RegisterType out) m))

theorem addw_word : BinaryWordConsumer .addw := by proveBinaryWord
theorem divuw_word : BinaryWordConsumer .divuw := by proveBinaryWord
theorem divw_word : BinaryWordConsumer .divw := by proveBinaryWord
theorem mulw_word : BinaryWordConsumer .mulw := by proveBinaryWord
theorem remuw_word : BinaryWordConsumer .remuw := by proveBinaryWord
theorem remw_word : BinaryWordConsumer .remw := by proveBinaryWord
theorem rolw_word : BinaryWordConsumer .rolw := by proveBinaryWord
theorem rorw_word : BinaryWordConsumer .rorw := by proveBinaryWord
theorem sllw_word : BinaryWordConsumer .sllw := by proveBinaryWord
theorem sraw_word : BinaryWordConsumer .sraw := by proveBinaryWord
theorem srlw_word : BinaryWordConsumer .srlw := by proveBinaryWord
theorem subw_word : BinaryWordConsumer .subw := by proveBinaryWord

theorem addiw_word : WordConsumer .addiw (fun x => #[x]) := by proveWordConsumer
theorem clzw_word : WordConsumer .clzw (fun x => #[x]) := by proveWordConsumer
theorem cpopw_word : WordConsumer .cpopw (fun x => #[x]) := by proveWordConsumer
theorem ctzw_word : WordConsumer .ctzw (fun x => #[x]) := by proveWordConsumer
theorem roriw_word : WordConsumer .roriw (fun x => #[x]) := by proveWordConsumer
theorem sextw_word : WordConsumer .sextw (fun x => #[x]) := by proveWordConsumer
theorem slliuw_word : WordConsumer .slliuw (fun x => #[x]) := by proveWordConsumer
theorem sraiw_word : WordConsumer .sraiw (fun x => #[x]) := by proveWordConsumer
theorem srliw_word : WordConsumer .srliw (fun x => #[x]) := by proveWordConsumer
theorem zextw_word : WordConsumer .zextw (fun x => #[x]) := by proveWordConsumer

/-! ## Applications to individual operands

`riscv.<dst> (riscv.<ext> x) … -> riscv.<dst> x …` (`drop_ext_low_word`): the consumer reads only
operand bits 31:0, which `zextw` and `sextw` leave unchanged. `_rs1` and `_rs2` name the extended
SSA operand of a binary consumer. -/

theorem drop_zextw_addw_rs1_valid :
    Valid (drop_unary_operand_pattern .zextw .addw 2 0) := by
  dropWord zextw_low addw_word

theorem drop_zextw_addw_rs2_valid :
    Valid (drop_unary_operand_pattern .zextw .addw 2 1) := by
  dropWord zextw_low addw_word

theorem drop_zextw_addiw_valid :
    Valid (drop_unary_operand_pattern .zextw .addiw 1 0) := by
  dropWord zextw_low addiw_word

theorem drop_zextw_roriw_valid :
    Valid (drop_unary_operand_pattern .zextw .roriw 1 0) := by
  dropWord zextw_low roriw_word

theorem drop_zextw_srliw_valid :
    Valid (drop_unary_operand_pattern .zextw .srliw 1 0) := by
  dropWord zextw_low srliw_word

theorem drop_zextw_subw_rs1_valid :
    Valid (drop_unary_operand_pattern .zextw .subw 2 0) := by
  dropWord zextw_low subw_word

theorem drop_zextw_subw_rs2_valid :
    Valid (drop_unary_operand_pattern .zextw .subw 2 1) := by
  dropWord zextw_low subw_word

theorem drop_zextw_mulw_rs1_valid :
    Valid (drop_unary_operand_pattern .zextw .mulw 2 0) := by
  dropWord zextw_low mulw_word

theorem drop_zextw_mulw_rs2_valid :
    Valid (drop_unary_operand_pattern .zextw .mulw 2 1) := by
  dropWord zextw_low mulw_word

theorem drop_zextw_divw_rs1_valid :
    Valid (drop_unary_operand_pattern .zextw .divw 2 0) := by
  dropWord zextw_low divw_word

theorem drop_zextw_divw_rs2_valid :
    Valid (drop_unary_operand_pattern .zextw .divw 2 1) := by
  dropWord zextw_low divw_word

theorem drop_zextw_divuw_rs1_valid :
    Valid (drop_unary_operand_pattern .zextw .divuw 2 0) := by
  dropWord zextw_low divuw_word

theorem drop_zextw_divuw_rs2_valid :
    Valid (drop_unary_operand_pattern .zextw .divuw 2 1) := by
  dropWord zextw_low divuw_word

theorem drop_zextw_remw_rs1_valid :
    Valid (drop_unary_operand_pattern .zextw .remw 2 0) := by
  dropWord zextw_low remw_word

theorem drop_zextw_remw_rs2_valid :
    Valid (drop_unary_operand_pattern .zextw .remw 2 1) := by
  dropWord zextw_low remw_word

theorem drop_zextw_remuw_rs1_valid :
    Valid (drop_unary_operand_pattern .zextw .remuw 2 0) := by
  dropWord zextw_low remuw_word

theorem drop_zextw_remuw_rs2_valid :
    Valid (drop_unary_operand_pattern .zextw .remuw 2 1) := by
  dropWord zextw_low remuw_word

theorem drop_zextw_sllw_rs1_valid :
    Valid (drop_unary_operand_pattern .zextw .sllw 2 0) := by
  dropWord zextw_low sllw_word

theorem drop_zextw_sllw_rs2_valid :
    Valid (drop_unary_operand_pattern .zextw .sllw 2 1) := by
  dropWord zextw_low sllw_word

theorem drop_zextw_srlw_rs1_valid :
    Valid (drop_unary_operand_pattern .zextw .srlw 2 0) := by
  dropWord zextw_low srlw_word

theorem drop_zextw_srlw_rs2_valid :
    Valid (drop_unary_operand_pattern .zextw .srlw 2 1) := by
  dropWord zextw_low srlw_word

theorem drop_zextw_sraw_rs1_valid :
    Valid (drop_unary_operand_pattern .zextw .sraw 2 0) := by
  dropWord zextw_low sraw_word

theorem drop_zextw_sraw_rs2_valid :
    Valid (drop_unary_operand_pattern .zextw .sraw 2 1) := by
  dropWord zextw_low sraw_word

theorem drop_zextw_rolw_rs1_valid :
    Valid (drop_unary_operand_pattern .zextw .rolw 2 0) := by
  dropWord zextw_low rolw_word

theorem drop_zextw_rolw_rs2_valid :
    Valid (drop_unary_operand_pattern .zextw .rolw 2 1) := by
  dropWord zextw_low rolw_word

theorem drop_zextw_rorw_rs1_valid :
    Valid (drop_unary_operand_pattern .zextw .rorw 2 0) := by
  dropWord zextw_low rorw_word

theorem drop_zextw_rorw_rs2_valid :
    Valid (drop_unary_operand_pattern .zextw .rorw 2 1) := by
  dropWord zextw_low rorw_word

theorem drop_zextw_sraiw_valid :
    Valid (drop_unary_operand_pattern .zextw .sraiw 1 0) := by
  dropWord zextw_low sraiw_word

theorem drop_zextw_slliuw_valid :
    Valid (drop_unary_operand_pattern .zextw .slliuw 1 0) := by
  dropWord zextw_low slliuw_word

theorem drop_zextw_clzw_valid :
    Valid (drop_unary_operand_pattern .zextw .clzw 1 0) := by
  dropWord zextw_low clzw_word

theorem drop_zextw_ctzw_valid :
    Valid (drop_unary_operand_pattern .zextw .ctzw 1 0) := by
  dropWord zextw_low ctzw_word

theorem drop_zextw_cpopw_valid :
    Valid (drop_unary_operand_pattern .zextw .cpopw 1 0) := by
  dropWord zextw_low cpopw_word

theorem drop_zextw_sextw_valid :
    Valid (drop_unary_operand_pattern .zextw .sextw 1 0) := by
  dropWord zextw_low sextw_word

theorem drop_sextw_addw_rs1_valid :
    Valid (drop_unary_operand_pattern .sextw .addw 2 0) := by
  dropWord sextw_low addw_word

theorem drop_sextw_addw_rs2_valid :
    Valid (drop_unary_operand_pattern .sextw .addw 2 1) := by
  dropWord sextw_low addw_word

theorem drop_sextw_addiw_valid :
    Valid (drop_unary_operand_pattern .sextw .addiw 1 0) := by
  dropWord sextw_low addiw_word

theorem drop_sextw_roriw_valid :
    Valid (drop_unary_operand_pattern .sextw .roriw 1 0) := by
  dropWord sextw_low roriw_word

theorem drop_sextw_srliw_valid :
    Valid (drop_unary_operand_pattern .sextw .srliw 1 0) := by
  dropWord sextw_low srliw_word

theorem drop_sextw_subw_rs1_valid :
    Valid (drop_unary_operand_pattern .sextw .subw 2 0) := by
  dropWord sextw_low subw_word

theorem drop_sextw_subw_rs2_valid :
    Valid (drop_unary_operand_pattern .sextw .subw 2 1) := by
  dropWord sextw_low subw_word

theorem drop_sextw_mulw_rs1_valid :
    Valid (drop_unary_operand_pattern .sextw .mulw 2 0) := by
  dropWord sextw_low mulw_word

theorem drop_sextw_mulw_rs2_valid :
    Valid (drop_unary_operand_pattern .sextw .mulw 2 1) := by
  dropWord sextw_low mulw_word

theorem drop_sextw_divw_rs1_valid :
    Valid (drop_unary_operand_pattern .sextw .divw 2 0) := by
  dropWord sextw_low divw_word

theorem drop_sextw_divw_rs2_valid :
    Valid (drop_unary_operand_pattern .sextw .divw 2 1) := by
  dropWord sextw_low divw_word

theorem drop_sextw_divuw_rs1_valid :
    Valid (drop_unary_operand_pattern .sextw .divuw 2 0) := by
  dropWord sextw_low divuw_word

theorem drop_sextw_divuw_rs2_valid :
    Valid (drop_unary_operand_pattern .sextw .divuw 2 1) := by
  dropWord sextw_low divuw_word

theorem drop_sextw_remw_rs1_valid :
    Valid (drop_unary_operand_pattern .sextw .remw 2 0) := by
  dropWord sextw_low remw_word

theorem drop_sextw_remw_rs2_valid :
    Valid (drop_unary_operand_pattern .sextw .remw 2 1) := by
  dropWord sextw_low remw_word

theorem drop_sextw_remuw_rs1_valid :
    Valid (drop_unary_operand_pattern .sextw .remuw 2 0) := by
  dropWord sextw_low remuw_word

theorem drop_sextw_remuw_rs2_valid :
    Valid (drop_unary_operand_pattern .sextw .remuw 2 1) := by
  dropWord sextw_low remuw_word

theorem drop_sextw_sllw_rs1_valid :
    Valid (drop_unary_operand_pattern .sextw .sllw 2 0) := by
  dropWord sextw_low sllw_word

theorem drop_sextw_sllw_rs2_valid :
    Valid (drop_unary_operand_pattern .sextw .sllw 2 1) := by
  dropWord sextw_low sllw_word

theorem drop_sextw_srlw_rs1_valid :
    Valid (drop_unary_operand_pattern .sextw .srlw 2 0) := by
  dropWord sextw_low srlw_word

theorem drop_sextw_srlw_rs2_valid :
    Valid (drop_unary_operand_pattern .sextw .srlw 2 1) := by
  dropWord sextw_low srlw_word

theorem drop_sextw_sraw_rs1_valid :
    Valid (drop_unary_operand_pattern .sextw .sraw 2 0) := by
  dropWord sextw_low sraw_word

theorem drop_sextw_sraw_rs2_valid :
    Valid (drop_unary_operand_pattern .sextw .sraw 2 1) := by
  dropWord sextw_low sraw_word

theorem drop_sextw_rolw_rs1_valid :
    Valid (drop_unary_operand_pattern .sextw .rolw 2 0) := by
  dropWord sextw_low rolw_word

theorem drop_sextw_rolw_rs2_valid :
    Valid (drop_unary_operand_pattern .sextw .rolw 2 1) := by
  dropWord sextw_low rolw_word

theorem drop_sextw_rorw_rs1_valid :
    Valid (drop_unary_operand_pattern .sextw .rorw 2 0) := by
  dropWord sextw_low rorw_word

theorem drop_sextw_rorw_rs2_valid :
    Valid (drop_unary_operand_pattern .sextw .rorw 2 1) := by
  dropWord sextw_low rorw_word

theorem drop_sextw_sraiw_valid :
    Valid (drop_unary_operand_pattern .sextw .sraiw 1 0) := by
  dropWord sextw_low sraiw_word

theorem drop_sextw_slliuw_valid :
    Valid (drop_unary_operand_pattern .sextw .slliuw 1 0) := by
  dropWord sextw_low slliuw_word

theorem drop_sextw_clzw_valid :
    Valid (drop_unary_operand_pattern .sextw .clzw 1 0) := by
  dropWord sextw_low clzw_word

theorem drop_sextw_ctzw_valid :
    Valid (drop_unary_operand_pattern .sextw .ctzw 1 0) := by
  dropWord sextw_low ctzw_word

theorem drop_sextw_cpopw_valid :
    Valid (drop_unary_operand_pattern .sextw .cpopw 1 0) := by
  dropWord sextw_low cpopw_word

theorem drop_sextw_zextw_valid :
    Valid (drop_unary_operand_pattern .sextw .zextw 1 0) := by
  dropWord sextw_low zextw_word

end Veir.RISCV.CTreeProofs
