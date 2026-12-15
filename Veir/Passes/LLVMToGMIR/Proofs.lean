module

import all Veir.Passes.LLVMToGMIR
import Veir.Passes.LLVMToGMIR.Simp
import all Veir.Passes.GlobalISel.MachineIRBuilder
import all Veir.GlobalOpInfo
import all Veir.Interpreter.CTreeInterpreter
import all Veir.Dialects.GMIR.OpInfo
import all Veir.Dialects.GMIR.Interpreter
import all Veir.Dialects.LLVM.Interpreter
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.Pointer.Basic
import all Veir.Interpreter.Memory
import all Veir.Dialects.Builtin.Interpreter
import all Veir.Passes.CastsReconciliation.Reconciliation
import Veir.Data.LLVM.Int.Lemmas
import Veir.Data.LLVM.Byte.Lemmas
import Veir.Interpreter.MemoryLemmas
import Veir.PatternRewriter.Puddle.CTreeValidityTactics

open Veir.Data.GMIR

/-!
# Correctness of the LLVM to gMIR translation

A `Puddle.CTree.Pattern.Valid` theorem for each Puddle pattern of `llvm-to-gmir`, stated on the
pattern the pass compiles. The other steps of the pass (switches, branches, overflow intrinsics,
aggregates, GEP indices) are not Puddle patterns and are not covered here.

Most proofs are one call to a single tactic, `proveToGMIRValid`:
1. the pattern unfolds by `simp only [llvm_to_gmir_pattern]`,
2. `simpPuddleValid` discharges the structural obligations,
3. `simp [puddle, llvm_to_gmir]` unfolds the semantics, and turns the matched types and values
   into integers and pointers at symbolic widths,
4. `grind` splits the width checks of the interpreters and closes the goal with the local lemmas.
-/

namespace Veir.LLVMToGMIR.CTreeProofs

open Puddle
open Puddle.CTree
open _root_.CTree

attribute [local puddle]
  OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp' CTree.CanInterpretTo
  GMIR.interpretOp' GMIR.interpretOpCTree Llvm.interpretOp' Llvm.interpretOpCTree
  Builtin.interpretOpCTree Builtin.interpretUnrealizedConversionCastCTree

attribute [local simp] GMIR.isTerminator GMIR.getEffects Llvm.isTerminator Llvm.getEffects
  Builtin.getEffects CTree.Sim.bind_map_byteToIntCTree_iff CTree.Sim.pure_map_byteToIntCTree_iff
  TypeAttr.intOfByte?_of isIntToByteRoundTrip_iff

/- The patterns of the pass, tagged here so that the pass itself is unchanged. -/
attribute [local llvm_to_gmir_pattern] createConstant createConstantWith reconcilePairingCast
  lowerBinop lowerUnop lowerThreeWayCmp lowerFunnelShift lowerSelect lowerIntegerCast
  lowerLoad_pattern lowerIntegerConstant lowerZero lowerPoison lowerUndef lowerAddressof
  lowerIntegerFreeze lowerPtrToInt lowerIntToPtr lowerBytePoison

attribute [local llvm_to_gmir]
  Attribute.of_def IsAttr.inject LLT.forall_isSome_ofType?_iff
  Data.LLVM.Int.isRefinedBy_refl Data.LLVM.Int.poison_isRefinedBy Data.LLVM.Int.mlir_poison
  RuntimeValue.int_isRefinedBy_int
  selectNonzero_one
  Data.LLVM.Int.shl_shiftAmount Data.LLVM.Int.lshr_shiftAmount Data.LLVM.Int.ashr_shiftAmount
  Data.LLVM.Int.sshlSat_shiftAmount Data.LLVM.Int.ushlSat_shiftAmount
  Data.LLVM.Int.fshl_funnelShiftAmount Data.LLVM.Int.fshr_funnelShiftAmount
  Data.LLVM.Int.isRefinedBy_resizeCount
  Data.LLVM.Int.abs_isRefinedBy_abs_false

attribute [local grind =] RuntimeValue.int_isRefinedBy_int

attribute [local grind inj] IsTypeAttr.of_injective

attribute [local grind .]
  Data.LLVM.Int.shl_shiftAmount Data.LLVM.Int.lshr_shiftAmount Data.LLVM.Int.ashr_shiftAmount
  Data.LLVM.Int.sshlSat_shiftAmount Data.LLVM.Int.ushlSat_shiftAmount
  Data.LLVM.Int.fshl_funnelShiftAmount Data.LLVM.Int.fshr_funnelShiftAmount
  Data.LLVM.Int.isRefinedBy_resizeCount
  Data.LLVM.Int.abs_isRefinedBy_abs_false

attribute [local grind →]
  TypeAttr.of_integerType_ne_of_llvmPointerType
  IsFromVerifiedOp.llvm_icmp_resultType
  IsFromVerifiedOp.llvm_intr__ctlz_operandType_eq_resultType
  IsFromVerifiedOp.llvm_intr__cttz_operandType_eq_resultType
  IsFromVerifiedOp.llvm_intr__ctpop_operandType_eq_resultType

macro "simpToGMIRValid" : tactic => `(tactic| (
  simp only [llvm_to_gmir_pattern]
  simpPuddleValid
  simp [puddle, llvm_to_gmir, -Attribute.integerType_eq_of, -Attribute.llvmPointerType_eq_of,
    -Attribute.byteType_eq_of, -Attribute.registerType_eq_of]))

macro "proveToGMIRValid" : tactic => `(tactic| (
  simpToGMIRValid
  all_goals grind))

/-! ## Integers and pointers -/

theorem add_valid : Puddle.CTree.Pattern.Valid (lowerBinop .add .g_add) := by
  proveToGMIRValid

theorem sub_valid : Puddle.CTree.Pattern.Valid (lowerBinop .sub .g_sub) := by
  proveToGMIRValid

theorem icmp_valid : Puddle.CTree.Pattern.Valid (lowerBinop .icmp .g_icmp) := by
  proveToGMIRValid

theorem select_valid : Puddle.CTree.Pattern.Valid lowerSelect := by
  proveToGMIRValid

theorem sext_valid : Puddle.CTree.Pattern.Valid (lowerIntegerCast .sext .g_sext) := by
  proveToGMIRValid

theorem zext_valid : Puddle.CTree.Pattern.Valid (lowerIntegerCast .zext .g_zext) := by
  proveToGMIRValid

theorem trunc_valid : Puddle.CTree.Pattern.Valid (lowerIntegerCast .trunc .g_trunc) := by
  proveToGMIRValid

theorem and_valid : Puddle.CTree.Pattern.Valid (lowerBinop .and .g_and) := by
  proveToGMIRValid

theorem or_valid : Puddle.CTree.Pattern.Valid (lowerBinop .or .g_or) := by
  proveToGMIRValid

theorem xor_valid : Puddle.CTree.Pattern.Valid (lowerBinop .xor .g_xor) := by
  proveToGMIRValid

theorem shl_valid : Puddle.CTree.Pattern.Valid (lowerBinop .shl .g_shl) := by
  proveToGMIRValid

theorem lshr_valid : Puddle.CTree.Pattern.Valid (lowerBinop .lshr .g_lshr) := by
  proveToGMIRValid

theorem ashr_valid : Puddle.CTree.Pattern.Valid (lowerBinop .ashr .g_ashr) := by
  proveToGMIRValid

theorem mul_valid : Puddle.CTree.Pattern.Valid (lowerBinop .mul .g_mul) := by
  proveToGMIRValid

theorem sdiv_valid : Puddle.CTree.Pattern.Valid (lowerBinop .sdiv .g_sdiv) := by
  proveToGMIRValid

theorem udiv_valid : Puddle.CTree.Pattern.Valid (lowerBinop .udiv .g_udiv) := by
  proveToGMIRValid

theorem srem_valid : Puddle.CTree.Pattern.Valid (lowerBinop .srem .g_srem) := by
  proveToGMIRValid

theorem urem_valid : Puddle.CTree.Pattern.Valid (lowerBinop .urem .g_urem) := by
  proveToGMIRValid

theorem smulh_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__smulh .g_smulh) := by
  proveToGMIRValid

theorem umulh_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__umulh .g_umulh) := by
  proveToGMIRValid

theorem bswap_valid : Puddle.CTree.Pattern.Valid (lowerUnop .intr__bswap .g_bswap id) := by
  proveToGMIRValid

theorem bitreverse_valid :
    Puddle.CTree.Pattern.Valid (lowerUnop .intr__bitreverse .g_bitreverse id) := by
  proveToGMIRValid

theorem smax_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__smax .g_smax) := by
  proveToGMIRValid

theorem smin_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__smin .g_smin) := by
  proveToGMIRValid

theorem umax_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__umax .g_umax) := by
  proveToGMIRValid

theorem umin_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__umin .g_umin) := by
  proveToGMIRValid

/-- Valid vacuously: `llvm.intr.scmp` has no semantics in the interpreter. -/
theorem scmp_valid : Puddle.CTree.Pattern.Valid (lowerThreeWayCmp .intr__scmp .g_scmp) := by
  proveToGMIRValid

/-- Valid vacuously: `llvm.intr.ucmp` has no semantics in the interpreter. -/
theorem ucmp_valid : Puddle.CTree.Pattern.Valid (lowerThreeWayCmp .intr__ucmp .g_ucmp) := by
  proveToGMIRValid

theorem abs_valid : Puddle.CTree.Pattern.Valid (lowerUnop .intr__abs .g_abs fun _ => ()) := by
  proveToGMIRValid

theorem fshl_valid : Puddle.CTree.Pattern.Valid (lowerFunnelShift .intr__fshl .g_fshl) := by
  proveToGMIRValid

theorem fshr_valid : Puddle.CTree.Pattern.Valid (lowerFunnelShift .intr__fshr .g_fshr) := by
  proveToGMIRValid

theorem saddsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__sadd__sat .g_saddsat) := by
  proveToGMIRValid

theorem uaddsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__uadd__sat .g_uaddsat) := by
  proveToGMIRValid

theorem ssubsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__ssub__sat .g_ssubsat) := by
  proveToGMIRValid

theorem usubsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__usub__sat .g_usubsat) := by
  proveToGMIRValid

theorem sshlsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__sshl__sat .g_sshlsat) := by
  proveToGMIRValid

theorem ushlsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__ushl__sat .g_ushlsat) := by
  proveToGMIRValid

theorem ctlz_valid :
    Puddle.CTree.Pattern.Valid (lowerUnop .intr__ctlz .g_ctlz (fun _ => ()) (!·.is_zero_poison)) := by
  proveToGMIRValid

theorem cttz_valid :
    Puddle.CTree.Pattern.Valid (lowerUnop .intr__cttz .g_cttz (fun _ => ()) (!·.is_zero_poison)) := by
  proveToGMIRValid

theorem ctlz_zero_poison_valid :
    Puddle.CTree.Pattern.Valid (lowerUnop .intr__ctlz .g_ctlz_zero_poison (fun _ => ()) (·.is_zero_poison)) := by
  proveToGMIRValid

theorem cttz_zero_poison_valid :
    Puddle.CTree.Pattern.Valid (lowerUnop .intr__cttz .g_cttz_zero_poison (fun _ => ()) (·.is_zero_poison)) := by
  proveToGMIRValid

theorem ctpop_valid : Puddle.CTree.Pattern.Valid (lowerUnop .intr__ctpop .g_ctpop id) := by
  proveToGMIRValid

theorem poison_valid : Puddle.CTree.Pattern.Valid lowerPoison := by
  proveToGMIRValid

/-- Valid vacuously: `llvm.mlir.undef` has no semantics in the interpreter. -/
theorem undef_valid : Puddle.CTree.Pattern.Valid lowerUndef := by
  proveToGMIRValid

theorem ptrtoint_valid : Puddle.CTree.Pattern.Valid lowerPtrToInt := by
  proveToGMIRValid

theorem inttoptr_valid : Puddle.CTree.Pattern.Valid lowerIntToPtr := by
  proveToGMIRValid

theorem addressof_valid : Puddle.CTree.Pattern.Valid lowerAddressof := by
  proveToGMIRValid

theorem constant_valid : Puddle.CTree.Pattern.Valid lowerIntegerConstant := by
  simpToGMIRValid
  intro a property _ _ memory
  cases h : property.value <;> simp_all [puddle]

theorem zero_valid : Puddle.CTree.Pattern.Valid lowerZero := by
  simpToGMIRValid
  rintro ⟨type, _⟩ hguard property _ memory
  cases type
  all_goals simp only [LLT.ofType?, Bool.false_eq_true] at hguard
  · simp [puddle, IntegerAttr.ofInt, IntegerAttr.normalizeValue]
  · simp [puddle, Data.LLVM.Ptr.null, Data.Pointer.null, MemoryState.ptrFromInt, MemoryState.decode,
      IntegerAttr.ofInt, IntegerAttr.normalizeValue]

theorem freeze_valid : Puddle.CTree.Pattern.Valid lowerIntegerFreeze := by
  simpToGMIRValid
  intro a value _ _ memory
  cases value
  · simp [RuntimeValue.arrayIsRefinedBy_refl,
      MemoryState.isRefinedBy_refl, ControlFlowAction.optionIsRefinedBy]
  · simp only [ControlFlowAction.optionIsRefinedBy, Functor.map, CTree.choose_def,
      Subeffect.mapEff_eq_self, Subeffect.mapCont, Subeffect.map_eq_self, id_eq, CTree.ret_pure,
      CTree.tau_def, CTree.CTree.bind_tau, SumE.eq_inr, CTree.bind_pure, Function.comp_apply,
      List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one,
      getElem!_pos, List.getElem_toArray, List.getElem_cons_zero, Sim.tau_l, Sim.pure_tau, Sim.pure,
      RuntimeValue.arrayIsRefinedBy_cons, RuntimeValue.isRefinedBy, Data.LLVM.Int.cast_self,
      exists_const, RuntimeValue.arrayIsRefinedBy_refl, and_true, MemoryState.isRefinedBy_refl,
      and_self]
    exact fun bits => ⟨bits, Data.LLVM.Int.isRefinedBy_refl _⟩

/-! ## Bytes

gMIR has no bytes: a byte operation is translated on the integer of the byte's bits, between
`builtin.unrealized_conversion_cast`s. The cast to the integer chooses the poison bits of the byte
(`Data.LLVM.Byte.freezeWith`), and is poison only if every bit is.

Two byte translations are not proven, because they are not refinements as the pass states them:
- `llvm.trunc` of a byte (`lowerUnaryByteOp .trunc .g_trunc`) keeps `nsw` and `nuw` on the
  `g_trunc`, which LLVM ignores on bytes: the `g_trunc` is poison where the byte `trunc` is not.
- `llvm.bitcast` between a byte and an integer (`lowerByteIntBitcast`) also matches at width 0,
  where the cast of the byte to an integer is poison and the `bitcast` is not.
`Data.LLVM.Byte.isRefinedBy.trunc_fromInt_trunc_freezeWith` and
`Data.LLVM.Byte.toInt_isRefinedBy_freezeWith` are the facts that prove them once the pass drops
the flags and excludes width 0. -/

theorem byte_poison_valid : Puddle.CTree.Pattern.Valid lowerBytePoison := by
  simpToGMIRValid
  intros
  simp [IntegerType.signless, RuntimeValue.arrayIsRefinedBy_refl, MemoryState.isRefinedBy_refl,
    ControlFlowAction.optionIsRefinedBy]

theorem round_trip_valid :
    Puddle.CTree.Pattern.Valid (reconcilePairingCast isIntToByteRoundTrip) := by
  simpToGMIRValid
  rintro ⟨a, _⟩ ⟨a', _⟩ value hconf _ _ value' x x' hcast _ _ i hi b hb hw hpos memory
  dsimp only at hi hb
  subst hi hb
  cases value <;> simp [RuntimeValue.Conforms] at hconf
  subst hconf
  simp_all [RuntimeValue.isRefinedBy, MemoryState.isRefinedBy_refl, ControlFlowAction.optionIsRefinedBy,
    -Attribute.integerType_eq_of, -Attribute.byteType_eq_of]
  exact ⟨0, by rw [Data.LLVM.Byte.freezeWith_fromInt (hw ▸ hpos)]; exact Data.LLVM.Int.isRefinedBy_refl _⟩

/-! ## Loads

`llvm.load` of an `i8`, `i16`, `i32` or `i64` reads the same value as `g_load`: both are poison
when any loaded bit is, and read the bytes little-endian (`MemoryState.llvmLoad` vs
`MemoryState.intLoad`). The proofs unfold both loads to the memory bytes at the address, with
`ByteArray.toBitVecLE_eq_foldr` (see `Veir.Interpreter.MemoryLemmas`). -/

theorem load_valid : Puddle.CTree.Pattern.Valid lowerLoad_pattern := by
  simp only [llvm_to_gmir_pattern]
  simpPuddleValid
  intro addrType type value hconf props _ hsome mem
  simp only [TypeAttr.of_typeAttr] at hsome hconf ⊢
  obtain ⟨mmo, hmmo⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨halign, htype⟩ := loadMemOperand?_some hmmo
  simp only [hmmo]
  simp [puddle]
  /- Only a defined address runs the load: otherwise the source fails or is undefined. -/
  cases value
  case addr addr =>
    cases addr
    case poison => simp
    case val p =>
      dsimp only
      rw [halign]
      by_cases hA : Llvm.accessAlignment DataLayout.riscv64 props.alignment type.val < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hA]
        rcases htype with ⟨s, ht, hs⟩ | ⟨s, ht, hs⟩ | ⟨s, ht, hs⟩ | ⟨s, ht, hs⟩ | ⟨s, ht, hs⟩ | ⟨pt, ht, hs⟩
        case inr.inr.inr.inr.inr =>
          /- A pointer: both sides run `llvmLoad`. -/
          rw [MemoryState.llvmLoad_ptr mem p type pt ht]
          simp only [ht]
          split <;> try trivial
          rename_i heq
          refine Veir.PureOrErr.CanInterpretTo.Sim.match_bind_monadLift _ _ _ ?_ _ heq
          intro v hv
          simp only [Interp.bind_eq_ok_iff, Interp.ok.injEq] at hv
          obtain ⟨_, _, w, hw, rfl⟩ := hv
          by_cases hp : p = .null
          · simp [hp] at hw
          · simp only [hp, ite_false, Interp.bind_eq_ok_iff, Interp.pure_eq, Interp.ok.injEq] at hw
            obtain ⟨b, _, rfl⟩ := hw
            simp [RuntimeValue.arrayIsRefinedBy_refl, MemoryState.isRefinedBy_refl,
              ControlFlowAction.optionIsRefinedBy]
        /- An integer: `llvmLoad` is the `intLoad` of the operand's size, which is the width. -/
        all_goals
          first
            | rw [MemoryState.llvmLoad_i1 mem p s type ht]
            | rw [MemoryState.llvmLoad_i8 mem p s type ht] | rw [MemoryState.llvmLoad_i16 mem p s type ht]
            | rw [MemoryState.llvmLoad_i32 mem p s type ht] | rw [MemoryState.llvmLoad_i64 mem p s type ht]
          generalize mmo.size.toNat = sz at hs ⊢
          subst hs
          simp only [ht, Nat.lt_irrefl, dite_false, dite_true, Data.LLVM.Int.cast_self,
            LawfulMonad.bind_assoc, Interp.pure_eq, Interp.bind_ok]
          split <;> try trivial
          rename_i heq
          refine Veir.PureOrErr.CanInterpretTo.Sim.match_bind_monadLift _ _ _ ?_ _ heq
          intro v hv
          simp only [Interp.bind_eq_ok_iff, Interp.ok.injEq] at hv
          obtain ⟨_, _, val, _, rfl⟩ := hv
          simp [RuntimeValue.arrayIsRefinedBy_refl, MemoryState.isRefinedBy_refl,
            ControlFlowAction.optionIsRefinedBy]
      · rw [Data.Pointer.checkAlignment_of_le (Nat.le_of_not_lt hA)]
        by_cases hp : p = .null
        · subst hp
          simp [MemoryState.llvmLoad_null]
        · simp [hp]
  all_goals simp

end Veir.LLVMToGMIR.CTreeProofs
