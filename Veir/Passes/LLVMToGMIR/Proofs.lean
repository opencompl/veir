module

import all Veir.Passes.LLVMToGMIR
import all Veir.IR.Attribute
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
import Veir.Interpreter.Memory.Lemmas
import Veir.Dialects.LLVM.Lemmas
import Veir.Dialects.GMIR.Lemmas
import Veir.PatternRewriter.Puddle.CTreeValidityTactics
meta import Veir.Meta.Tactic.SymSimp

open Veir.Data.GMIR

/-!
# Correctness of the LLVM to gMIR translation

A `Puddle.CTree.Pattern.Valid` theorem for most Puddle patterns of `llvm-to-gmir`, stated on the
pattern the pass compiles. The patterns for stores, static allocas and the shifts of a byte are
not proven. The other steps of the pass (switches, branches, overflow intrinsics, aggregates, GEP
indices) are not Puddle patterns and are not covered here.

Most proofs are one call to a single tactic, `proveToGMIRValid`:
1. the pattern unfolds by `simp only [llvm_to_gmir_pattern]`,
2. `simpPuddleValid` discharges the structural obligations,
3. `sym => simp toGMIRSym` unfolds the semantics, and turns the matched types and values into
   integers and pointers at symbolic widths,
4. `finish`, the `grind` of `sym`, splits the width checks of the interpreters and closes the goal
   with the local lemmas.

The semantic step runs on `Sym.simp`, with the lemmas listed in the `toGMIRSym` variant.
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

/-- A type that `isIntegerOrPointer` accepts is an integer or a pointer type. -/
theorem forall_isIntegerOrPointer_iff (P : TypeAttr → Prop) :
    (∀ t, isIntegerOrPointer t = true → P t) ↔
      (∀ i : IntegerType, P (.of IntegerType i)) ∧
        (∀ p : LLVM.PointerType, P (.of LLVM.PointerType p)) := by
  constructor
  · intro h
    exact ⟨fun i => h _ rfl, fun p => h _ rfl⟩
  · rintro ⟨hi, hp⟩ ⟨t, ht⟩ h
    cases t <;> simp [isIntegerOrPointer] at h
    · exact hi _
    · exact hp _

/- The patterns of the pass, tagged here so that the pass itself is unchanged. -/
attribute [local llvm_to_gmir_pattern] createConstant createConstantWith reconcilePairingCast
  lowerBinop lowerUnop lowerThreeWayCmp lowerFunnelShift lowerSelect lowerIntegerCast
  lowerLoad_pattern lowerIntegerConstant lowerZero lowerPoison lowerUndef lowerAddressof
  lowerIntegerFreeze lowerPtrToInt lowerIntToPtr lowerBytePoison lowerByteIntBitcast
  lowerByteTrunc

attribute [local grind =] RuntimeValue.int_isRefinedBy_int

attribute [local grind inj] IsTypeAttr.of_injective

attribute [local grind .]
  Data.LLVM.Int.shl_shiftAmount Data.LLVM.Int.lshr_shiftAmount Data.LLVM.Int.ashr_shiftAmount
  Data.LLVM.Int.sshlSat_shiftAmount Data.LLVM.Int.ushlSat_shiftAmount
  Data.LLVM.Int.fshl_funnelShiftAmount Data.LLVM.Int.fshr_funnelShiftAmount
  Data.LLVM.Int.isRefinedBy_resizeCount
  Data.LLVM.Int.abs_isRefinedBy_abs_false

attribute [local grind →]
  IsFromVerifiedOp.llvm_icmp_resultType
  IsFromVerifiedOp.llvm_intr__ctlz_operandType_eq_resultType
  IsFromVerifiedOp.llvm_intr__cttz_operandType_eq_resultType
  IsFromVerifiedOp.llvm_intr__ctpop_operandType_eq_resultType

/- `Sym.simp` does not reduce projections of constructors by itself. -/
theorem fst_mk {α β} (a : α) (b : β) : (a, b).fst = a := rfl
theorem snd_mk {α β} (a : α) (b : β) : (a, b).snd = b := rfl

/- `Sym.simp` cannot unfold the projection `IsAttr.inject`, so `Attribute.of` is unfolded per type. -/
theorem of_integerType (a : IntegerType) : Attribute.of IntegerType a = .integerType a := rfl
theorem of_llvmPointerType (a : LLVM.PointerType) :
    Attribute.of LLVM.PointerType a = .llvmPointerType a := rfl
theorem of_byteType (a : LLVM.ByteType) : Attribute.of LLVM.ByteType a = .byteType a := rfl
theorem of_floatType (a : FloatType) : Attribute.of FloatType a = .floatType a := rfl
theorem of_registerType (a : RegisterType) : Attribute.of RegisterType a = .registerType a := rfl

/-
The `Sym.simp` variant reducing a normalized `llvm-to-gmir` validity goal to a goal over the values
of the matched operations. `control_branches` and `forall_one` make it simplify the branches of a
stuck `match` and the body of every quantifier, as `simp` does.
-/
register_sym_simp toGMIRSym where
  pre := control_branches >> forall_one
  post := ground >> rewrite [
    TypeAttr.of_typeAttr, OperationResult.isRefinedBy, CTree.interpretOp',
    GMIR.interpretOpCTree, GMIR.interpretOp', ne_eq, Interp.liftOption_none, cast_eq,
    Interp.pure_eq, dite_not, CTree.ret_pure, Llvm.interpretOpCTree, Llvm.interpretOp',
    Sim.monadLift_right_iff, Sim.bind_monadLift_left_iff, Sim.pure, Subeffect.mapEff_eq_inr,
    Subeffect.mapEff_eq_self, HasUB.isUB_inr, HasUB.isUB_ube, sim_ub, Subeffect.mapEff_eq_inl,
    HasUB.isUB_inl, ErrorEIn.isUB, sim_fail, forall_eq, LLT.forall_isSome_ofType?_iff,
    RuntimeValue.Conforms.integerType, exists_imp, forall_eq_apply_imp_iff,
    RuntimeValue.Conforms.llvmPointerType, implies_true, and_self,
    RuntimeValue.Conforms.floatType, and_true, List.size_toArray, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_toArray,
    List.getElem_cons_zero, TypeAttr.of_val, dite_eq_ite, ite_self,
    forall_isIntegerOrPointer_iff, TypeAttr.forall_of_eq_imp_iff, Data.LLVM.Int.cast_self,
    getElem!_pos, IntegerType.forall_bitwidth_eq_implies_iff, selectNonzero_one,
    RuntimeValue.arrayIsRefinedBy_refl, MemoryState.isRefinedBy_refl,
    ControlFlowAction.optionIsRefinedBy_refl, ge_iff_le, Interp.bind_ub,
    RuntimeValue.arrayIsRefinedBy_cons, RuntimeValue.int_isRefinedBy_int,
    Data.LLVM.Int.abs_isRefinedBy_abs_false, Data.LLVM.Int.fshl_funnelShiftAmount,
    Data.LLVM.Int.fshr_funnelShiftAmount, forall_const, Sim.monadLift_ok, bind_pure_comp,
    CTree.bind_pure, Sim.monadLift_fail, Option.bind_none, TypeAttr.intOfByte?_of,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Builtin.interpretOpCTree,
    Builtin.interpretUnrealizedConversionCastCTree, ite_not, LLVM.Byte.fromInt_poison,
    RuntimeValue.Conforms.byteType, CanInterpretTo, Interp.map_ok, isIntToByteRoundTrip_iff,
    and_imp, fst_mk, snd_mk, of_integerType, of_llvmPointerType, of_byteType, of_floatType,
    of_registerType] with self
  maxSteps := 100000

/-- Reduce the validity of a pattern to a goal over the values of the matched operations, and
continue with `seq` on that goal. -/
macro "simpToGMIRValid" " => " seq:tacticSeq : tactic => `(tactic| (
  simp only [llvm_to_gmir_pattern]
  simpPuddleValid
  sym =>
    simp $(Lean.mkIdent `toGMIRSym)
    tactic => $seq))

macro "proveToGMIRValid" : tactic => `(tactic| (
  simp only [llvm_to_gmir_pattern]
  simpPuddleValid
  sym =>
    simp $(Lean.mkIdent `toGMIRSym)
    all_goals finish))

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

theorem scmp_valid : Puddle.CTree.Pattern.Valid (lowerThreeWayCmp .intr__scmp .g_scmp) := by
  proveToGMIRValid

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
  simpToGMIRValid =>
    intro a property _ _ memory
    cases h : property.value <;> simp_all [puddle]

theorem zero_valid : Puddle.CTree.Pattern.Valid lowerZero := by
  simpToGMIRValid =>
    rintro ⟨type, _⟩ hguard property _ memory
    cases type
    all_goals simp only [LLT.ofType?, Bool.false_eq_true] at hguard
    · simp [puddle, IntegerAttr.ofInt, IntegerAttr.normalizeValue]
    · simp [puddle, Data.LLVM.Ptr.null, Data.Pointer.null, MemoryState.ptrFromInt, MemoryState.decode,
        IntegerAttr.ofInt, IntegerAttr.normalizeValue]

theorem freeze_valid : Puddle.CTree.Pattern.Valid lowerIntegerFreeze := by
  simpToGMIRValid =>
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

`llvm.trunc` of a byte (`lowerByteTrunc`) drops `nsw` and `nuw`, which LLVM ignores on bytes: a
`g_trunc` that kept them would be poison where the `trunc` of the byte is not.

`llvm.bitcast` between a byte and an integer (`lowerByteIntBitcast`) excludes width 0, where the
cast of the byte to an integer is poison and the `bitcast` is not.

The shifts of a byte (`lowerByteShift`) are not proven. -/

theorem byte_poison_valid : Puddle.CTree.Pattern.Valid lowerBytePoison := by
  simpToGMIRValid =>
    intros
    simp [IntegerType.signless, RuntimeValue.arrayIsRefinedBy_refl, MemoryState.isRefinedBy_refl,
      ControlFlowAction.optionIsRefinedBy]

theorem byte_trunc_valid : Puddle.CTree.Pattern.Valid lowerByteTrunc := by
  simpToGMIRValid =>
    intro a a' value _ _ memory
    split
    next _ h =>
      split at h
      · simp at h
      · rename_i hlt
        simp only [Interp.ok.injEq] at h
        subst h
        simp_all [IntegerType.signless, ControlFlowAction.optionIsRefinedBy,
          -Attribute.integerType_eq_of, -Attribute.byteType_eq_of]
        intro bits
        simp [show ¬ a.bitwidth ≤ a'.bitwidth by omega, Sim.monadLift_ok, MemoryState.isRefinedBy_refl,
          -Attribute.integerType_eq_of, -Attribute.byteType_eq_of]
        refine ⟨rfl, ?_⟩
        rw [Data.LLVM.Byte.cast_self]
        exact Data.LLVM.Byte.isRefinedBy.trunc_fromInt_trunc_freezeWith hlt value bits
    all_goals trivial

theorem byte_int_bitcast_valid : Puddle.CTree.Pattern.Valid lowerByteIntBitcast := by
  simpToGMIRValid =>
    rintro ⟨a, _⟩ ⟨a', _⟩ value hconf _ _ hcast memory
    simp only [isByteIntBitcast] at hcast
    split at hcast
    · -- byte to integer: the cast chooses the poison bits of the byte
      cases value <;> simp [RuntimeValue.Conforms] at hconf
      subst hconf
      simp at hcast
      simp_all [Llvm.bitcastValue, MemoryState.isRefinedBy_refl, ControlFlowAction.optionIsRefinedBy,
        -Attribute.integerType_eq_of, -Attribute.byteType_eq_of]
      exact Data.LLVM.Byte.toInt_isRefinedBy_freezeWith (by omega) _
    · -- integer to byte: `Data.LLVM.Byte.fromInt` on both sides
      cases value <;> simp [RuntimeValue.Conforms] at hconf
      subst hconf
      simp at hcast
      simp_all [Llvm.bitcastValue, MemoryState.isRefinedBy_refl, ControlFlowAction.optionIsRefinedBy,
        -Attribute.integerType_eq_of, -Attribute.byteType_eq_of]
    · simp at hcast

theorem round_trip_valid :
    Puddle.CTree.Pattern.Valid (reconcilePairingCast isIntToByteRoundTrip) := by
  simpToGMIRValid =>
    rintro ⟨a, _⟩ ⟨a', _⟩ value hconf _ _ value' x x' hcast _ _ i hi b hb hw hpos memory
    dsimp only at hi hb
    subst hi hb
    cases value <;> simp [RuntimeValue.Conforms] at hconf
    subst hconf
    simp_all [MemoryState.isRefinedBy_refl, ControlFlowAction.optionIsRefinedBy,
      -Attribute.integerType_eq_of, -Attribute.byteType_eq_of]

/-! ## Loads

`llvm.load` of an `i1`, `i8`, `i16`, `i32`, `i64` or pointer reads the same value as the `g_load`
it is translated to. The memory operand has the size of the loaded type, so the `g_load` extends
nothing and reads the memory as `llvm.load` does (`GMIR.interpretOp'_g_load_val_of_size_eq`, on
top of `MemoryState.llvmLoad_integerType`). Its alignment is the one of the `llvm.load` truncated
to 64 bits, which accepts every address the `llvm.load` accepts. -/

/-- Whenever an `llvm.load` succeeds, the `g_load` it is translated to has the same outcome. -/
theorem g_load_eq_ok_of_load_eq_ok {type : TypeAttr} {props : LoadProperties}
    {mmo : MachineMemOperand} (h : loadMemOperand? type props = some mmo) (a : Data.LLVM.Ptr)
    (successors successors' : Array BlockPtr) (mem : MemoryState)
    {r : Array RuntimeValue × MemoryState × Option ControlFlowAction}
    (hok : Llvm.interpretOp' .load props #[type] #[.addr a] successors mem .riscv64 = .ok r) :
    GMIR.interpretOp' .g_load mmo #[type] #[.addr a] successors' mem = .ok r := by
  cases a
  case poison => simp [Llvm.interpretOp'_load_poison] at hok
  case val p =>
    rw [Llvm.interpretOp'_load_val] at hok
    rw [GMIR.interpretOp'_g_load_val_of_size_eq _ _ _ _ _ (loadMemOperand?_size h),
      (loadMemOperand?_some h).1]
    rcases p.checkAlignment_cases (Llvm.accessAlignment .riscv64 props.alignment type.val)
      with hal | hal
    · rw [Data.Pointer.checkAlignment_mod_of_ok hal]
      rwa [hal] at hok
    · simp [hal] at hok

theorem load_valid : Puddle.CTree.Pattern.Valid lowerLoad_pattern := by
  simp only [llvm_to_gmir_pattern]
  simpPuddleValid
  intro _ type value _ props _ hsome mem
  simp only [TypeAttr.of_typeAttr] at hsome ⊢
  obtain ⟨mmo, hmmo⟩ := Option.isSome_iff_exists.mp hsome
  cases value
  case addr a =>
    simp only [hmmo, CTree.interpretOp', Llvm.interpretOpCTree, Sim.monadLift_right_iff,
      GMIR.interpretOpCTree_g_load_of_size_eq _ _ _ _ _ (loadMemOperand?_size hmmo)]
    split
    next r hok =>
      rw [g_load_eq_ok_of_load_eq_ok hmmo _ _ _ mem hok]
      obtain ⟨_, _, _, _, _, rfl⟩ := Llvm.interpretOp'_load_eq_ok_iff.mp hok
      simp [puddle, RuntimeValue.arrayIsRefinedBy_refl, MemoryState.isRefinedBy_refl]
    all_goals simp
  all_goals simp [puddle, hmmo]

end Veir.LLVMToGMIR.CTreeProofs
