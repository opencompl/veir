module

import all Veir.Passes.LLVMToGMIR
import all Veir.Passes.Legalization.LegalizerInfo
import all Veir.Passes.GlobalISel.MachineIRBuilder
import all Veir.GlobalOpInfo
import all Veir.Interpreter.CTreeInterpreter
import all Veir.Dialects.LLVM.Properties
import all Veir.Dialects.GMIR.Properties
import all Veir.Dialects.GMIR.OpInfo
import all Veir.Dialects.GMIR.Interpreter
import all Veir.Dialects.LLVM.OpInfo
import all Veir.Dialects.LLVM.Interpreter
import all Veir.Data.GMIR.Basic
import all Veir.Data.LLVM.Int.Basic
import all Veir.IR.Attribute
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.Pointer.Basic
import all Veir.Data.Casting
import all Veir.Interpreter.Memory
import all Veir.Interpreter.RuntimeValue.Conforms
import all Veir.Dialects.Builtin.Interpreter
import all Veir.Dialects.Builtin.OpInfo
import all Veir.Passes.CastsReconciliation.Reconciliation
import all Veir.Verifier
import all Veir.Verifier.Lemmas
import Veir.PatternRewriter.Puddle.CTreeValidityTactics
import Veir.Passes.LLVMToGMIR.Simp

open Veir.Data.GMIR

/-!
# Correctness of the LLVM to gMIR translation

A `Puddle.CTree.Pattern.Valid` theorem for each Puddle pattern of `llvm-to-gmir`, stated on the
pattern the pass compiles. The other steps of the pass (switches, branches, overflow intrinsics,
aggregates, GEP indices) are not Puddle patterns and are not covered here.

Most proofs are one call to `proveToGMIRValid`:
1. the pattern unfolds by `simp only [llvm_to_gmir_pattern]`,
2. `simpPuddleValid` discharges the structural obligations,
3. `simp [puddle, llvm_to_gmir]` unfolds the semantics of the matched and created operations,
4. `normalizeToGMIRValid` splits the matched values, integer types and result types, so that the
   goal is over `Data.LLVM.Int` at symbolic widths,
5. a local lemma relating the two interpreters closes it. Most translations interpret the same
   `Data.LLVM.Int` operation on both sides, and close with reflexivity.

`llvm.icmp` and the bit counts also use the verification of the matched operation
(`IsFromVerifiedOp`), which fixes their result type. `llvm.intr.scmp`, `llvm.intr.ucmp` and
`llvm.mlir.undef` have no semantics in the interpreter, so their translations are valid vacuously.

The patterns without a proof are at the end of the file, each with the reason.
-/

namespace Veir.LLVMToGMIR.CTreeProofs

open Puddle
open Puddle.CTree
open _root_.CTree

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

attribute [local puddle]
  OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp' CTree.CanInterpretTo
  GMIR.interpretOp' GMIR.interpretOpCTree Llvm.interpretOp' Llvm.interpretOpCTree
  Builtin.interpretOpCTree Builtin.interpretUnrealizedConversionCastCTree

attribute [local simp] GMIR.isTerminator GMIR.getEffects Llvm.isTerminator Llvm.getEffects
  Builtin.getEffects

attribute [local implicit_reducible] TypeAttr

/- The normalization unfolds `Attribute.of` to case on the result types of the builtin casts, which
the lemmas folding each attribute constructor back would undo. -/
attribute [-simp]
  Attribute.floatType_eq_of Attribute.vectorType_eq_of Attribute.tensorType_eq_of Attribute.integerAttr_eq_of
  Attribute.indexAttr_eq_of Attribute.floatAttr_eq_of Attribute.fastMathFlagsAttr_eq_of Attribute.arithIntegerOverflowFlagsAttr_eq_of
  Attribute.cconvAttr_eq_of Attribute.linkageAttr_eq_of Attribute.framePointerKindAttr_eq_of Attribute.uwtableKindAttr_eq_of
  Attribute.tailCallKindAttr_eq_of Attribute.moduleFlagAttr_eq_of Attribute.tbaaTagAttr_eq_of Attribute.constantRangeAttr_eq_of
  Attribute.memoryEffectsAttr_eq_of Attribute.loopAnnotationAttr_eq_of Attribute.targetFeaturesAttr_eq_of Attribute.dlSpecAttr_eq_of
  Attribute.registerType_eq_of Attribute.vectorKindAttr_eq_of Attribute.registerAttr_eq_of Attribute.stringAttr_eq_of Attribute.unitAttr_eq_of
  Attribute.locationAttr_eq_of Attribute.arrayAttr_eq_of Attribute.denseArrayAttr_eq_of Attribute.denseElementsAttr_eq_of
  Attribute.dictionaryAttr_eq_of Attribute.functionType_eq_of Attribute.unregisteredAttr_eq_of Attribute.flatSymbolRefAttr_eq_of
  Attribute.symbolRefAttr_eq_of Attribute.modArithType_eq_of Attribute.feltType_eq_of Attribute.feltConstAttr_eq_of
  Attribute.indexType_eq_of Attribute.cirIntType_eq_of Attribute.cirBoolType_eq_of Attribute.cirFuncType_eq_of
  Attribute.cirIntAttr_eq_of Attribute.cirBoolAttr_eq_of Attribute.llvmVoidType_eq_of Attribute.byteType_eq_of
  Attribute.llvmPointerType_eq_of Attribute.llvmArrayType_eq_of Attribute.llvmStructType_eq_of Attribute.llvmFunctionType_eq_of
  Attribute.cudaTilePointerType_eq_of Attribute.ioAddressType_eq_of Attribute.hwModuleType_eq_of Attribute.pdlRangeType_eq_of
  Attribute.pdlAttributeType_eq_of Attribute.pdlOperationType_eq_of Attribute.pdlValueType_eq_of Attribute.pdlTypeType_eq_of
  Attribute.matchOptionalType_eq_of Attribute.seqClockType_eq_of Attribute.seqFirMemType_eq_of Attribute.smtSortType_eq_of

/- `createConstant` is the builder of `Veir.Passes.GlobalISel.MachineIRBuilder` that `lowerZero`
uses. -/
attribute [local llvm_to_gmir_pattern] createConstant createConstantWith reconcilePairingCast

attribute [local llvm_to_gmir]
  Attribute.of _root_.CTree.CTree.bind_tau

/-! ## Tactics -/

/-- Unfold an `llvm-to-gmir` pattern (`llvm_to_gmir_pattern`), resolving the choices it makes on
its arguments, and discharge the structural obligations (`simpPuddleValid`). -/
macro "simpToGMIRPattern" : tactic => `(tactic| (
  simp +decide only [llvm_to_gmir_pattern, ↓reduceIte]
  simpPuddleValid))

/-- `simpToGMIRPattern`, then unfold the semantics of the operations of the pattern. -/
macro "simpToGMIRSemantics" : tactic => `(tactic| (
  simpToGMIRPattern
  simp only [puddle]
  intros
  clearVerified
  simp [puddle, llvm_to_gmir, -Attribute.integerType_eq_of]))

/-- Normalize a validity goal after `simpToGMIRSemantics`: split the matched values and integer
types, substitute the widths the matcher fixes, then repeatedly split the width and result-type
checks of the interpreters and substitute the widths they equate. -/
macro "normalizeToGMIRValid" : tactic => `(tactic| (
  all_goals intros
  casesConformingValues
  all_goals casesIntegerTypes
  all_goals (try dsimp only at *)
  all_goals (try subst_vars)
  iterate 4 (
    all_goals intros
    all_goals (try casesExistsAnd)
    all_goals (try simp_all [RuntimeValue.isRefinedBy, le_eq_false_of_lt, lt_eq_false_of_le, Attribute.of,
      IntegerType.signless, _root_.CTree.CTree.bind_tau, _root_.CTree.CTree.tau_def,
      -Attribute.integerType_eq_of])
    all_goals (try (exfalso; omega))
    all_goals (try splitGuards)
    all_goals (try casesResultTypes)
    all_goals (try subst_vars))
  all_goals (try simp_all [RuntimeValue.isRefinedBy, le_eq_false_of_lt, lt_eq_false_of_le, Attribute.of,
    _root_.CTree.CTree.bind_tau, _root_.CTree.CTree.tau_def, -Attribute.integerType_eq_of])
  all_goals (try (exfalso; omega))))

/-- Prove the validity of an `llvm-to-gmir` pattern, closing each value goal with the local
correctness lemma `lemma`. -/
macro "proveToGMIRValid" "using" lemma:term : tactic => `(tactic| (
  simpToGMIRSemantics
  normalizeToGMIRValid
  all_goals intros
  all_goals first
    | (apply $lemma <;> simp_all)
    | simp_all [$lemma:term]))

/-- Prove the validity of an `llvm-to-gmir` pattern, closing the value goals with `closer`. -/
macro "proveToGMIRValid" "with" closer:tacticSeq : tactic => `(tactic| (
  simpToGMIRSemantics
  normalizeToGMIRValid
  all_goals intros
  all_goals ($closer)))

/-- Print what is left of a validity goal after normalization. -/
macro "probeToGMIRValid" : tactic => `(tactic| (
  simpToGMIRSemantics
  normalizeToGMIRValid
  trace_state
  all_goals sorry))

/-! ## Facts from the verifier

`Pattern.Valid` gives, for each matched operation, that its opcode, types and properties come from
a verified operation (`IsFromVerifiedOp`). The translations of `llvm.icmp` and of the bit counts
need it: gMIR computes them at the width of the result type, which LLVM's verifier ties to `i1`
and to the operand's type. -/

/-- The result of a verified `llvm.icmp` is an `i1`. -/
theorem icmp_resultType_of_verified {operandTypes : Array TypeAttr} {resultType : TypeAttr}
    {props : propertiesOf (OpCode.llvm .icmp)}
    (h : IsFromVerifiedOp (.llvm .icmp) operandTypes #[resultType] props) :
    ∃ i : IntegerType, resultType.val = .integerType i ∧ i.bitwidth = 1 := by
  obtain ⟨ctx, op, hin, hverified, hop, -, hres, -⟩ := h
  obtain ⟨hn, -, -, -, ⟨i, hi, hw⟩, -⟩ := hverified.llvm_icmp hop
  have hget := OperationPtr.getResultTypes!.getElem!_eq (ctx := ctx.raw) (op := op) (index := 0)
    (by omega)
  rw [hres] at hget
  simp at hget
  exact ⟨i, by rw [hget, hi]; rfl, hw⟩

/-- The result of a verified integer unary operation has the type of its operand. -/
theorem unop_types_of_verified {ctx : WfIRContext OpCode} {op : OperationPtr}
    {operandType resultType : TypeAttr} (h : op.IsVerifiedIntegerUnop ctx)
    (hops : op.getOperandTypes! ctx.raw = #[operandType])
    (hres : op.getResultTypes! ctx.raw = #[resultType]) : operandType = resultType := by
  obtain ⟨hn, hm, -, -, heq, -⟩ := h
  have hget := OperationPtr.getResultTypes!.getElem!_eq (ctx := ctx.raw) (op := op) (index := 0)
    (by omega)
  have hget' := OperationPtr.getOperandTypes!.getElem!_eq (ctx := ctx.raw) (op := op) (index := 0)
    (by omega)
  rw [hres] at hget
  rw [hops] at hget'
  simp at hget hget'
  rw [hget, hget', heq]

theorem ctlz_types_of_verified {operandType resultType : TypeAttr}
    {props : propertiesOf (OpCode.llvm .intr__ctlz)}
    (h : IsFromVerifiedOp (.llvm .intr__ctlz) #[operandType] #[resultType] props) :
    operandType = resultType := by
  obtain ⟨ctx, op, hin, hverified, hop, hops, hres, -⟩ := h
  exact unop_types_of_verified (hverified.llvm_intr__ctlz hop) hops hres

theorem cttz_types_of_verified {operandType resultType : TypeAttr}
    {props : propertiesOf (OpCode.llvm .intr__cttz)}
    (h : IsFromVerifiedOp (.llvm .intr__cttz) #[operandType] #[resultType] props) :
    operandType = resultType := by
  obtain ⟨ctx, op, hin, hverified, hop, hops, hres, -⟩ := h
  exact unop_types_of_verified (hverified.llvm_intr__cttz hop) hops hres

theorem ctpop_types_of_verified {operandType resultType : TypeAttr}
    {props : propertiesOf (OpCode.llvm .intr__ctpop)}
    (h : IsFromVerifiedOp (.llvm .intr__ctpop) #[operandType] #[resultType] props) :
    operandType = resultType := by
  obtain ⟨ctx, op, hin, hverified, hop, hops, hres, -⟩ := h
  exact unop_types_of_verified (hverified.llvm_intr__ctpop hop) hops hres

/-- `simpToGMIRSemantics`, keeping the fact `lemma` derives from the verification of the root. -/
macro "simpToGMIRSemantics" "verified" lemma:term : tactic => `(tactic| (
  simpToGMIRPattern
  simp only [puddle]
  intros
  have hverified := $lemma ‹IsFromVerifiedOp _ _ _ _›
  clearVerified
  simp [puddle, llvm_to_gmir, -Attribute.integerType_eq_of] at hverified ⊢))

/-- Prove the validity of an `llvm-to-gmir` pattern with the fact `lemma` derives from the
verification of the root, closing the value goals with `closer`. -/
macro "proveToGMIRValid" "verified" lemma:term "with" closer:tacticSeq : tactic => `(tactic| (
  simpToGMIRSemantics verified $lemma
  normalizeToGMIRValid
  all_goals intros
  all_goals ($closer)))

/-- A count is refined by itself resized to the width it has. -/
private theorem isRefinedBy_resizeCount {w : Nat} (c : Data.LLVM.Int w) : c ⊒ resizeCount w c := by
  have : resizeCount w c = c := by
    simp only [resizeCount, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    split <;> rfl
  rw [this]
  exact Data.LLVM.Int.isRefinedBy_refl _

/-- Close the goals of a bit count: the operand conforms to the result type, which fixes the
width the count is resized to. -/
local macro "countCloser" : tactic => `(tactic| (
  simp_all [RuntimeValue.Conforms, LLT.ofType?]
  try (subst_vars; simpa using isRefinedBy_resizeCount _)))

/-- A type with an `LLT` is an integer or pointer type, so no byte conforms to it. -/
@[local simp] theorem byte_conforms_of_LLT {bw : Nat} {v : Data.LLVM.Byte bw} {t : TypeAttr}
    (h : (LLT.ofType? t).isSome = true) : (RuntimeValue.byte bw v).Conforms t ↔ False := by
  rcases t with ⟨attr, ht⟩
  cases attr <;> simp_all [LLT.ofType?, RuntimeValue.Conforms]

/-! ## Local lemmas -/

/-- `llvm.select` on an `i1` condition is `g_select`. -/
private theorem select_selectNonzero {w : Nat} (c : Data.LLVM.Int 1) (x y : Data.LLVM.Int w) :
    c.select x y ⊒ Data.GMIR.selectNonzero c x y := by
  rw [Data.GMIR.selectNonzero_one]
  exact Data.LLVM.Int.isRefinedBy_refl _

/-- A same-width shift amount: gMIR's `shiftAmount` keeps it in range and makes it all ones out of
range, which every shift then treats as the out-of-range amount it was. -/
private theorem shiftAmount_val {w : Nat} (y : BitVec w) :
    shiftAmount w (.val y) = if y.toNat < w then .val y else .val (BitVec.allOnes w) := by
  simp only [shiftAmount]
  split <;> simp [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem allOnes_ge {w : Nat} : BitVec.ofNat w w ≤ BitVec.allOnes w := by
  have := Nat.lt_two_pow_self (n := w)
  simp [BitVec.le_def, BitVec.toNat_allOnes, Nat.mod_eq_of_lt this]
  omega

private theorem ge_of_not_lt {w : Nat} {y : BitVec w} (h : ¬ y.toNat < w) : BitVec.ofNat w w ≤ y := by
  have := Nat.lt_two_pow_self (n := w)
  simp [BitVec.le_def, Nat.mod_eq_of_lt this]
  omega

/-- Closes the shift lemmas, by cases on whether the amount `y` is in range. -/
local macro "shift_tac" x:ident y:ident w:ident "[" op:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic| (
  cases $x:ident with
  | poison => cases $y:ident <;> simp [shiftAmount, $op, Id.run, Data.LLVM.Int.poison_isRefinedBy]
  | val $x:ident =>
    cases $y:ident with
    | poison => simp [shiftAmount, $op, Id.run, Data.LLVM.Int.poison_isRefinedBy]
    | val $y:ident =>
      rw [shiftAmount_val]
      by_cases h : ($y).toNat < $w
      · simp only [h, ite_true]
        exact Data.LLVM.Int.isRefinedBy_refl _
      · simp [h, $op, Id.run, ge_of_not_lt h, allOnes_ge, Data.LLVM.Int.poison_isRefinedBy]))

private theorem shl_shiftAmount {w : Nat} (x y : Data.LLVM.Int w) (n u : Bool) :
    x.shl y n u ⊒ x.shl (shiftAmount w y) n u := by
  shift_tac x y w [Data.LLVM.Int.shl]

private theorem lshr_shiftAmount {w : Nat} (x y : Data.LLVM.Int w) (e : Bool) :
    x.lshr y e ⊒ x.lshr (shiftAmount w y) e := by
  shift_tac x y w [Data.LLVM.Int.lshr]

private theorem ashr_shiftAmount {w : Nat} (x y : Data.LLVM.Int w) (e : Bool) :
    x.ashr y e ⊒ x.ashr (shiftAmount w y) e := by
  shift_tac x y w [Data.LLVM.Int.ashr]

private theorem sshlSat_shiftAmount {w : Nat} (x y : Data.LLVM.Int w) :
    x.sshlSat y ⊒ x.sshlSat (shiftAmount w y) := by
  shift_tac x y w [Data.LLVM.Int.sshlSat]

private theorem ushlSat_shiftAmount {w : Nat} (x y : Data.LLVM.Int w) :
    x.ushlSat y ⊒ x.ushlSat (shiftAmount w y) := by
  shift_tac x y w [Data.LLVM.Int.ushlSat]

/-- `g_abs` is `llvm.intr.abs` without `is_int_min_poison`, which only adds poison. -/
private theorem abs_drop_int_min_poison {w : Nat} (x : Data.LLVM.Int w) (b : Bool) :
    x.abs b ⊒ x.abs false := by
  cases x <;> cases b <;> simp [Data.LLVM.Int.abs, Id.run, Data.LLVM.Int.poison_isRefinedBy, Data.LLVM.Int.isRefinedBy_refl, pure]
  all_goals split <;> simp [Data.LLVM.Int.poison_isRefinedBy, Data.LLVM.Int.isRefinedBy_refl]

/-- gMIR reduces the funnel shift amount modulo the width, as the funnel shift itself does. -/
private theorem fshl_funnelShiftAmount {w : Nat} (a b c : Data.LLVM.Int w) :
    a.fshl b c ⊒ a.fshl b (Data.GMIR.funnelShiftAmount w c) := by
  cases a <;> cases b <;> cases c <;>
    simp [Data.LLVM.Int.fshl, Data.GMIR.funnelShiftAmount, Id.run, Data.LLVM.Int.poison_isRefinedBy, Data.LLVM.Int.isRefinedBy_refl]
  rename_i a b c
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact BitVec.of_length_zero.trans BitVec.of_length_zero.symm
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hw) (Nat.le_of_lt Nat.lt_two_pow_self)),
      Nat.mod_mod]
    exact Data.LLVM.Int.isRefinedBy_refl _

private theorem fshr_funnelShiftAmount {w : Nat} (a b c : Data.LLVM.Int w) :
    a.fshr b c ⊒ a.fshr b (Data.GMIR.funnelShiftAmount w c) := by
  cases a <;> cases b <;> cases c <;>
    simp [Data.LLVM.Int.fshr, Data.GMIR.funnelShiftAmount, Id.run, Data.LLVM.Int.poison_isRefinedBy, Data.LLVM.Int.isRefinedBy_refl]
  rename_i a b c
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact BitVec.of_length_zero.trans BitVec.of_length_zero.symm
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hw) (Nat.le_of_lt Nat.lt_two_pow_self)),
      Nat.mod_mod]
    exact Data.LLVM.Int.isRefinedBy_refl _



/-! ## Integers and pointers -/

theorem add_valid : Puddle.CTree.Pattern.Valid (lowerBinop .add .g_add) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem sub_valid : Puddle.CTree.Pattern.Valid (lowerBinop .sub .g_sub) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem icmp_valid : Puddle.CTree.Pattern.Valid (lowerBinop .icmp .g_icmp) := by
  simpToGMIRSemantics verified icmp_resultType_of_verified
  normalizeToGMIRValid

theorem select_valid : Puddle.CTree.Pattern.Valid lowerSelect := by
  proveToGMIRValid using select_selectNonzero

theorem sext_valid : Puddle.CTree.Pattern.Valid (lowerIntegerCast .sext .g_sext) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem zext_valid : Puddle.CTree.Pattern.Valid (lowerIntegerCast .zext .g_zext) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem trunc_valid : Puddle.CTree.Pattern.Valid (lowerIntegerCast .trunc .g_trunc) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem and_valid : Puddle.CTree.Pattern.Valid (lowerBinop .and .g_and) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem or_valid : Puddle.CTree.Pattern.Valid (lowerBinop .or .g_or) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem xor_valid : Puddle.CTree.Pattern.Valid (lowerBinop .xor .g_xor) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem shl_valid : Puddle.CTree.Pattern.Valid (lowerBinop .shl .g_shl) := by
  proveToGMIRValid using shl_shiftAmount

theorem lshr_valid : Puddle.CTree.Pattern.Valid (lowerBinop .lshr .g_lshr) := by
  proveToGMIRValid using lshr_shiftAmount

theorem ashr_valid : Puddle.CTree.Pattern.Valid (lowerBinop .ashr .g_ashr) := by
  proveToGMIRValid using ashr_shiftAmount

theorem mul_valid : Puddle.CTree.Pattern.Valid (lowerBinop .mul .g_mul) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem sdiv_valid : Puddle.CTree.Pattern.Valid (lowerBinop .sdiv .g_sdiv) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem udiv_valid : Puddle.CTree.Pattern.Valid (lowerBinop .udiv .g_udiv) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem srem_valid : Puddle.CTree.Pattern.Valid (lowerBinop .srem .g_srem) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem urem_valid : Puddle.CTree.Pattern.Valid (lowerBinop .urem .g_urem) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem smulh_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__smulh .g_smulh) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem umulh_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__umulh .g_umulh) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem bswap_valid : Puddle.CTree.Pattern.Valid (lowerUnop .intr__bswap .g_bswap id) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem bitreverse_valid :
    Puddle.CTree.Pattern.Valid (lowerUnop .intr__bitreverse .g_bitreverse id) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem smax_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__smax .g_smax) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem smin_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__smin .g_smin) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem umax_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__umax .g_umax) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem umin_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__umin .g_umin) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

/-- Valid vacuously: `llvm.intr.scmp` has no semantics in the interpreter. -/
theorem scmp_valid : Puddle.CTree.Pattern.Valid (lowerThreeWayCmp .intr__scmp .g_scmp) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

/-- Valid vacuously: `llvm.intr.ucmp` has no semantics in the interpreter. -/
theorem ucmp_valid : Puddle.CTree.Pattern.Valid (lowerThreeWayCmp .intr__ucmp .g_ucmp) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem abs_valid : Puddle.CTree.Pattern.Valid (lowerUnop .intr__abs .g_abs fun _ => ()) := by
  proveToGMIRValid using abs_drop_int_min_poison

theorem fshl_valid : Puddle.CTree.Pattern.Valid (lowerFunnelShift .intr__fshl .g_fshl) := by
  proveToGMIRValid using fshl_funnelShiftAmount

theorem fshr_valid : Puddle.CTree.Pattern.Valid (lowerFunnelShift .intr__fshr .g_fshr) := by
  proveToGMIRValid using fshr_funnelShiftAmount

theorem saddsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__sadd__sat .g_saddsat) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem uaddsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__uadd__sat .g_uaddsat) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem ssubsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__ssub__sat .g_ssubsat) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem usubsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__usub__sat .g_usubsat) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem sshlsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__sshl__sat .g_sshlsat) := by
  proveToGMIRValid using sshlSat_shiftAmount

theorem ushlsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__ushl__sat .g_ushlsat) := by
  proveToGMIRValid using ushlSat_shiftAmount

theorem ctlz_valid : Puddle.CTree.Pattern.Valid
    (lowerUnop .intr__ctlz .g_ctlz (fun _ => ()) (!·.is_zero_poison)) := by
  proveToGMIRValid verified ctlz_types_of_verified with countCloser

theorem cttz_valid : Puddle.CTree.Pattern.Valid
    (lowerUnop .intr__cttz .g_cttz (fun _ => ()) (!·.is_zero_poison)) := by
  proveToGMIRValid verified cttz_types_of_verified with countCloser

theorem ctlz_zero_poison_valid : Puddle.CTree.Pattern.Valid
    (lowerUnop .intr__ctlz .g_ctlz_zero_poison (fun _ => ()) (·.is_zero_poison)) := by
  proveToGMIRValid verified ctlz_types_of_verified with countCloser

theorem cttz_zero_poison_valid : Puddle.CTree.Pattern.Valid
    (lowerUnop .intr__cttz .g_cttz_zero_poison (fun _ => ()) (·.is_zero_poison)) := by
  proveToGMIRValid verified cttz_types_of_verified with countCloser

theorem ctpop_valid : Puddle.CTree.Pattern.Valid (lowerUnop .intr__ctpop .g_ctpop id) := by
  proveToGMIRValid verified ctpop_types_of_verified with countCloser

theorem constant_valid : Puddle.CTree.Pattern.Valid lowerIntegerConstant := by
  proveToGMIRValid with
    cases h : (‹propertiesOf (OpCode.llvm Llvm.mlir__constant)›).value <;>
      simp_all [puddle, RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy_refl]

theorem zero_valid : Puddle.CTree.Pattern.Valid lowerZero := by
  proveToGMIRValid with
    simp [puddle, RuntimeValue.isRefinedBy]
    first
      | (simp only [IntegerAttr.ofInt, IntegerAttr.normalizeValue]; split <;> simp [Data.LLVM.Int.isRefinedBy_refl]; done)
      | (simp [Data.LLVM.Ptr.null, Data.Pointer.null, MemoryState.ptrFromInt, MemoryState.decode,
          IntegerAttr.ofInt, IntegerAttr.normalizeValue])

theorem poison_valid : Puddle.CTree.Pattern.Valid lowerPoison := by
  proveToGMIRValid with
    first
      | (simp [Data.LLVM.Int.mlir_poison]; done)
      | (exact Data.LLVM.Int.poison_isRefinedBy _)
      | (simp [LLT.ofType?] at *; done)

/-- Valid vacuously: `llvm.mlir.undef` has no semantics in the interpreter. -/
theorem undef_valid : Puddle.CTree.Pattern.Valid lowerUndef := by
  simpToGMIRSemantics

theorem freeze_valid : Puddle.CTree.Pattern.Valid lowerIntegerFreeze := by
  simpToGMIRSemantics
  normalizeToGMIRValid
  all_goals intros
  rename_i value
  cases value
  · simp [RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy_refl]
  · simp [CTree.choose_def, CTree.tau_def, Functor.map, _root_.CTree.CTree.bind_tau,
      RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy_refl]
    exact fun bits => ⟨bits, Data.LLVM.Int.isRefinedBy_refl _⟩

theorem ptrtoint_valid : Puddle.CTree.Pattern.Valid lowerPtrToInt := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

theorem inttoptr_valid : Puddle.CTree.Pattern.Valid lowerIntToPtr := by
  simpToGMIRSemantics
  normalizeToGMIRValid

theorem addressof_valid : Puddle.CTree.Pattern.Valid lowerAddressof := by
  proveToGMIRValid with
    generalize MemoryState.pointerToGlobal _ _ = global
    cases global <;> simp [RuntimeValue.isRefinedBy, RuntimeValue.arrayIsRefinedBy_refl,
      MemoryState.isRefinedBy_refl, ControlFlowAction.optionIsRefinedBy]

/-! ## Bytes

gMIR has no bytes: a byte operation is translated on the integer of the byte's bits, between
`builtin.unrealized_conversion_cast`s. The cast to the integer chooses the poison bits of the byte
(`freezeByteWith`), and is poison only if every bit is. -/

/-- The integer a byte casts to when the poison bits of `b` are frozen to `bits`: poison if every
bit of `b` is (see `Builtin.byteToIntCTree`). -/
def freezeByteWith {w : Nat} (b : Data.LLVM.Byte w) (bits : BitVec w) : Data.LLVM.Int w :=
  if b.poison = BitVec.allOnes w then .poison else .val (b.val ||| (b.poison &&& bits))

/-- An integer cast to a byte and back is unchanged, at a nonzero width, whatever bits the cast
back chooses. -/
private theorem freezeByteWith_fromInt {w : Nat} (h : 0 < w) (x : Data.LLVM.Int w) (bits : BitVec w) :
    freezeByteWith (Data.LLVM.Byte.fromInt x) bits = x := by
  cases x <;> simp [freezeByteWith, Data.LLVM.Byte.fromInt, Data.LLVM.Int.isPoison] <;> grind

/-- A target that casts a byte to an integer simulates the source whatever bits it chooses. -/
@[local simp] theorem sim_bind_map_byteToIntCTree_left {X Y Z : Type} {RR : Y → Z → Prop}
    {w : Nat} (b : Data.LLVM.Byte w) (f : Data.LLVM.Int w → X) (k : X → FunctionTree Y) (u : FunctionTree Z) :
    Sim RR (CTree.bind (f <$> Builtin.byteToIntCTree b) k) u ↔
      ∀ bits, Sim RR (k (f (freezeByteWith b bits))) u := by
  unfold Builtin.byteToIntCTree freezeByteWith
  split <;> simp [CTree.choose_def, CTree.tau_def, Functor.map, Data.LLVM.Byte.fillPoison]

/-- A source that casts a byte to an integer simulates a value it can choose bits for. -/
@[local simp] theorem sim_pure_map_byteToIntCTree_right {X Y : Type} {RR : X → Y → Prop}
    {w : Nat} (b : Data.LLVM.Byte w) (f : Data.LLVM.Int w → Y) (x : X) :
    Sim RR (pure x : FunctionTree X) (f <$> Builtin.byteToIntCTree b) ↔
      ∃ bits, RR x (f (freezeByteWith b bits)) := by
  unfold Builtin.byteToIntCTree freezeByteWith
  split <;> simp [CTree.choose_def, CTree.tau_def, Functor.map, Data.LLVM.Byte.fillPoison]

/-- The integer type of a byte type. -/
@[local simp] theorem intOfByte_of (b : LLVM.ByteType) :
    (TypeAttr.of LLVM.ByteType b).intOfByte? = some (IntegerType.signless b.bitwidth) := by
  simp [TypeAttr.intOfByte?, TypeAttr.cast?, Attribute.cast?, TypeAttr.of, Attribute.of, IsAttr.inject,
    IsAttr.project,
    -Attribute.integerType_eq_of]

/-- The int/byte round trip: an integer type and a byte type of the same nonzero width. -/
@[local simp] theorem isIntToByteRoundTrip_iff (a b : TypeAttr) :
    isIntToByteRoundTrip a b = true ↔
      ∃ i, a.val = .integerType i ∧ ∃ bt, b.val = .byteType bt ∧ i.bitwidth = bt.bitwidth ∧
        0 < i.bitwidth := by
  rcases a with ⟨a, _⟩
  rcases b with ⟨b, _⟩
  cases a <;> cases b <;> simp [isIntToByteRoundTrip, -Attribute.integerType_eq_of]

/-- Only an integer of its width conforms to a type whose attribute is an integer type. -/
theorem conforms_of_val_integerType {v : RuntimeValue} {t : TypeAttr} {i : IntegerType}
    (h : t.val = .integerType i) :
    v.Conforms t ↔ (match v with | .int bw _ => i.bitwidth = bw | _ => False) := by
  rcases t with ⟨attr, _⟩
  subst h
  cases v <;> simp [RuntimeValue.Conforms]

theorem byte_poison_valid : Puddle.CTree.Pattern.Valid lowerBytePoison := by
  simpToGMIRSemantics
  normalizeToGMIRValid

attribute [local simp] conforms_of_val_integerType in
theorem round_trip_valid :
    Puddle.CTree.Pattern.Valid (reconcilePairingCast isIntToByteRoundTrip) := by
  proveToGMIRValid with
    exact ⟨0, by rw [freezeByteWith_fromInt ‹0 < _›]; exact Data.LLVM.Int.isRefinedBy_refl _⟩

/-! ## Patterns whose validity is not proved

Each has a proof in #2082 for a variant of the pattern, or is not valid as stated. -/

/-- TODO: not valid as stated. The translation keeps the `nsw`/`nuw` flags of the `llvm.trunc`,
which LLVM ignores on bytes: with a flag set, `g_trunc` of the frozen integer can be poison where
the byte `trunc` is defined. #2082 drops the flags in the pattern and proves it with
`byte_trunc_frozen`. -/
theorem byte_trunc_valid : Puddle.CTree.Pattern.Valid (lowerUnaryByteOp .trunc .g_trunc) := by
  sorry

/-- TODO: not valid as stated on a byte of no bits, which casts to a poison integer while
`llvm.bitcast` yields its value. The verifier rejects `i0`, but there is no `Verified` lemma for
`llvm.bitcast` to get it from `IsFromVerifiedOp`; #2082 adds `0 < width` to `isByteIntBitcast` and
proves the pattern with `byte_toInt_frozen`. -/
theorem byte_int_bitcast_valid : Puddle.CTree.Pattern.Valid lowerByteIntBitcast := by
  sorry

/-- TODO: not valid as stated on an all-poison byte: it becomes a poison integer, so the shift can
no longer move defined zero bits in. `shl` of the all-poison `b8` by one is `0b???????0`, while its
translation is `0b????????`. Whether a byte is entirely poison is a property of the value, which no
matcher can check (#2082 proves the other bytes, `byte_shl_frozen`). -/
theorem byte_shl_valid : Puddle.CTree.Pattern.Valid (lowerByteShift .shl .g_shl) := by
  sorry

/-- TODO: not valid as stated on an all-poison byte, as `byte_shl_valid` (`byte_lshr_frozen` in
#2082). -/
theorem byte_lshr_valid : Puddle.CTree.Pattern.Valid (lowerByteShift .lshr .g_lshr) := by
  sorry

/-- TODO: port from #2082 (`load_valid`, with `llvmLoad_i8` … `llvmLoad_i64` and `llvmLoad_ptr`
of `Remaining.lean`). That proof predates the `i1` loads `memOperand?` now accepts: its
`loadMemOperand?_some` is itself a `sorry` there, and it needs a lemma for the `i1` load. -/
theorem load_valid : Puddle.CTree.Pattern.Valid lowerLoad_pattern := by
  sorry

/-- TODO: prove. Not proved in #2082 either. -/
theorem store_valid : Puddle.CTree.Pattern.Valid lowerStore_pattern := by
  sorry

/-- TODO: not provable as stated. The size of the stack object is computed from the IR
(`staticAllocaProperties?` under `MatchProg.inspectOperation`), which `Pattern.Valid` quantifies
over, so nothing ties the object to the allocation. #2082 restructures the pattern to match the
constant count (`lowerStaticAllocaOf`) and proves its four instances. -/
theorem static_alloca_valid : Puddle.CTree.Pattern.Valid lowerStaticAlloca_pattern := by
  sorry

end Veir.LLVMToGMIR.CTreeProofs
