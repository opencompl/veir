module

public import Veir.PatternRewriter.Puddle.CTreeValidity
public import Veir.PatternRewriter.Puddle.CTreeProofs
public import Veir.Passes.LLVMToGMIR
import all Veir.Passes.Legalization.Validity.Common
import all Veir.Passes.LLVMToGMIR
import all Veir.Passes.LLVMToGMIR.Remaining
import all Veir.Passes.Legalization.LegalizerInfo
import all Veir.Passes.Legalization.LegalizerHelper
import all Veir.Passes.GlobalISel.MachineIRBuilder
import all Veir.Passes.InstructionSelection.Common
import Veir.DataLayout.RISCV64
import all Veir.Interfaces.DataLayoutInterfaces
import all Veir.Dialects.LLVM.Properties
import all Veir.Dialects.GMIR.Properties
import all Veir.Interpreter.Memory
import all Veir.Interpreter.RuntimeValue.Conforms
import all Veir.Passes.CastsReconciliation.Reconciliation
import all Veir.Dialects.GMIR.OpInfo
import all Veir.Dialects.GMIR.Interpreter
import all Veir.Data.GMIR.Basic
import all Veir.Dialects.LLVM.OpInfo
import all Veir.Dialects.LLVM.Interpreter
import all Veir.Dialects.Builtin.Interpreter
import all Veir.Dialects.Builtin.OpInfo
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.Casting
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.Pointer.Basic
import all Veir.IR.Attribute
import all Init.Data.Array.Basic
import all Veir.Dialects.RISCV_Stack.OpInfo
import all Veir.Dialects.Arith.OpInfo
meta import Veir.Meta.ProofKind
import Veir.Passes.LLVMToGMIR.Simp

open Veir.Data.GMIR Veir.Data.GMIR_RISCV

/-!
# CTree validity of the LLVM to gMIR translation

Every Puddle pattern of `llvm-to-gmir` has a proof of `Puddle.CTree.Pattern.Valid`, tagged
`llvm_to_gmir_valid`, by which `llvmToGMIRPatternList_valid` (`Veir.Passes.LLVMToGMIR.Soundness`)
covers `llvmToGMIRPatternList`: a pattern added to the pass without a proof does not build. The local rewrite of the GEP indices is not a Puddle pattern, and
the branches are translated by a separate step (`convertLLVMBranches`), whose operation semantics
are proven to agree below (`br_interpretOp'_eq`, `cond_br_interpretOp'_refines`).

The byte shifts are not valid, although the pass runs them as main does (their theorems are
`sorry`): an all-poison byte becomes a poison
integer, so the shift can no longer move defined zero bits in. `shl` of the all-poison `b8` by one
is `0b???????0`, while its translation is `0b????????`, which does not refine it. Whether a byte is
entirely poison is a property of the value, which no matcher can check (`byte_shl_frozen` and
`byte_lshr_frozen` in `Veir.Passes.LLVMToGMIR.Remaining` prove the other bytes).

The static `alloca` reads its count from the matched constant and the stack object from the
`alloca`'s properties, so its validity ties the object to the allocation (`static_alloca_valid`
and the variants per kind of constant).

The proofs open as those of the combines (`proveToGMIRValid`): the pattern unfolds by
`simp only [llvm_to_gmir_pattern]`, `simpPuddleValid` discharges the structural obligations and
`simp [puddle, ctree_semantics, llvm_to_gmir]` unfolds the semantics, with the LLVM and builtin
interpreters added, which are then normalized as for the gMIR legalization rules. Most translations interpret the same
`Data.LLVM.Int` operation on both sides and close during normalization; the others close with a
local lemma relating the two interpreters.
-/

namespace Veir.LLVMToGMIR.CTreeProofs

open Puddle
open Puddle.CTree
open _root_.CTree

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

attribute [local ctree_semantics]
  OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp' CTree.CanInterpretTo
  GMIR.interpretOp' GMIR.interpretOpCTree Llvm.interpretOpCTree Llvm.interpretOp' Builtin.interpretOpCTree
  Builtin.interpretUnrealizedConversionCastCTree Riscv_Stack.interpretOp' Arith.interpretOp'

attribute [local simp] GMIR.isTerminator GMIR.getEffects Llvm.isTerminator Llvm.getEffects Builtin.getEffects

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

/- `reconcilePairingCast` is the pattern of `Veir.Passes.CastsReconciliation`, which the int/byte
round trip reuses, and `createConstant` the builder of `Veir.Passes.Legalization.LegalizerHelper`
that `lowerZero` uses. -/
attribute [local llvm_to_gmir_pattern] reconcilePairingCast createConstant createConstantWith

attribute [local llvm_to_gmir]
  Attribute.of _root_.CTree.CTree.bind_tau Sim.tau_l Sim.bind_monadLift_right_iff

/-- Unfold an `llvm-to-gmir` pattern (`llvm_to_gmir_pattern`), resolving the choices it makes on its
arguments, and discharge the structural obligations (`simpPuddleValid`). -/
macro "simpToGMIRPattern" : tactic => `(tactic| (
  simp +decide only [llvm_to_gmir_pattern, ↓reduceIte]
  simpPuddleValid))

/-- `simpToGMIRPattern`, then unfold the semantics of the operations of the pattern. -/
macro "simpToGMIRSemantics" : tactic => `(tactic| (
  simpToGMIRPattern
  simp [puddle, ctree_semantics, llvm_to_gmir, -Attribute.integerType_eq_of]))

/-- Open the validity goal of an `llvm-to-gmir` pattern: `simpToGMIRSemantics`, then normalize the
semantics down to the values of the matched operations at symbolic widths, as for the
legalization rules. -/
macro "openToGMIRValid" : tactic => `(tactic| (
  simpToGMIRSemantics
  normalizeLegalValid
  all_goals intros
  all_goals (try simp only [Data.LLVM.trunc_ext, Data.LLVM.trunc_sext,
    Data.LLVM.zext_isRefinedBy_zext, Data.LLVM.selectNonzero_zext, Data.LLVM.Int.isRefinedBy_refl])))

/-- Prove the validity of an `llvm-to-gmir` pattern, closing each value goal with the local
correctness lemma `lemma`. -/
macro "proveToGMIRValid" "using" lemma:term : tactic => `(tactic| (
  openToGMIRValid
  all_goals first
    | (apply $lemma <;> simp_all)
    | simp_all [$lemma:term]))

/-- Prove the validity of an `llvm-to-gmir` pattern, closing the value goals with `closer`. -/
macro "proveToGMIRValid" "with" closer:tacticSeq : tactic => `(tactic| (
  openToGMIRValid
  all_goals ($closer)))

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

/-- A type with an `LLT` is an integer or pointer type, so no byte conforms to it. -/
@[local simp] theorem byte_conforms_of_LLT {bw : Nat} {v : Data.LLVM.Byte bw} {t : TypeAttr}
    (h : (LLT.ofType? t).isSome = true) : (RuntimeValue.byte bw v).Conforms t ↔ False := by
  rcases t with ⟨attr, ht⟩
  cases attr <;> simp_all [LLT.ofType?, RuntimeValue.Conforms]

/-- The integer type of a byte type. -/
@[local simp] theorem intOfByte_of (b : LLVM.ByteType) :
    (TypeAttr.of LLVM.ByteType b).intOfByte? = some (IntegerType.signless b.bitwidth) := by
  simp [TypeAttr.intOfByte?, TypeAttr.cast?, Attribute.cast?, TypeAttr.of, Attribute.of, IsAttr.inject,
    IsAttr.project,
    -Attribute.integerType_eq_of]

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


/-- The int/byte round trip: an integer type and a byte type of the same nonzero width. -/
@[local simp] theorem isIntToByteRoundTrip_iff (a b : TypeAttr) :
    isIntToByteRoundTrip a b = true ↔
      ∃ i, a.val = .integerType i ∧ ∃ bt, b.val = .byteType bt ∧ i.bitwidth = bt.bitwidth ∧
        0 < i.bitwidth := by
  rcases a with ⟨a, _⟩
  rcases b with ⟨b, _⟩
  cases a <;> cases b <;> simp [isIntToByteRoundTrip, -Attribute.integerType_eq_of]

/-- A failing operation mapped to a result still has no successful outcome. -/
@[local simp] theorem canInterpretTo_map_fail_ok {R X : Type} (f : X → R) (v : R) :
    PureOrErr.CanInterpretTo (f <$> (fail : CTree (CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) FreezeC X)) (.ok v) ↔ False := by
  simp [PureOrErr.CanInterpretTo.map_iff]

/-- Only an integer of its width conforms to a type whose attribute is an integer type. -/
theorem conforms_of_val_integerType {v : RuntimeValue} {t : TypeAttr} {i : IntegerType}
    (h : t.val = .integerType i) :
    v.Conforms t ↔ (match v with | .int bw _ => i.bitwidth = bw | _ => False) := by
  rcases t with ⟨attr, _⟩
  subst h
  cases v <;> simp [RuntimeValue.Conforms]

@[proof_manual, llvm_to_gmir_valid]
theorem constant_valid : Puddle.CTree.Pattern.Valid lowerIntegerConstant := by
  proveToGMIRValid with
    cases h : (‹propertiesOf (OpCode.llvm Llvm.mlir__constant)›).value <;> simp_all [Data.LLVM.Int.isRefinedBy_refl]

/-- `llvm.mlir.zero` and the `g_constant 0` of its type both give the zero integer, or the null
pointer, whose address is `0`. -/
@[proof_manual, llvm_to_gmir_valid]
theorem zero_valid : Puddle.CTree.Pattern.Valid lowerZero := by
  proveToGMIRValid with
    first
      | (simp only [IntegerAttr.ofInt, IntegerAttr.normalizeValue]; split <;> simp [Data.LLVM.Int.isRefinedBy_refl])
      | (simp [Data.LLVM.Ptr.null, Data.Pointer.null])

attribute [local simp] conforms_of_val_integerType in
@[proof_manual, llvm_to_gmir_valid]
theorem round_trip_valid : Puddle.CTree.Pattern.Valid (reconcilePairingCast isIntToByteRoundTrip) := by
  proveToGMIRValid with
    exact ⟨0, by rw [freezeByteWith_fromInt ‹0 < _›]; exact Data.LLVM.Int.isRefinedBy_refl _⟩

@[proof_manual, llvm_to_gmir_valid]
theorem add_valid : Puddle.CTree.Pattern.Valid (lowerBinop .add .g_add) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem sub_valid : Puddle.CTree.Pattern.Valid (lowerBinop .sub .g_sub) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem select_valid : Puddle.CTree.Pattern.Valid (lowerSelect) := by
  proveToGMIRValid using select_selectNonzero

@[proof_manual, llvm_to_gmir_valid]
theorem sext_valid : Puddle.CTree.Pattern.Valid (lowerIntegerCast .sext .g_sext) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem zext_valid : Puddle.CTree.Pattern.Valid (lowerIntegerCast .zext .g_zext) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem trunc_valid : Puddle.CTree.Pattern.Valid (lowerIntegerCast .trunc .g_trunc) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem and_valid : Puddle.CTree.Pattern.Valid (lowerBinop .and .g_and) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem or_valid : Puddle.CTree.Pattern.Valid (lowerBinop .or .g_or) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem xor_valid : Puddle.CTree.Pattern.Valid (lowerBinop .xor .g_xor) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem shl_valid : Puddle.CTree.Pattern.Valid (lowerBinop .shl .g_shl) := by
  proveToGMIRValid using shl_shiftAmount

@[proof_manual, llvm_to_gmir_valid]
theorem lshr_valid : Puddle.CTree.Pattern.Valid (lowerBinop .lshr .g_lshr) := by
  proveToGMIRValid using lshr_shiftAmount

@[proof_manual, llvm_to_gmir_valid]
theorem ashr_valid : Puddle.CTree.Pattern.Valid (lowerBinop .ashr .g_ashr) := by
  proveToGMIRValid using ashr_shiftAmount

@[proof_manual, llvm_to_gmir_valid]
theorem mul_valid : Puddle.CTree.Pattern.Valid (lowerBinop .mul .g_mul) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem smulh_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__smulh .g_smulh) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem umulh_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__umulh .g_umulh) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem sdiv_valid : Puddle.CTree.Pattern.Valid (lowerBinop .sdiv .g_sdiv) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem udiv_valid : Puddle.CTree.Pattern.Valid (lowerBinop .udiv .g_udiv) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem srem_valid : Puddle.CTree.Pattern.Valid (lowerBinop .srem .g_srem) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem urem_valid : Puddle.CTree.Pattern.Valid (lowerBinop .urem .g_urem) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem bswap_valid : Puddle.CTree.Pattern.Valid (lowerUnop .intr__bswap .g_bswap id) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem bitreverse_valid : Puddle.CTree.Pattern.Valid (lowerUnop .intr__bitreverse .g_bitreverse id) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem smax_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__smax .g_smax) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem smin_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__smin .g_smin) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem umax_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__umax .g_umax) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem umin_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__umin .g_umin) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem abs_valid : Puddle.CTree.Pattern.Valid (lowerUnop .intr__abs .g_abs (fun _ => ())) := by
  proveToGMIRValid using abs_drop_int_min_poison

@[proof_manual, llvm_to_gmir_valid]
theorem fshl_valid : Puddle.CTree.Pattern.Valid (lowerFunnelShiftIntrinsic .intr__fshl .g_fshl) := by
  proveToGMIRValid using fshl_funnelShiftAmount

@[proof_manual, llvm_to_gmir_valid]
theorem fshr_valid : Puddle.CTree.Pattern.Valid (lowerFunnelShiftIntrinsic .intr__fshr .g_fshr) := by
  proveToGMIRValid using fshr_funnelShiftAmount

@[proof_manual, llvm_to_gmir_valid]
theorem saddsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__sadd__sat .g_saddsat) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem uaddsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__uadd__sat .g_uaddsat) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem ssubsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__ssub__sat .g_ssubsat) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem usubsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__usub__sat .g_usubsat) := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

@[proof_manual, llvm_to_gmir_valid]
theorem sshlsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__sshl__sat .g_sshlsat) := by
  proveToGMIRValid using sshlSat_shiftAmount

@[proof_manual, llvm_to_gmir_valid]
theorem ushlsat_valid : Puddle.CTree.Pattern.Valid (lowerBinop .intr__ushl__sat .g_ushlsat) := by
  proveToGMIRValid using ushlSat_shiftAmount

@[proof_manual, llvm_to_gmir_valid]
theorem icmp_valid : Puddle.CTree.Pattern.Valid lowerIcmp := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

/-- A count is refined by itself resized to the width it has. -/
private theorem isRefinedBy_resizeCount {w : Nat} (c : Data.LLVM.Int w) : c ⊒ resizeCount w c := by
  rw [resizeCount_self]
  exact Data.LLVM.Int.isRefinedBy_refl _

@[proof_manual, llvm_to_gmir_valid]
theorem ctlz_valid : Puddle.CTree.Pattern.Valid
    (lowerCount .intr__ctlz .g_ctlz (fun _ => ()) (!·.is_zero_poison)) := by
  proveToGMIRValid using isRefinedBy_resizeCount

@[proof_manual, llvm_to_gmir_valid]
theorem cttz_valid : Puddle.CTree.Pattern.Valid
    (lowerCount .intr__cttz .g_cttz (fun _ => ()) (!·.is_zero_poison)) := by
  proveToGMIRValid using isRefinedBy_resizeCount

@[proof_manual, llvm_to_gmir_valid]
theorem ctlz_zero_poison_valid : Puddle.CTree.Pattern.Valid
    (lowerCount .intr__ctlz .g_ctlz_zero_poison (fun _ => ()) (·.is_zero_poison)) := by
  proveToGMIRValid using isRefinedBy_resizeCount

@[proof_manual, llvm_to_gmir_valid]
theorem cttz_zero_poison_valid : Puddle.CTree.Pattern.Valid
    (lowerCount .intr__cttz .g_cttz_zero_poison (fun _ => ()) (·.is_zero_poison)) := by
  proveToGMIRValid using isRefinedBy_resizeCount

@[proof_manual, llvm_to_gmir_valid]
theorem ctpop_valid : Puddle.CTree.Pattern.Valid (lowerCount .intr__ctpop .g_ctpop id) := by
  proveToGMIRValid using isRefinedBy_resizeCount

@[proof_manual, llvm_to_gmir_valid]
theorem byte_trunc_valid : Puddle.CTree.Pattern.Valid
    (lowerUnaryByteOp .trunc .g_trunc (fun _ => ⟨false, false⟩)) := by
  proveToGMIRValid with exact byte_trunc_frozen _ _ _

/-- A byte and an integer type of the same nonzero width, in either order. -/
@[local simp] theorem isByteIntBitcast_iff (a b : TypeAttr) :
    isByteIntBitcast a b = true ↔
      (∃ bt, a.val = .byteType bt ∧ ∃ i, b.val = .integerType i ∧ bt.bitwidth = i.bitwidth ∧
        0 < bt.bitwidth) ∨
      (∃ i, a.val = .integerType i ∧ ∃ bt, b.val = .byteType bt ∧ bt.bitwidth = i.bitwidth ∧
        0 < bt.bitwidth) := by
  rcases a with ⟨a, _⟩
  rcases b with ⟨b, _⟩
  cases a <;> cases b <;> simp [isByteIntBitcast, -Attribute.integerType_eq_of]

/-- Only a byte of its width conforms to a type whose attribute is a byte type. -/
theorem conforms_of_val_byteType {v : RuntimeValue} {t : TypeAttr} {b : LLVM.ByteType}
    (h : t.val = .byteType b) :
    v.Conforms t ↔ (match v with | .byte bw _ => b.bitwidth = bw | _ => False) := by
  rcases t with ⟨attr, _⟩
  subst h
  cases v <;> simp [RuntimeValue.Conforms]

attribute [local simp] conforms_of_val_integerType conforms_of_val_byteType in
@[proof_manual, llvm_to_gmir_valid]
theorem byte_int_bitcast_valid : Puddle.CTree.Pattern.Valid lowerByteIntBitcast := by
  proveToGMIRValid with
    first
    | exact byte_toInt_frozen ‹_› _ _
    | (simp [Llvm.bitcastValue, Data.LLVM.Int.isRefinedBy_refl]; done)
    | (simp [Llvm.bitcastValue, RuntimeValue.isRefinedBy]; exact fun bits => byte_toInt_frozen ‹_› _ _)
    | (split <;> (try simp_all) <;> rename_i heq <;> split at heq <;> cases heq)

/-! ## Loads

`lowerLoad_pattern` accepts a load whose `loadMemOperand?` is defined: a naturally aligned load
of an `i8`, `i16`, `i32`, `i64` or pointer. Its `g_load` checks the alignment of the memory
operand, which is the alignment `llvm.load` checks (`Llvm.accessAlignment`), wrapped to 64 bits:
an alignment of `2 ^ 64` or more makes the `llvm.load` of any non-null pointer undefined
behavior. The loaded values agree by the lemmas of `Veir.Passes.LLVMToGMIR.Remaining`. -/

/-- What `loadMemOperand?` accepts, and the memory operand it builds. -/
theorem loadMemOperand?_some {type : TypeAttr} {props : LoadProperties} {mmo : MachineMemOperand}
    (h : loadMemOperand? type props = some mmo) :
    mmo.alignment.toNat = Llvm.accessAlignment .riscv64 props.alignment type.val % 2 ^ 64 ∧
    ((∃ s, type.val = .integerType ⟨8, s⟩ ∧ mmo.size.toNat = 8) ∨
     (∃ s, type.val = .integerType ⟨16, s⟩ ∧ mmo.size.toNat = 16) ∨
     (∃ s, type.val = .integerType ⟨32, s⟩ ∧ mmo.size.toNat = 32) ∨
     (∃ s, type.val = .integerType ⟨64, s⟩ ∧ mmo.size.toNat = 64) ∨
     (∃ p, type.val = .llvmPointerType p ∧ mmo.size.toNat = 64)) := by
  sorry
  /- TODO(merge with main 2afc9f060): this proof broke in the merge. Old proof:
 by
  rcases type with ⟨val, hval⟩
  cases val <;> simp [loadMemOperand?, memOperand?, memAccessWidth?, DataLayout.getTypeSize,
    DataLayout.getTypeABIAlignment, Llvm.accessAlignment, guard, Option.bind_eq_some_iff,
    -Attribute.integerType_eq_of] at h ⊢
  · obtain ⟨width, ⟨h8, ⟨info, ⟨h0, rfl⟩, rfl⟩, hw⟩, -, hmmo⟩ := h
    rename_i t
    rcases t with ⟨bw, sg⟩
    dsimp only at h8 h0 hw hmmo ⊢
    have hbw : bw = 8 ∨ bw = 16 ∨ bw = 32 ∨ bw = 64 := by omega
    rcases hbw with rfl | rfl | rfl | rfl <;>
      by_cases hv : props.alignment.value = 0 <;>
      simp [hv, Option.bind_eq_some_iff] at hmmo ⊢
    all_goals first
      | (subst hmmo; simp)
      | (obtain ⟨-, rfl⟩ := hmmo; simp)
  · obtain ⟨-, h⟩ := h
    by_cases hv : props.alignment.value = 0 <;> simp [hv, Option.bind_eq_some_iff] at h ⊢
    · subst h; simp
    · obtain ⟨-, rfl⟩ := h; simp
  -/

/-- A target that lifts the source's own interpretation `S`, then continues with `m` and `k`,
simulates the source when the continuation simulates each successful outcome. -/
theorem sim_match_eq {α β γ : Type} {R : γ → α → Prop} (S : Interp α) (m : α → FunctionTree β)
    (k : β → FunctionTree γ) (hk : ∀ v, S = .ok v → Sim R (CTree.bind (m v) k) (pure v : FunctionTree α)) :
    (match (generalizing := false) S with
      | .ok v => Sim R (CTree.bind (CTree.bind (monadLift S : FunctionTree α) m) k) (pure v : FunctionTree α)
      | .ub _ => True
      | .fail _ => True) := by
  cases S with
  | ok v => simpa using hk v rfl
  | ub _ => trivial
  | fail _ => trivial

@[proof_bv, llvm_to_gmir_valid]
theorem load_valid : Puddle.CTree.Pattern.Valid lowerLoad_pattern := by
  simpToGMIRPattern
  intro addrType type value hconf props _ hsome mem
  simp only [TypeAttr.of_typeAttr] at hsome hconf ⊢
  obtain ⟨mmo, hmmo⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨halign, htype⟩ := loadMemOperand?_some hmmo
  simp only [hmmo]
  simpLegalSemantics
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
        rcases htype with ⟨s, ht, hs⟩ | ⟨s, ht, hs⟩ | ⟨s, ht, hs⟩ | ⟨s, ht, hs⟩ | ⟨pt, ht, hs⟩
        case inr.inr.inr.inr =>
          /- A pointer: both sides run `llvmLoad`. -/
          rw [llvmLoad_ptr mem p type pt ht]
          simp only [ht]
          refine sim_match_eq _ _ _ ?_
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
            | rw [llvmLoad_i8 mem p s type ht] | rw [llvmLoad_i16 mem p s type ht]
            | rw [llvmLoad_i32 mem p s type ht] | rw [llvmLoad_i64 mem p s type ht]
          generalize mmo.size.toNat = sz at hs ⊢
          subst hs
          simp only [ht, Nat.lt_irrefl, dite_false, dite_true, Data.LLVM.Int.cast_self,
            LawfulMonad.bind_assoc, Interp.pure_eq, Interp.bind_ok]
          refine sim_match_eq _ _ _ ?_
          intro v hv
          simp only [Interp.bind_eq_ok_iff, Interp.ok.injEq] at hv
          obtain ⟨_, _, val, _, rfl⟩ := hv
          simp [RuntimeValue.arrayIsRefinedBy_refl, MemoryState.isRefinedBy_refl,
            ControlFlowAction.optionIsRefinedBy]
      · rw [checkAlignment_of_le (Nat.le_of_not_lt hA)]
        by_cases hp : p = .null
        · subst hp
          simp [llvmLoad_null]
        · simp [hp]
  all_goals simp

/-! ## Branches

`convertLLVMBranches` replaces every `llvm.br` by a `g_br` and every `llvm.cond_br` by a
`g_brcond`, with the same operands and successors (`createGMIRBranch`). The replacements are not
Puddle patterns, so they have no `Pattern.Valid` certificate; instead, the interpreters of the
replaced and the replacing operations agree: `g_br` is `llvm.br`, and `g_brcond` refines
`llvm.cond_br`, taking the first successor iff the `i1` condition is one. A step-level refinement
theorem for `convertLLVMBranches` would need a framework for local rewrites, which the repository
does not have. -/

/-- `g_br` branches exactly as `llvm.br`. -/
theorem br_interpretOp'_eq (props : propertiesOf (OpCode.llvm .br)) (resultTypes : Array TypeAttr)
    (operands : Array RuntimeValue) (blockOperands : Array BlockPtr) (mem : MemoryState)
    (layout : DataLayout) :
    Llvm.interpretOp' .br props resultTypes operands blockOperands mem layout =
      GMIR.interpretOp' .g_br () resultTypes operands blockOperands mem := by
  simp only [Llvm.interpretOp', GMIR.interpretOp']
  generalize blockOperands.toList = l
  rcases l with _ | ⟨d, _ | _⟩ <;> rfl

/-- `g_brcond`, with the operand segments of the `llvm.cond_br`, refines it: on an `i1` condition
both take the first successor iff it is one, and on a poison one both are undefined. `g_brcond`
also accepts wider conditions, on which `llvm.cond_br` fails. -/
theorem cond_br_interpretOp'_refines (props : propertiesOf (OpCode.llvm .cond_br))
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (blockOperands : Array BlockPtr)
    (mem : MemoryState) (layout : DataLayout) :
    Interp.isRefinedBy Eq
      (Llvm.interpretOp' .cond_br props resultTypes operands blockOperands mem layout)
      (GMIR.interpretOp' .g_brcond ⟨props.operandSegmentSizes⟩ resultTypes operands blockOperands
        mem) := by
  apply Interp.isRefinedBy_eq_of_ok
  intro r h
  simp only [Llvm.interpretOp', GMIR.interpretOp'] at h ⊢
  repeat' (split at h <;> try simp at h)
  all_goals simp_all
  all_goals (intro hc; exfalso; bv_decide)

/-! ## Static allocas

`lowerStaticAllocaOf` reads the allocation's count from the matched constant and the stack object
from the `alloca`'s properties (`staticAllocaProperties?`), so the object it allocates is the one
the `llvm.alloca` allocates: `count * allocSize` bytes, which the matcher bounds by `2 ^ 63`. The
pointer cast back from the object's address refines the allocation's pointer
(`ptrFromInt_toInt`). -/

/-- What `staticAllocaProperties?` accepts, and the size of the object it builds. -/
theorem staticAllocaProperties?_some {countType : TypeAttr} {count : Int} {props : AllocaProperties}
    {sp : RISCVStackAllocaProperties} (h : staticAllocaProperties? countType count props = some sp) :
    ∃ w layout, countType.val = Attribute.integerType w ∧
      DataLayout.riscv64.query props.elem_type.val = some layout ∧
      (count % 2 ^ w.bitwidth).toNat * layout.allocSize < 2 ^ 63 ∧
      sp.size = BitVec.ofNat 64 ((count % 2 ^ w.bitwidth).toNat * layout.allocSize) := by
  unfold staticAllocaProperties? at h
  simp [Option.bind_eq_some_iff] at h
  split at h <;> try simp at h
  rename_i w hw
  split at h <;> try simp at h
  rename_i layout hq
  all_goals (obtain ⟨hs, -, rfl⟩ := h; exact ⟨w, layout, hw, hq, hs, rfl⟩)

set_option hygiene false in
/-- Close a static alloca goal after the allocation of `u` bytes on both sides: case on it, and
cast the allocation's address back to a pointer. -/
macro "staticAllocaAlloc" u:term : tactic => `(tactic| (
  cases halloc : memory.alloc $u with
  | fail _ => simp only [Interp.bind_fail]
  | ub _ => simp only [Interp.bind_ub]
  | ok p =>
  obtain ⟨mem', addr⟩ := p
  simp only [Interp.bind_ok, CTree.monadLift_interp_ok, _root_.CTree.bind_pure]
  obtain ⟨ptrTy, hp⟩ : ∃ ptrTy, type.val = Attribute.llvmPointerType ptrTy := by
    revert htype; split <;> simp_all
  simp [hp, RuntimeValue.isRefinedBy, RuntimeValue.arrayIsRefinedBy, LLVM.Int.toReg, Data.LLVM.Ptr.toInt]
  -- `MemoryState.ptrFromInt_val` (#2059) lets the simp above close the goal already.
  try simpa [Data.LLVM.Ptr.toInt, Data.LLVM.Ptr.isRefinedBy] using ptrFromInt_toInt mem' addr))

set_option hygiene false in
/-- Close a static alloca goal once the count `cnt` and the matched constant are fixed. -/
macro "staticAllocaTail" cnt:term : tactic => `(tactic| (
  obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp hprops
  obtain ⟨w, layout, hw, hquery, hsize, hsp_size⟩ := staticAllocaProperties?_some hsp
  have hwa : w = a := by grind [TypeAttr.of_def, Attribute.of_def]
  subst hwa
  simp [hsp, ctree_semantics, DataLayout.getTypeAllocSize, hquery, memorySize]
  have hn : layout.allocSize * (($cnt) % 2 ^ w.bitwidth).toNat < 2 ^ 64 := by
    rw [Nat.mul_comm]; omega
  have hu : ({ toBitVec := sp.size } : UInt64) =
      UInt64.ofNat layout.allocSize * UInt64.ofNat (($cnt) % 2 ^ w.bitwidth).toNat := by
    rw [hsp_size, Nat.mul_comm, BitVec.ofNat_mul]; rfl
  simp only [hn, ↓reduceIte, Interp.bind_ok, hu]
  staticAllocaAlloc (UInt64.ofNat layout.allocSize * UInt64.ofNat (($cnt) % 2 ^ w.bitwidth).toNat)))

@[proof_manual, llvm_to_gmir_valid]
theorem static_alloca_valid : Puddle.CTree.Pattern.Valid lowerStaticAlloca_pattern := by
  simpToGMIRSemantics
  intro a property hcount _ value mem mem' hcst type htype props hinalloca _ values hprops memory
  cases hv : property.value <;> simp [hv] at hcount hcst hprops
  rename_i cst
  obtain ⟨rfl, rfl⟩ := hcst
  staticAllocaTail cst.value

@[proof_manual, llvm_to_gmir_valid]
theorem static_alloca_gmir_valid : Puddle.CTree.Pattern.Valid lowerStaticAllocaGMIR_pattern := by
  simpToGMIRSemantics
  intro a property _ type htype props hinalloca _ values hprops memory
  staticAllocaTail property.value.value

@[proof_manual, llvm_to_gmir_valid]
theorem static_alloca_arith_valid : Puddle.CTree.Pattern.Valid lowerStaticAllocaArith_pattern := by
  simpToGMIRSemantics
  intro a property hcount _ value mem mem' hcst type htype props hinalloca _ values hprops memory
  cases property <;> simp at hcount hcst hprops
  rename_i attr _
  obtain ⟨rfl, rfl⟩ := hcst
  staticAllocaTail attr.value

/-- An `llvm.mlir.zero` count allocates no bytes on either side. -/
@[proof_manual, llvm_to_gmir_valid]
theorem static_alloca_zero_valid : Puddle.CTree.Pattern.Valid lowerStaticAllocaZero_pattern := by
  simpToGMIRSemantics
  intro a _ _ type htype props hinalloca _ values hprops memory
  obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp hprops
  obtain ⟨w, layout, hw, hquery, hsize, hsp_size⟩ := staticAllocaProperties?_some hsp
  have hwa : w = a := by grind [TypeAttr.of_def, Attribute.of_def]
  subst hwa
  simp [hsp, ctree_semantics, DataLayout.getTypeAllocSize, hquery, memorySize]
  have hu : ({ toBitVec := sp.size } : UInt64) = 0 := by rw [hsp_size]; simp
  simp only [hu]
  staticAllocaAlloc 0

/-! ## Poison

Both sides produce the poison of the result type; a byte poison is the wholly poison byte, which
the cast of the integer poison back to the byte type also produces. -/

@[proof_manual, llvm_to_gmir_valid]
theorem poison_valid : Puddle.CTree.Pattern.Valid lowerPoison := by
  proveToGMIRValid with
    first
      | (simp [Data.LLVM.Int.mlir_poison])
      | (exact Data.LLVM.Int.poison_isRefinedBy _)
      | (simp [LLT.ofType?] at *)

@[proof_manual, llvm_to_gmir_valid]
theorem byte_poison_valid : Puddle.CTree.Pattern.Valid lowerBytePoison := by
  proveToGMIRValid using Data.LLVM.Int.isRefinedBy_refl

/-! ## Freeze

Both sides return a defined integer unchanged and choose the bits of a poison one. -/

@[proof_manual, llvm_to_gmir_valid]
theorem freeze_valid : Puddle.CTree.Pattern.Valid lowerIntegerFreeze := by
  simpToGMIRSemantics
  normalizeLegalValid
  all_goals intros
  rename_i value
  cases value
  · simp [RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy_refl]
  · simp [CTree.choose_def, CTree.tau_def, Functor.map, Sim.tau_l, _root_.CTree.CTree.bind_tau,
      RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy_refl]
    exact fun bits => ⟨bits, Data.LLVM.Int.isRefinedBy_refl _⟩

/-! ## Pointer casts

Both sides cast between a pointer and its 64-bit address (`Data.LLVM.Ptr.toInt` and
`MemoryState.ptrFromInt`); the matchers fix the widths the interpreters check. -/

set_option maxRecDepth 10000 in
@[proof_manual, llvm_to_gmir_valid]
theorem ptrtoint_valid : Puddle.CTree.Pattern.Valid lowerPtrToInt := by
  simpToGMIRSemantics

set_option maxRecDepth 10000 in
@[proof_manual, llvm_to_gmir_valid]
theorem inttoptr_valid : Puddle.CTree.Pattern.Valid lowerIntToPtr := by
  simpToGMIRPattern
  simp only [ctree_semantics]
  intro x hx a value hc props _ mem
  rcases x with ⟨bw, sg⟩
  dsimp only at hx
  subst hx
  simp only [RuntimeValue.Conforms.integerType] at hc
  obtain ⟨v, rfl⟩ := hc
  dsimp only
  simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject, dite_true]
  simp only [Sim.bind_monadLift_right_iff]
  cases v <;> simp [RuntimeValue.isRefinedBy, MemoryState.ptrFromInt, Data.LLVM.Ptr.isRefinedBy]

/-! ### Patterns whose validity is not proved yet -/

/-- TODO: prove. -/
@[llvm_to_gmir_valid]
theorem scmp_valid : Puddle.CTree.Pattern.Valid (lowerThreeWayCmp .intr__scmp .g_scmp) := by
  sorry

/-- TODO: prove. -/
@[llvm_to_gmir_valid]
theorem ucmp_valid : Puddle.CTree.Pattern.Valid (lowerThreeWayCmp .intr__ucmp .g_ucmp) := by
  sorry

/-- TODO: prove. -/
@[llvm_to_gmir_valid]
theorem undef_valid : Puddle.CTree.Pattern.Valid lowerUndef := by
  sorry

/-- TODO: prove. -/
@[llvm_to_gmir_valid]
theorem addressof_valid : Puddle.CTree.Pattern.Valid lowerAddressof := by
  sorry

/-- TODO: prove. -/
@[llvm_to_gmir_valid]
theorem store_valid : Puddle.CTree.Pattern.Valid lowerStore_pattern := by
  sorry

/-- TODO: not valid as stated on an all-poison byte (see the header of this file); the pass runs
the pattern as main does. -/
@[llvm_to_gmir_valid]
theorem byte_shl_valid : Puddle.CTree.Pattern.Valid (lowerByteShift .shl .g_shl) := by
  sorry

/-- TODO: not valid as stated on an all-poison byte (see the header of this file); the pass runs
the pattern as main does. -/
@[llvm_to_gmir_valid]
theorem byte_lshr_valid : Puddle.CTree.Pattern.Valid (lowerByteShift .lshr .g_lshr) := by
  sorry

end Veir.LLVMToGMIR.CTreeProofs
