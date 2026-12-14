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

As for the RISC-V combines, most proofs are one call to a single tactic, `proveToGMIRValid`:
1. the pattern unfolds by `simp only [llvm_to_gmir_pattern]`,
2. `simpPuddleValid` discharges the structural obligations,
3. `simp [puddle, llvm_to_gmir]` unfolds the semantics, and turns the matched types and values
   into integers and pointers at symbolic widths,
4. `grind` splits the width checks of the interpreters and closes the goal with the local lemmas.

The values are not registers of a fixed width, so the last step cannot bit-blast: where the two
interpreters differ, a local lemma relates them at every width (`llvm_to_gmir`, `grind`).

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

/- `createConstant` is the builder of `Veir.Passes.GlobalISel.MachineIRBuilder` that `lowerZero`
uses, and `reconcilePairingCast` the pattern of `Veir.Passes.CastsReconciliation` that the
int/byte round trip reuses. -/
attribute [local llvm_to_gmir_pattern] createConstant createConstantWith reconcilePairingCast

/- The interpreters match on the attribute of a result type. -/
attribute [local llvm_to_gmir] Attribute.of_def IsAttr.inject Data.LLVM.Int.isRefinedBy_refl
  Data.LLVM.Int.poison_isRefinedBy Data.LLVM.Int.mlir_poison

/-- Unfold an `llvm-to-gmir` pattern, discharge the structural obligations, and normalize the
semantics to integers and pointers at symbolic widths. The lemmas folding an attribute constructor
back into `Attribute.of` would undo the normalization of the result types. -/
macro "simpToGMIRValid" : tactic => `(tactic| (
  simp only [llvm_to_gmir_pattern]
  simpPuddleValid
  simp [puddle, llvm_to_gmir, -Attribute.integerType_eq_of, -Attribute.llvmPointerType_eq_of,
    -Attribute.byteType_eq_of, -Attribute.registerType_eq_of]))

/-- Prove the validity of an `llvm-to-gmir` pattern: unfold it, discharge the structural
obligations, normalize the semantics to integers and pointers at symbolic widths, and close the
goal with the local lemmas. The lemmas folding an attribute constructor back into `Attribute.of`
would undo the normalization of the result types. -/
macro "proveToGMIRValid" : tactic => `(tactic| (
  simpToGMIRValid
  all_goals grind))

/-! ## Normalization -/

/-- A type with an `LLT` is an integer or a pointer type. -/
@[llvm_to_gmir]
theorem forall_LLT_isSome_iff (P : TypeAttr → Prop) :
    (∀ t, (LLT.ofType? t).isSome = true → P t) ↔
      (∀ i : IntegerType, P (.of IntegerType i)) ∧
        (∀ p : LLVM.PointerType, P (.of LLVM.PointerType p)) := by
  constructor
  · intro h
    exact ⟨fun i => h _ rfl, fun p => h _ rfl⟩
  · rintro ⟨hi, hp⟩ ⟨t, ht⟩ h
    cases t <;> simp [LLT.ofType?] at h
    · exact hi _
    · exact hp _

/-- Integers of the same width refine each other as their values do. -/
@[llvm_to_gmir, grind =]
theorem int_isRefinedBy_int {w : Nat} (a b : Data.LLVM.Int w) :
    RuntimeValue.int w a ⊒ RuntimeValue.int w b ↔ a ⊒ b := by
  simp [RuntimeValue.isRefinedBy]

/-- `int_isRefinedBy_int`, for the results of an operation. -/
@[llvm_to_gmir, grind =]
theorem int_singleton_isRefinedBy {w : Nat} (a b : Data.LLVM.Int w) :
    (#[RuntimeValue.int w a] : Array RuntimeValue) ⊒ #[RuntimeValue.int w b] ↔ a ⊒ b := by
  simp [RuntimeValue.arrayIsRefinedBy_singleton, RuntimeValue.isRefinedBy]

/-! ## Facts from the verifier

`Pattern.Valid` gives, for each matched operation, that its opcode, types and properties come from
a verified operation (`IsFromVerifiedOp`). The translations of `llvm.icmp` and of the bit counts
need it: gMIR computes them at the width of the result type, which LLVM's verifier ties to `i1`
and to the operand's type. The lemmas tagged `llvm_to_gmir` rewrite the hypothesis to that fact. -/

/-- `IsFromVerifiedOp`, once the fact a proof needs has been extracted from it, so that the
extraction does not apply again. -/
def IsVerified := @IsFromVerifiedOp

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

@[llvm_to_gmir]
theorem icmp_verified_int_iff {ops : Array TypeAttr} {i : IntegerType}
    {props : propertiesOf (OpCode.llvm .icmp)} :
    IsFromVerifiedOp (.llvm .icmp) ops #[.of IntegerType i] props ↔
      i.bitwidth = 1 ∧ IsVerified (.llvm .icmp) ops #[.of IntegerType i] props := by
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  obtain ⟨j, hj, hw⟩ := icmp_resultType_of_verified h
  cases hj
  exact hw

@[llvm_to_gmir]
theorem icmp_verified_ptr_iff {ops : Array TypeAttr} {p : LLVM.PointerType}
    {props : propertiesOf (OpCode.llvm .icmp)} :
    IsFromVerifiedOp (.llvm .icmp) ops #[.of LLVM.PointerType p] props ↔ False := by
  refine ⟨fun h => ?_, False.elim⟩
  obtain ⟨j, hj, -⟩ := icmp_resultType_of_verified h
  cases hj

/-- An integer type is not a pointer type. -/
private theorem of_integerType_ne_of_pointerType (i : IntegerType) (p : LLVM.PointerType) :
    TypeAttr.of IntegerType i ≠ TypeAttr.of LLVM.PointerType p := by
  intro h
  cases congrArg Subtype.val h

private theorem of_integerType_inj {i j : IntegerType}
    (h : TypeAttr.of IntegerType i = TypeAttr.of IntegerType j) : i = j := by
  cases congrArg Subtype.val h
  rfl

@[llvm_to_gmir]
theorem ctlz_verified_int_iff {i j : IntegerType} {props : propertiesOf (OpCode.llvm .intr__ctlz)} :
    IsFromVerifiedOp (.llvm .intr__ctlz) #[.of IntegerType i] #[.of IntegerType j] props ↔
      i = j ∧ IsVerified (.llvm .intr__ctlz) #[.of IntegerType i] #[.of IntegerType j] props :=
  ⟨fun h => ⟨of_integerType_inj (ctlz_types_of_verified h), h⟩, fun h => h.2⟩

@[llvm_to_gmir]
theorem ctlz_verified_ptr_iff {i : IntegerType} {p : LLVM.PointerType}
    {props : propertiesOf (OpCode.llvm .intr__ctlz)} :
    IsFromVerifiedOp (.llvm .intr__ctlz) #[.of IntegerType i] #[.of LLVM.PointerType p] props ↔
      False :=
  ⟨fun h => of_integerType_ne_of_pointerType i p (ctlz_types_of_verified h), False.elim⟩

@[llvm_to_gmir]
theorem cttz_verified_int_iff {i j : IntegerType} {props : propertiesOf (OpCode.llvm .intr__cttz)} :
    IsFromVerifiedOp (.llvm .intr__cttz) #[.of IntegerType i] #[.of IntegerType j] props ↔
      i = j ∧ IsVerified (.llvm .intr__cttz) #[.of IntegerType i] #[.of IntegerType j] props :=
  ⟨fun h => ⟨of_integerType_inj (cttz_types_of_verified h), h⟩, fun h => h.2⟩

@[llvm_to_gmir]
theorem cttz_verified_ptr_iff {i : IntegerType} {p : LLVM.PointerType}
    {props : propertiesOf (OpCode.llvm .intr__cttz)} :
    IsFromVerifiedOp (.llvm .intr__cttz) #[.of IntegerType i] #[.of LLVM.PointerType p] props ↔
      False :=
  ⟨fun h => of_integerType_ne_of_pointerType i p (cttz_types_of_verified h), False.elim⟩

@[llvm_to_gmir]
theorem ctpop_verified_int_iff {i j : IntegerType} {props : propertiesOf (OpCode.llvm .intr__ctpop)} :
    IsFromVerifiedOp (.llvm .intr__ctpop) #[.of IntegerType i] #[.of IntegerType j] props ↔
      i = j ∧ IsVerified (.llvm .intr__ctpop) #[.of IntegerType i] #[.of IntegerType j] props :=
  ⟨fun h => ⟨of_integerType_inj (ctpop_types_of_verified h), h⟩, fun h => h.2⟩

@[llvm_to_gmir]
theorem ctpop_verified_ptr_iff {i : IntegerType} {p : LLVM.PointerType}
    {props : propertiesOf (OpCode.llvm .intr__ctpop)} :
    IsFromVerifiedOp (.llvm .intr__ctpop) #[.of IntegerType i] #[.of LLVM.PointerType p] props ↔
      False :=
  ⟨fun h => of_integerType_ne_of_pointerType i p (ctpop_types_of_verified h), False.elim⟩

/-! ## Local lemmas

Where the gMIR interpreter does not run the `Data.LLVM.Int` operation of the LLVM one. The shift
lemmas are stated with the cast by which the LLVM interpreter brings the amount to the width of
the shifted value. -/

/-- `llvm.select` on an `i1` condition is `g_select`. -/
@[llvm_to_gmir, grind .]
theorem select_selectNonzero {w : Nat} (c : Data.LLVM.Int 1) (x y : Data.LLVM.Int w) :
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

@[llvm_to_gmir, grind .]
theorem shl_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w)
    (n u : Bool) : x.shl (y.cast h) n u ⊒ x.shl (shiftAmount w y) n u := by
  subst h
  rw [Data.LLVM.Int.cast_self]
  shift_tac x y w' [Data.LLVM.Int.shl]

@[llvm_to_gmir, grind .]
theorem lshr_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w)
    (e : Bool) : x.lshr (y.cast h) e ⊒ x.lshr (shiftAmount w y) e := by
  subst h
  rw [Data.LLVM.Int.cast_self]
  shift_tac x y w' [Data.LLVM.Int.lshr]

@[llvm_to_gmir, grind .]
theorem ashr_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w)
    (e : Bool) : x.ashr (y.cast h) e ⊒ x.ashr (shiftAmount w y) e := by
  subst h
  rw [Data.LLVM.Int.cast_self]
  shift_tac x y w' [Data.LLVM.Int.ashr]

@[llvm_to_gmir, grind .]
theorem sshlSat_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w) :
    x.sshlSat (y.cast h) ⊒ x.sshlSat (shiftAmount w y) := by
  subst h
  rw [Data.LLVM.Int.cast_self]
  shift_tac x y w' [Data.LLVM.Int.sshlSat]

@[llvm_to_gmir, grind .]
theorem ushlSat_shiftAmount {w w' : Nat} (x : Data.LLVM.Int w) (y : Data.LLVM.Int w') (h : w' = w) :
    x.ushlSat (y.cast h) ⊒ x.ushlSat (shiftAmount w y) := by
  subst h
  rw [Data.LLVM.Int.cast_self]
  shift_tac x y w' [Data.LLVM.Int.ushlSat]

/-- `g_abs` is `llvm.intr.abs` without `is_int_min_poison`, which only adds poison. -/
@[llvm_to_gmir, grind .]
theorem abs_drop_int_min_poison {w : Nat} (x : Data.LLVM.Int w) (b : Bool) :
    x.abs b ⊒ x.abs false := by
  cases x <;> cases b <;> simp [Data.LLVM.Int.abs, Id.run, Data.LLVM.Int.poison_isRefinedBy, Data.LLVM.Int.isRefinedBy_refl, pure]
  all_goals split <;> simp [Data.LLVM.Int.poison_isRefinedBy, Data.LLVM.Int.isRefinedBy_refl]

/-- gMIR reduces the funnel shift amount modulo the width, as the funnel shift itself does. -/
@[llvm_to_gmir, grind .]
theorem fshl_funnelShiftAmount {w : Nat} (a b c : Data.LLVM.Int w) :
    a.fshl b c ⊒ a.fshl b (Data.GMIR.funnelShiftAmount w c) := by
  cases a <;> cases b <;> cases c <;>
    simp [Data.LLVM.Int.fshl, Data.GMIR.funnelShiftAmount, Id.run, Data.LLVM.Int.poison_isRefinedBy, Data.LLVM.Int.isRefinedBy_refl]
  rename_i a b c
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact BitVec.of_length_zero.trans BitVec.of_length_zero.symm
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hw) (Nat.le_of_lt Nat.lt_two_pow_self)),
      Nat.mod_mod]
    exact Data.LLVM.Int.isRefinedBy_refl _

@[llvm_to_gmir, grind .]
theorem fshr_funnelShiftAmount {w : Nat} (a b c : Data.LLVM.Int w) :
    a.fshr b c ⊒ a.fshr b (Data.GMIR.funnelShiftAmount w c) := by
  cases a <;> cases b <;> cases c <;>
    simp [Data.LLVM.Int.fshr, Data.GMIR.funnelShiftAmount, Id.run, Data.LLVM.Int.poison_isRefinedBy, Data.LLVM.Int.isRefinedBy_refl]
  rename_i a b c
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact BitVec.of_length_zero.trans BitVec.of_length_zero.symm
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hw) (Nat.le_of_lt Nat.lt_two_pow_self)),
      Nat.mod_mod]
    exact Data.LLVM.Int.isRefinedBy_refl _

/-- A count is refined by itself resized to the width it has. -/
@[llvm_to_gmir, grind .]
theorem isRefinedBy_resizeCount {w : Nat} (c : Data.LLVM.Int w) : c ⊒ resizeCount w c := by
  have : resizeCount w c = c := by
    simp only [resizeCount, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    split <;> rfl
  rw [this]
  exact Data.LLVM.Int.isRefinedBy_refl _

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
  cases type <;> simp [LLT.ofType?] at hguard
  all_goals simp [puddle, RuntimeValue.isRefinedBy]
  · simp only [IntegerAttr.ofInt, IntegerAttr.normalizeValue]
    split <;> simp [Data.LLVM.Int.isRefinedBy_refl]
  · simp [Data.LLVM.Ptr.null, Data.Pointer.null, MemoryState.ptrFromInt, MemoryState.decode,
      IntegerAttr.ofInt, IntegerAttr.normalizeValue]

theorem freeze_valid : Puddle.CTree.Pattern.Valid lowerIntegerFreeze := by
  simpToGMIRValid
  intro a value _ _ memory
  cases value
  · simp [RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy_refl, RuntimeValue.arrayIsRefinedBy_refl,
      MemoryState.isRefinedBy_refl, ControlFlowAction.optionIsRefinedBy]
  · simp [CTree.choose_def, CTree.tau_def, Functor.map, _root_.CTree.CTree.bind_tau,
      RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy_refl, MemoryState.isRefinedBy_refl,
      ControlFlowAction.optionIsRefinedBy]
    exact fun bits => ⟨bits, Data.LLVM.Int.isRefinedBy_refl _⟩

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
  simp only [isIntToByteRoundTrip]
  split
  · simp [Attribute.of_def, IsAttr.inject, -Attribute.integerType_eq_of, -Attribute.byteType_eq_of]
  · rename_i h
    refine ⟨fun hf => by simp at hf, ?_⟩
    rintro ⟨i, hi, bt, hb, -⟩
    exact absurd hb (h i bt hi)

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
    Attribute.of_def, IsAttr.inject, -Attribute.integerType_eq_of, -Attribute.byteType_eq_of]
  exact ⟨0, by rw [freezeByteWith_fromInt (hw ▸ hpos)]; exact Data.LLVM.Int.isRefinedBy_refl _⟩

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
