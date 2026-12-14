module

import all Veir.Passes.LLVMToGMIR
import all Veir.Passes.GlobalISel.MachineIRBuilder
import all Veir.GlobalOpInfo
import all Veir.Interpreter.CTreeInterpreter
import all Veir.Dialects.GMIR.OpInfo
import all Veir.Dialects.GMIR.Interpreter
import all Veir.Dialects.LLVM.Interpreter
import all Veir.Data.GMIR.Basic
import all Veir.IR.Attribute
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.Pointer.Basic
import all Veir.Data.Casting
import all Veir.Interpreter.Memory
import all Veir.Dialects.Builtin.Interpreter
import all Veir.Passes.CastsReconciliation.Reconciliation
import all Veir.Verifier
import all Veir.Passes.InstructionSelection.Common
import all Init.Data.ByteArray.Extra
import all Veir.Interfaces.DataLayoutInterfaces
import all Veir.Dialects.Arith.OpInfo
import all Veir.Dialects.RISCV_Stack.OpInfo
import all Veir.Interpreter.Basic
import all Veir.Verifier.Lemmas
import Veir.PatternRewriter.Puddle.CTreeValidityTactics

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
  simp [RuntimeValue.isRefinedBy]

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
  cases x <;> cases b <;> simp [Data.LLVM.Int.abs, Id.run, Data.LLVM.Int.isRefinedBy_refl, pure]
  all_goals split <;> simp [Data.LLVM.Int.poison_isRefinedBy, Data.LLVM.Int.isRefinedBy_refl]

/-- gMIR reduces the funnel shift amount modulo the width, as the funnel shift itself does. -/
@[llvm_to_gmir, grind .]
theorem fshl_funnelShiftAmount {w : Nat} (a b c : Data.LLVM.Int w) :
    a.fshl b c ⊒ a.fshl b (Data.GMIR.funnelShiftAmount w c) := by
  cases a <;> cases b <;> cases c <;>
    simp [Data.LLVM.Int.fshl, Data.GMIR.funnelShiftAmount, Id.run, Data.LLVM.Int.isRefinedBy_refl]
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
    simp [Data.LLVM.Int.fshr, Data.GMIR.funnelShiftAmount, Id.run, Data.LLVM.Int.isRefinedBy_refl]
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
  · simp [RuntimeValue.arrayIsRefinedBy_refl,
      MemoryState.isRefinedBy_refl, ControlFlowAction.optionIsRefinedBy]
  · simp [CTree.choose_def, CTree.tau_def, Functor.map, _root_.CTree.CTree.bind_tau,
      RuntimeValue.isRefinedBy, MemoryState.isRefinedBy_refl,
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
  · simp [-Attribute.integerType_eq_of, -Attribute.byteType_eq_of]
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
    -Attribute.integerType_eq_of, -Attribute.byteType_eq_of]
  exact ⟨0, by rw [freezeByteWith_fromInt (hw ▸ hpos)]; exact Data.LLVM.Int.isRefinedBy_refl _⟩

/-- `llvm.trunc` of a byte, through the integer of its bits, without the flags that LLVM ignores on
bytes, whatever bits the cast to the integer chooses. -/
private theorem byte_trunc_frozen {w w' : Nat} (h : w > w') (b : Data.LLVM.Byte w) (bits : BitVec w) :
    Data.LLVM.Byte.isRefinedBy (b.trunc w')
      (Data.LLVM.Byte.fromInt ((freezeByteWith b bits).trunc w' false false h)) := by
  simp only [Data.LLVM.Byte.isRefinedBy, Data.LLVM.Byte.fromInt, freezeByteWith, BitVec.ofNat_eq_ofNat]
  veir_bv_normalize
  split
  · case _ h =>
    ext k hk
    simp [h]
    omega
  · case _ h =>
    ext k hk
    simp
    by_cases hp : b.poison.getLsbD k <;> simp [hp]

theorem byte_trunc_valid :
    Puddle.CTree.Pattern.Valid (lowerUnaryByteOp .trunc .g_trunc (fun _ => ⟨false, false⟩)) := by
  simpToGMIRValid
  intro a b x _ _ memory
  by_cases h : a.bitwidth ≤ b.bitwidth <;>
    simp [h, puddle, llvm_to_gmir, IntegerType.signless, -Attribute.integerType_eq_of,
      -Attribute.byteType_eq_of]
  exact fun bits => by simpa [RuntimeValue.isRefinedBy] using byte_trunc_frozen (by omega) x bits

/-- `llvm.bitcast` of a byte to an integer, at a nonzero width: freezing the poison bits, to any
`bits`, refines the integer, which is poison if any bit is. -/
private theorem byte_toInt_frozen {w : Nat} (hw : 0 < w) (b : Data.LLVM.Byte w) (bits : BitVec w) :
    Data.LLVM.Int.isRefinedBy b.toInt (freezeByteWith b bits) := by
  simp only [Data.LLVM.Byte.toInt, freezeByteWith]
  split <;> split
  · rename_i h h'
    rw [h] at h'
    have := congrArg BitVec.toNat h'
    simp [BitVec.toNat_allOnes] at this
    have := Nat.one_lt_two_pow (n := w) (by omega)
    omega
  all_goals first | exact Data.LLVM.Int.isRefinedBy_refl _ | exact Data.LLVM.Int.poison_isRefinedBy _ | simp_all

/-- A byte and an integer type of the same nonzero width, in either order. -/
@[local simp] theorem isByteIntBitcast_iff (a b : TypeAttr) :
    isByteIntBitcast a b = true ↔
      (∃ bt, a.val = .byteType bt ∧ ∃ i, b.val = .integerType i ∧ bt.bitwidth = i.bitwidth ∧
        0 < bt.bitwidth) ∨
      (∃ i, a.val = .integerType i ∧ ∃ bt, b.val = .byteType bt ∧ bt.bitwidth = i.bitwidth ∧
        0 < bt.bitwidth) := by
  simp only [isByteIntBitcast]
  split <;> simp_all [Attribute.of_def, IsAttr.inject, -Attribute.integerType_eq_of,
    -Attribute.byteType_eq_of] <;> grind

theorem byte_int_bitcast_valid : Puddle.CTree.Pattern.Valid lowerByteIntBitcast := by
  simpToGMIRValid
  rintro ⟨a, _⟩ ⟨b, _⟩ value hconf _ _ (⟨bt, rfl, i, rfl, hw, hpos⟩ | ⟨i, rfl, bt, rfl, hw, hpos⟩) memory <;>
    cases value <;> simp [RuntimeValue.Conforms] at hconf <;> subst hconf <;>
    simp [Llvm.bitcastValue, puddle, llvm_to_gmir, hw, -Attribute.integerType_eq_of,
      -Attribute.byteType_eq_of]
  exact fun bits => byte_toInt_frozen hpos _ _

/-! ## Loads

`llvm.load` of an `i8`, `i16`, `i32` or `i64` reads the same value as `g_load`: both are poison
when any loaded bit is, and read the bytes little-endian (`MemoryState.llvmLoad` vs
`MemoryState.intLoad`). The proofs unfold both loads to the memory bytes at the address, with
`ByteArray.toBitVecLE_eq_foldr` and the lemmas below for `hasPoison` and `toUInt64LE!`. -/

/-- The loop of `hasPoison` finds a nonzero byte among the last `i`. -/
private theorem forIn_loop_poison (as : ByteArray) (i : Nat) (h : i ≤ as.size) :
    ByteArray.forIn.loop (m := Interp) as
        (fun b s => if b ≠ 0 then pure (.done true) else pure (.yield s)) i h false
      = pure ((as.data.toList.drop (as.size - i)).any (· != 0)) := by
  induction i with
  | zero =>
    simp [ByteArray.forIn.loop, List.drop_of_length_le]
  | succ i ih =>
    rw [ByteArray.forIn.loop]
    have hlt : as.size - 1 - i < as.data.toList.length := by simp; omega
    rw [show as.size - (i + 1) = as.size - 1 - i by omega, List.drop_eq_getElem_cons hlt,
      show as.size - 1 - i + 1 = as.size - i by omega]
    simp only [List.any_cons, Array.getElem_toList, ← ByteArray.getElem_eq_getElem_data]
    split
    · simp_all
    · simp only [pure_bind]
      rw [ih]
      simp_all

/-- `hasPoison` reads the poison bytes and tests whether any is nonzero. -/
private theorem hasPoison_eq (mem : MemoryState) (p : Data.Pointer) (n : UInt64) :
    mem.hasPoison p n = (mem.loadPoison p n >>= fun pb => pure (pb.data.toList.any (· != 0))) := by
  simp only [MemoryState.hasPoison, forIn, ByteArray.forIn]
  congr 1
  funext pb
  rw [forIn_loop_poison]
  simp

/-- An access check succeeds or is undefined behavior. -/
private theorem checkAccess_cases (mem : MemoryState) (p : Data.Pointer) (s : UInt64) :
    mem.checkAccess p s = .ok () ∨ mem.checkAccess p s = .ub none := by
  simp only [MemoryState.checkAccess]
  by_cases h0 : s = 0
  · simp [h0]
  · by_cases hany : mem.objects.any (·.holds p.address s.toNat)
    · simp [h0, hany]
    · simp [h0, hany]

/-- The little-endian value of two bytes is zero iff both are. -/
private theorem foldr_eq_zero_iff_2 (g : Fin 2 → UInt8) :
    (List.ofFn g).foldr (fun (b : UInt8) (acc : BitVec 16) => acc <<< 8 ||| b.toBitVec.setWidth 16) 0
        = 0 ↔
      (List.ofFn g).any (· != 0) = false := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, List.any_cons,
    List.any_nil, Bool.or_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, ← UInt8.toBitVec_inj]
  simp only [Fin.succ_zero_eq_one, UInt8.toBitVec_ofNat]
  bv_decide

/-- The little-endian value of four bytes is zero iff all are. -/
private theorem foldr_eq_zero_iff_4 (g : Fin 4 → UInt8) :
    (List.ofFn g).foldr (fun (b : UInt8) (acc : BitVec 32) => acc <<< 8 ||| b.toBitVec.setWidth 32) 0
        = 0 ↔
      (List.ofFn g).any (· != 0) = false := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, List.any_cons,
    List.any_nil, Bool.or_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, ← UInt8.toBitVec_inj]
  simp only [UInt8.toBitVec_ofNat]
  bv_decide

/-- The little-endian value of eight bytes is zero iff all are. -/
private theorem foldr_eq_zero_iff_8 (g : Fin 8 → UInt8) :
    (List.ofFn g).foldr (fun (b : UInt8) (acc : BitVec 64) => acc <<< 8 ||| b.toBitVec.setWidth 64) 0
        = 0 ↔
      (List.ofFn g).any (· != 0) = false := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, List.any_cons,
    List.any_nil, Bool.or_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, ← UInt8.toBitVec_inj]
  simp only [UInt8.toBitVec_ofNat]
  bv_decide

/-- `toUInt64LE!` reads the same little-endian value as `toBitVecLE`. -/
private theorem toUInt64LE_eq_foldr (g : Fin 8 → UInt8) :
    BitVec.ofNat 64 (ByteArray.mk (Array.ofFn g)).toUInt64LE!.toNat =
      (List.ofFn g).foldr (fun (b : UInt8) (acc : BitVec 64) => acc <<< 8 ||| b.toBitVec.setWidth 64)
        0 := by
  have hs : (ByteArray.mk (Array.ofFn g)).size = 8 := by simp only [ByteArray.size, Array.size_ofFn]
  simp only [ByteArray.toUInt64LE!, ByteArray.get!, hs, beq_self_eq_true, ite_true, List.ofFn_succ,
    List.ofFn_zero, List.foldr_cons, List.foldr_nil]
  simp only [getElem!_pos, Array.size_ofFn, Array.getElem_ofFn, Nat.reduceLT, Fin.reduceSucc,
    Fin.isValue, Fin.zero_eta,
    show (⟨1, by decide⟩ : Fin 8) = 1 from rfl, show (⟨2, by decide⟩ : Fin 8) = 2 from rfl,
    show (⟨3, by decide⟩ : Fin 8) = 3 from rfl,
    show (⟨4, by decide⟩ : Fin 8) = 4 from rfl, show (⟨5, by decide⟩ : Fin 8) = 5 from rfl,
    show (⟨6, by decide⟩ : Fin 8) = 6 from rfl, show (⟨7, by decide⟩ : Fin 8) = 7 from rfl]
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    UInt64.toBitVec_ofNat]
  bv_decide

/-- `llvm.load` of an `i8` is the `g_load` of 8 bits. -/
private theorem llvmLoad_i8 (mem : MemoryState) (p : Data.Pointer) (s : IntegerType.Signedness)
    (type : TypeAttr) (h : type.val = .integerType ⟨8, s⟩) :
    mem.llvmLoad p type = (mem.intLoad p 8 >>= fun v => pure (RuntimeValue.int 8 v)) := by
  simp only [MemoryState.llvmLoad, MemoryState.intLoad, MemoryState.loadByte, h]
  by_cases hp : p = Data.Pointer.null
  · simp [hp]
  have e1 : (8 / 8).toUInt64 = (1 : UInt64) := rfl
  simp only [hp, ite_false, MemoryState.load, MemoryState.loadPoison, hasPoison_eq, e1,
    Nat.reduceMod, ne_eq, not_true_eq_false, dite_true, ↓reduceDIte]
  rcases checkAccess_cases mem p 1 with hacc | hacc <;>
    simp only [hacc, Interp.bind_ok, Interp.bind_ub, Interp.pure_eq]
  rw [getElem!_pos _ _ (by simp only [ByteArray.size, Array.size_ofFn]; decide)]
  simp [ByteArray.toBitVecLE_eq_foldr, List.ofFn_succ, Data.LLVM.Byte.toInt,
    ByteArray.getElem_eq_getElem_data]
  by_cases hz : (mem.byte p.address).poison = 0
  · simp [hz]
    bv_decide
  · have hz' : (mem.byte p.address).poison.toBitVec ≠ 0#8 := fun e => hz (UInt8.toBitVec_inj.mp e)
    simp [hz, hz']

/-- `llvm.load` of an `i16` is the `g_load` of 16 bits. -/
private theorem llvmLoad_i16 (mem : MemoryState) (p : Data.Pointer) (s : IntegerType.Signedness)
    (type : TypeAttr) (h : type.val = .integerType ⟨16, s⟩) :
    mem.llvmLoad p type = (mem.intLoad p 16 >>= fun v => pure (RuntimeValue.int 16 v)) := by
  simp only [MemoryState.llvmLoad, MemoryState.intLoad, MemoryState.loadByte, h]
  by_cases hp : p = Data.Pointer.null
  · simp [hp]
  have e1 : (16 / 8).toUInt64 = (2 : UInt64) := rfl
  simp only [hp, ite_false, MemoryState.load, MemoryState.loadPoison, hasPoison_eq, e1,
    Nat.reduceMod, ne_eq, not_true_eq_false, dite_true, ↓reduceDIte]
  rcases checkAccess_cases mem p 2 with hacc | hacc <;>
    simp only [hacc, Interp.bind_ok, Interp.bind_ub, Interp.pure_eq]
  simp only [ByteArray.toBitVecLE_eq_foldr, Array.toList_ofFn, Data.LLVM.Byte.toInt]
  have key := foldr_eq_zero_iff_2 (fun i => (mem.byte (p.address + (i : Nat).toUInt64)).poison)
  split <;> rename_i hany <;> simp_all
  all_goals bv_decide

/-- `llvm.load` of an `i32` is the `g_load` of 32 bits. -/
private theorem llvmLoad_i32 (mem : MemoryState) (p : Data.Pointer) (s : IntegerType.Signedness)
    (type : TypeAttr) (h : type.val = .integerType ⟨32, s⟩) :
    mem.llvmLoad p type = (mem.intLoad p 32 >>= fun v => pure (RuntimeValue.int 32 v)) := by
  simp only [MemoryState.llvmLoad, MemoryState.intLoad, MemoryState.loadByte, h]
  by_cases hp : p = Data.Pointer.null
  · simp [hp]
  have e1 : (32 / 8).toUInt64 = (4 : UInt64) := rfl
  simp only [hp, ite_false, MemoryState.load, MemoryState.loadPoison, hasPoison_eq, e1,
    Nat.reduceMod, ne_eq, not_true_eq_false, dite_true, ↓reduceDIte]
  rcases checkAccess_cases mem p 4 with hacc | hacc <;>
    simp only [hacc, Interp.bind_ok, Interp.bind_ub, Interp.pure_eq]
  simp only [ByteArray.toBitVecLE_eq_foldr, Array.toList_ofFn, Data.LLVM.Byte.toInt]
  have key := foldr_eq_zero_iff_4 (fun i => (mem.byte (p.address + (i : Nat).toUInt64)).poison)
  split <;> rename_i hany <;> simp_all
  all_goals bv_decide

/-- `llvm.load` of an `i64` is the `g_load` of 64 bits. -/
private theorem llvmLoad_i64 (mem : MemoryState) (p : Data.Pointer) (s : IntegerType.Signedness)
    (type : TypeAttr) (h : type.val = .integerType ⟨64, s⟩) :
    mem.llvmLoad p type = (mem.intLoad p 64 >>= fun v => pure (RuntimeValue.int 64 v)) := by
  simp only [MemoryState.llvmLoad, MemoryState.intLoad, MemoryState.loadByte, h]
  by_cases hp : p = Data.Pointer.null
  · simp [hp]
  have e1 : (64 / 8).toUInt64 = (8 : UInt64) := rfl
  simp only [hp, ite_false, MemoryState.load, MemoryState.loadPoison, hasPoison_eq, e1,
    Nat.reduceMod, ne_eq, not_true_eq_false, dite_true, ↓reduceDIte]
  rcases checkAccess_cases mem p 8 with hacc | hacc <;>
    simp only [hacc, Interp.bind_ok, Interp.bind_ub, Interp.pure_eq]
  simp only [ByteArray.toBitVecLE_eq_foldr, Array.toList_ofFn, Data.LLVM.Byte.toInt, toUInt64LE_eq_foldr]
  have key := foldr_eq_zero_iff_8 (fun i => (mem.byte (p.address + (i : Nat).toUInt64)).poison)
  split <;> rename_i hany <;> simp_all
  all_goals bv_decide

/-- `llvm.load` of a pointer, which `g_load` reads the same way. -/
private theorem llvmLoad_ptr (mem : MemoryState) (p : Data.Pointer) (type : TypeAttr)
    (pt : LLVM.PointerType) (h : type.val = .llvmPointerType pt) :
    mem.llvmLoad p type =
      (if p = .null then .ub none
        else mem.loadByte p 64 >>= fun b => pure (.addr (mem.ptrOfByte b))) := by
  simp only [MemoryState.llvmLoad, h]

/-- A load from the null pointer is undefined behavior. -/
private theorem llvmLoad_null (mem : MemoryState) (type : TypeAttr) :
    mem.llvmLoad .null type = .ub none := by
  simp [MemoryState.llvmLoad]

/-- An alignment of `2 ^ 64` or more only accepts the null pointer. -/
private theorem checkAlignment_of_le {p : Data.Pointer} {A : Nat} (hA : 2 ^ 64 ≤ A) :
    p.checkAlignment A = if p = .null then .ok () else .ub none := by
  simp only [Data.Pointer.checkAlignment]
  have hlt : p.address.toNat < A := by
    have := UInt64.toNat_lt_size p.address
    simp only [UInt64.size] at this
    omega
  rw [Nat.mod_eq_of_lt hlt]
  rcases p with ⟨a⟩
  by_cases ha : a = 0
  · subst ha
    simp [Data.Pointer.null]
  · have hne : a.toNat ≠ 0 := by
      intro h0
      apply ha
      exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact h0)
    simp [Data.Pointer.null, show A ≠ 0 by omega, hne, ha]

/-- What `loadMemOperand?` accepts, and the memory operand it builds. -/
theorem loadMemOperand?_some {type : TypeAttr} {props : LoadProperties} {mmo : MachineMemOperand}
    (h : loadMemOperand? type props = some mmo) :
    mmo.alignment.toNat = Llvm.accessAlignment .riscv64 props.alignment type.val % 2 ^ 64 ∧
    ((∃ s, type.val = .integerType ⟨1, s⟩ ∧ mmo.size.toNat = 1) ∨
     (∃ s, type.val = .integerType ⟨8, s⟩ ∧ mmo.size.toNat = 8) ∨
     (∃ s, type.val = .integerType ⟨16, s⟩ ∧ mmo.size.toNat = 16) ∨
     (∃ s, type.val = .integerType ⟨32, s⟩ ∧ mmo.size.toNat = 32) ∨
     (∃ s, type.val = .integerType ⟨64, s⟩ ∧ mmo.size.toNat = 64) ∨
     (∃ p, type.val = .llvmPointerType p ∧ mmo.size.toNat = 64)) := by
  rcases type with ⟨val, hval⟩
  cases val <;> simp [loadMemOperand?, memOperand?, memAccessWidth?, DataLayout.getTypeSize,
    DataLayout.getTypeABIAlignment, Llvm.accessAlignment, guard, Option.bind_eq_some_iff,
    -Attribute.integerType_eq_of] at h ⊢
  all_goals trace_state
  all_goals sorry

/-- A bind succeeds iff both of its steps do. -/
private theorem interp_bind_eq_ok_iff {α β : Type} (x : Interp α) (f : α → Interp β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Interp.bind_def]

/-- A target that lifts the source's own interpretation `S`, then continues with `m` and `k`,
simulates the source when the continuation simulates each successful outcome. -/
theorem sim_match_eq {α β γ : Type} {R : γ → α → Prop} (S : Interp α) (m : α → FunctionTree β)
    (k : β → FunctionTree γ) (hk : ∀ v, S = .ok v → Sim R (CTree.bind (m v) k) (pure v : FunctionTree α)) :
    (match (generalizing := false) S with
      | .ok v => Sim R (CTree.bind (CTree.bind (monadLift S : FunctionTree α) m) k) (pure v : FunctionTree α)
      | .ub _ => True
      | .fail _ => True) := by
  cases S with
  | ok v =>
    rw [show (monadLift (Interp.ok v) : FunctionTree α) = pure v from rfl]
    simpa using hk v rfl
  | ub _ => trivial
  | fail _ => trivial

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
        rcases htype with ⟨s, ht, hs⟩ | ⟨s, ht, hs⟩ | ⟨s, ht, hs⟩ | ⟨s, ht, hs⟩ | ⟨pt, ht, hs⟩
        case inr.inr.inr.inr =>
          /- A pointer: both sides run `llvmLoad`. -/
          rw [llvmLoad_ptr mem p type pt ht]
          simp only [ht]
          refine sim_match_eq _ _ _ ?_
          intro v hv
          simp only [interp_bind_eq_ok_iff, Interp.ok.injEq] at hv
          obtain ⟨_, _, w, hw, rfl⟩ := hv
          by_cases hp : p = .null
          · simp [hp] at hw
          · simp only [hp, ite_false, interp_bind_eq_ok_iff, Interp.pure_eq, Interp.ok.injEq] at hw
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
          simp only [interp_bind_eq_ok_iff, Interp.ok.injEq] at hv
          obtain ⟨_, _, val, _, rfl⟩ := hv
          simp [RuntimeValue.arrayIsRefinedBy_refl, MemoryState.isRefinedBy_refl,
            ControlFlowAction.optionIsRefinedBy]
      · rw [checkAlignment_of_le (Nat.le_of_not_lt hA)]
        by_cases hp : p = .null
        · subst hp
          simp [llvmLoad_null]
        · simp [hp]
  all_goals simp

end Veir.LLVMToGMIR.CTreeProofs
