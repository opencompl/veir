module

public import Veir.Passes.Legalization.RISCV64LegalizerInfo
public import Veir.Passes.Legalization.Simp
import all Veir.Passes.Legalization.RISCV64LegalizerInfo
import all Veir.Passes.Legalization.LegalizerInfo
import all Veir.Dialects.GMIR.OpInfo
import all Veir.Data.GMIR.Basic
import all Veir.IR.Attribute

/-!
# The operations `riscv64LegalizerInfo` accepts

What `riscv64LegalizerInfo.isLegal` computes on the types and properties of an operation. The
instruction-selection patterns match legal operations only, and their correctness proofs
(`Veir.Passes.InstructionSelection.Proofs`) start from these facts.

There is one statement for each operation, `isLegal_<op>`, in the simp set `legality`. It is an
equation between Booleans, which gives `isLegal` as a condition on the low-level types of the
operation and on its properties:

    riscv64LegalizerInfo.isLegal op #[dst, src] props = (LLT.ofType? dst == some (.scalar 64) && …)

The set also has `LLT.ofType?_eq_some_scalar_iff` and `LLT.ofType?_eq_some_pointer_iff`, which
turn a condition on a low-level type into the form of the type. So `simp [legality]` rewrites a
hypothesis `riscv64LegalizerInfo.isLegal op types props = true` to equations on `types` and
`props`.
-/

namespace Veir

public section

attribute [local implicit_reducible] TypeAttr

/-! ## Low-level types -/

/-- The types whose `LLT` is a scalar of `w` bits are the integer types of that width. -/
@[legality]
theorem LLT.ofType?_eq_some_scalar_iff {type : TypeAttr} {w : Nat} :
    LLT.ofType? type = some (.scalar w) ↔ ∃ s, type = TypeAttr.of IntegerType ⟨w, s⟩ := by
  refine ⟨LLT.exists_of_ofType?_eq_scalar, ?_⟩
  rintro ⟨s, rfl⟩
  simp [LLT.ofType?, TypeAttr.of_def, ←Attribute.integerType_eq_of]

/-- The types whose `LLT` is a pointer are the pointer types of that address space. -/
@[legality]
theorem LLT.ofType?_eq_some_pointer_iff {type : TypeAttr} {n : Nat} :
    LLT.ofType? type = some (.pointer n) ↔
      ∃ p : LLVM.PointerType, p.addressSpace = n ∧ type = TypeAttr.of LLVM.PointerType p := by
  refine ⟨LLT.exists_of_ofType?_eq_pointer, ?_⟩
  rintro ⟨p, rfl, rfl⟩
  simp [LLT.ofType?, TypeAttr.of_def, ←Attribute.llvmPointerType_eq_of]


/-! ## Comparisons, selects and freezes

Each proof goes by cases on the low-level types (`legalityCases`), and then runs the rules of the
operation on them (`legalityRules`). -/

local macro "legalityCase" a:ident : tactic => `(tactic| (
  unfold LegalizerInfo.isLegal
  cases h : LLT.ofType? $a <;>
    simp [LegalityQuery.ofTypes?, Array.mapM, ↓Array.mapM.map, h]))
local macro "legalityCases" a:ident b:ident : tactic => `(tactic| (
  unfold LegalizerInfo.isLegal
  cases ha : LLT.ofType? $a <;> cases hb : LLT.ofType? $b <;>
    simp [LegalityQuery.ofTypes?, Array.mapM, ↓Array.mapM.map, ha, hb]))
local macro "legalityRules" : tactic => `(tactic| (
  unfold LegalizerInfo.getActionFor
  dsimp only [riscv64LegalizerInfo]
  simp only [List.findSome?_cons, List.findSome?_nil, LegalizeRule.legalForTypePairs,
    LegalizeRule.legalFor, LegalizeRule.legalForTypesWithMemDesc, List.any_cons, List.any_nil,
    LegalizeRule.legalIf, LegalizeRule.lowerIf, List.contains_cons, List.contains_nil,
    Bool.or_false, LegalizeRule.minScalar, LegalizeRule.widenScalarIf,
    LegalizeRule.widenScalarToNextPow2, LegalityQuery.getLLT!, s32, s16, s64, p0]
  repeat' split
  all_goals grind))

/-- A legal `g_icmp` compares two `i64` or two pointers, and gives an `i64`. -/
@[legality]
theorem isLegal_g_icmp (dst src : TypeAttr) (props : GMIR.propertiesOf .g_icmp) :
    riscv64LegalizerInfo.isLegal .g_icmp #[dst, src] props =
      (LLT.ofType? dst == some (.scalar 64) &&
        (LLT.ofType? src == some (.scalar 64) || LLT.ofType? src == some (.pointer 0))) := by
  legalityCases dst src
  legalityRules

/-- A legal `g_select` chooses between two `i64` or two pointers, on an `i64` condition. -/
@[legality]
theorem isLegal_g_select (dst cond : TypeAttr) (props : GMIR.propertiesOf .g_select) :
    riscv64LegalizerInfo.isLegal .g_select #[dst, cond] props =
      ((LLT.ofType? dst == some (.scalar 64) || LLT.ofType? dst == some (.pointer 0)) &&
        LLT.ofType? cond == some (.scalar 64)) := by
  legalityCases dst cond
  legalityRules

/-- A legal `g_freeze` is on `i64`. -/
@[legality]
theorem isLegal_g_freeze (dst : TypeAttr) (props : GMIR.propertiesOf .g_freeze) :
    riscv64LegalizerInfo.isLegal .g_freeze #[dst] props =
      (LLT.ofType? dst == some (.scalar 64)) := by
  legalityCase dst
  legalityRules

/-! ## Extensions and pointer casts -/

/-- A legal `g_sext` extends an `i16` to an `i32`, or an `i16` or `i32` to an `i64`. -/
@[legality]
theorem isLegal_g_sext (dst src : TypeAttr) (props : GMIR.propertiesOf .g_sext) :
    riscv64LegalizerInfo.isLegal .g_sext #[dst, src] props =
      (LLT.ofType? dst == some (.scalar 32) && LLT.ofType? src == some (.scalar 16) ||
        LLT.ofType? dst == some (.scalar 64) &&
          (LLT.ofType? src == some (.scalar 16) || LLT.ofType? src == some (.scalar 32))) := by
  legalityCases dst src
  legalityRules

/-- A legal `g_zext` extends an `i16` to an `i32`, or an `i16` or `i32` to an `i64`. -/
@[legality]
theorem isLegal_g_zext (dst src : TypeAttr) (props : GMIR.propertiesOf .g_zext) :
    riscv64LegalizerInfo.isLegal .g_zext #[dst, src] props =
      (LLT.ofType? dst == some (.scalar 32) && LLT.ofType? src == some (.scalar 16) ||
        LLT.ofType? dst == some (.scalar 64) &&
          (LLT.ofType? src == some (.scalar 16) || LLT.ofType? src == some (.scalar 32))) := by
  legalityCases dst src
  legalityRules

/-- A legal `g_ptrtoint` gives an `i64` from a pointer. -/
@[legality]
theorem isLegal_g_ptrtoint (dst src : TypeAttr) (props : GMIR.propertiesOf .g_ptrtoint) :
    riscv64LegalizerInfo.isLegal .g_ptrtoint #[dst, src] props =
      (LLT.ofType? dst == some (.scalar 64) && LLT.ofType? src == some (.pointer 0)) := by
  legalityCases dst src
  legalityRules

/-- A legal `g_inttoptr` gives a pointer from an `i64`. -/
@[legality]
theorem isLegal_g_inttoptr (dst src : TypeAttr) (props : GMIR.propertiesOf .g_inttoptr) :
    riscv64LegalizerInfo.isLegal .g_inttoptr #[dst, src] props =
      (LLT.ofType? dst == some (.pointer 0) && LLT.ofType? src == some (.scalar 64)) := by
  legalityCases dst src
  legalityRules

/-! ## Loads -/

/-- A legal `g_load` reads an `i64` of one bit or one, two, four or eight bytes, or a pointer of eight bytes,
from a pointer, at an alignment of at least the bytes read. -/
@[legality]
theorem isLegal_g_load (dst src : TypeAttr) (props : GMIR.propertiesOf .g_load) :
    riscv64LegalizerInfo.isLegal .g_load #[dst, src] props =
      (LLT.ofType? src == some (.pointer 0) &&
        (LLT.ofType? dst == some (.scalar 64) &&
            (props.size.toNat == 1 && decide (8 ≤ 8 * props.alignment.toNat) ||
              props.size.toNat == 8 && decide (8 ≤ 8 * props.alignment.toNat) ||
              props.size.toNat == 16 && decide (16 ≤ 8 * props.alignment.toNat) ||
              props.size.toNat == 32 && decide (32 ≤ 8 * props.alignment.toNat) ||
              props.size.toNat == 64 && decide (64 ≤ 8 * props.alignment.toNat)) ||
          LLT.ofType? dst == some (.pointer 0) &&
            props.size.toNat == 64 && decide (64 ≤ 8 * props.alignment.toNat))) := by
  legalityCases dst src
  legalityRules

end

end Veir
