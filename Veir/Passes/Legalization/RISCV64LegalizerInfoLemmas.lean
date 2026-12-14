module

public import Veir.Passes.Legalization.RISCV64LegalizerInfo
import all Veir.Passes.Legalization.RISCV64LegalizerInfo
import all Veir.Passes.Legalization.LegalizerInfo
import all Veir.Dialects.GMIR.OpInfo
import all Veir.Data.GMIR.Basic
import all Veir.IR.Attribute

/-!
# The operations `riscv64LegalizerInfo` accepts

What `riscv64LegalizerInfo.isLegal` says about the types and properties of an operation. The
instruction-selection patterns match legal operations only, and their correctness proofs
(`Veir.Passes.InstructionSelection.Proofs`) start from these facts.
-/

namespace Veir

public section

attribute [local implicit_reducible] TypeAttr

/-! ## Types with a given low-level type -/

private theorem type_of_scalar64 (type : TypeAttr) (h : LLT.ofType? type = some (.scalar 64)) :
      ∃ s, type = TypeAttr.of IntegerType ⟨64, s⟩ := by
  rcases type with ⟨attr, hattr⟩
  cases attr <;> simp only [LLT.ofType?, Option.some.injEq, reduceCtorEq, LLT.scalar.injEq] at h
  rename_i integer
  rcases integer with ⟨w, s⟩
  cases h
  exact ⟨s, rfl⟩

private theorem type_of_pointer0 (type : TypeAttr) (h : LLT.ofType? type = some (.pointer 0)) :
      ∃ p : LLVM.PointerType, p.addressSpace = 0 ∧ type = TypeAttr.of LLVM.PointerType p := by
  rcases type with ⟨attr, hattr⟩
  cases attr <;> simp only [LLT.ofType?, Option.some.injEq, reduceCtorEq, LLT.pointer.injEq] at h
  rename_i p
  exact ⟨p, h, rfl⟩

private theorem ext_scalar_type (type : TypeAttr) (w : Nat)
    (h : LLT.ofType? type = some (.scalar w)) :
      ∃ s, type = TypeAttr.of IntegerType ⟨w, s⟩ := by
  rcases type with ⟨attr, hattr⟩
  cases attr <;> simp only [LLT.ofType?, Option.some.injEq, reduceCtorEq, LLT.scalar.injEq] at h
  rename_i integer
  rcases integer with ⟨width, s⟩
  cases h
  exact ⟨s, rfl⟩

/-- The type whose low-level type is a pointer. -/
private theorem pointer_type (type : TypeAttr) (n : Nat)
    (h : LLT.ofType? type = some (.pointer n)) :
      ∃ p, type = TypeAttr.of LLVM.PointerType p := by
  rcases type with ⟨attr, hattr⟩
  cases attr <;> simp only [LLT.ofType?, Option.some.injEq, reduceCtorEq, LLT.pointer.injEq] at h
  exact ⟨_, rfl⟩

/-! ## Comparisons, selects and freezes -/

private theorem query_icmp (q : LegalityQuery (GMIR.propertiesOf .g_icmp))
    (h : riscv64LegalizerInfo.getActionFor .g_icmp q = .legal) :
    q.getLLT! (.type 0) = .scalar 64 ∧
      (q.getLLT! (.type 1) = .scalar 64 ∨ q.getLLT! (.type 1) = .pointer 0) := by
  change (([LegalizeRule.legalForTypePairs [(.scalar 64, .scalar 64), (.scalar 64, .pointer 0)],
    LegalizeRule.minScalar (.type 1) 64, LegalizeRule.minScalar (.type 0) 64]).findSome? (· q)).getD .unsupported = .legal at h
  simp only [List.findSome?_cons, LegalizeRule.legalForTypePairs, LegalizeRule.legalIf,
    List.contains_cons, List.contains_nil, Bool.or_false] at h
  split at h
  · rename_i ht
    simp_all only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq]
    grind
  · simp only [LegalizeRule.minScalar, LegalizeRule.widenScalarIf] at h
    repeat' split at h <;> simp_all

private theorem legal_icmp_llt (dst src : TypeAttr) (props : GMIR.propertiesOf .g_icmp)
    (h : riscv64LegalizerInfo.isLegal .g_icmp #[dst, src] props = true) :
    LLT.ofType? dst = some (.scalar 64) ∧
      (LLT.ofType? src = some (.scalar 64) ∨ LLT.ofType? src = some (.pointer 0)) := by
  unfold LegalizerInfo.isLegal at h
  cases hq : LegalityQuery.ofTypes? #[dst, src] props with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    have hlegal : riscv64LegalizerInfo.getActionFor .g_icmp q = .legal := by
      split at h <;> simp_all
    have htypes := query_icmp q hlegal
    cases hd : LLT.ofType? dst <;> cases hs : LLT.ofType? src <;>
      simp [LegalityQuery.ofTypes?, Array.mapM, ↓Array.mapM.map, hd, hs] at hq
    cases hq
    simpa [LegalityQuery.getLLT!] using htypes

theorem isLegal_g_icmp_types (dst src : TypeAttr) (props : GMIR.propertiesOf .g_icmp)
    (h : riscv64LegalizerInfo.isLegal .g_icmp #[dst, src] props = true) :
    (∃ s, dst = TypeAttr.of IntegerType ⟨64, s⟩) ∧
      ((∃ s, src = TypeAttr.of IntegerType ⟨64, s⟩) ∨
        (∃ p : LLVM.PointerType, p.addressSpace = 0 ∧ src = TypeAttr.of LLVM.PointerType p)) := by
  obtain ⟨hd, hs | hs⟩ := legal_icmp_llt dst src props h
  · exact ⟨type_of_scalar64 dst hd, .inl (type_of_scalar64 src hs)⟩
  · exact ⟨type_of_scalar64 dst hd, .inr (type_of_pointer0 src hs)⟩

private theorem query_select (q : LegalityQuery (GMIR.propertiesOf .g_select))
    (h : riscv64LegalizerInfo.getActionFor .g_select q = .legal) :
    (q.getLLT! (.type 0) = .scalar 64 ∨ q.getLLT! (.type 0) = .pointer 0) ∧
      q.getLLT! (.type 1) = .scalar 64 := by
  change (([LegalizeRule.legalForTypePairs [(.scalar 64, .scalar 64), (.pointer 0, .scalar 64)],
    LegalizeRule.minScalar (.type 0) 64, LegalizeRule.minScalar (.type 1) 64]).findSome? (· q)).getD .unsupported = .legal at h
  simp only [List.findSome?_cons, LegalizeRule.legalForTypePairs, LegalizeRule.legalIf,
    List.contains_cons, List.contains_nil, Bool.or_false] at h
  split at h
  · rename_i ht
    simp_all only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq]
    grind
  · simp only [LegalizeRule.minScalar, LegalizeRule.widenScalarIf] at h
    repeat' split at h <;> simp_all

private theorem legal_select_llt (dst src : TypeAttr) (props : GMIR.propertiesOf .g_select)
    (h : riscv64LegalizerInfo.isLegal .g_select #[dst, src] props = true) :
    (LLT.ofType? dst = some (.scalar 64) ∨ LLT.ofType? dst = some (.pointer 0)) ∧
      LLT.ofType? src = some (.scalar 64) := by
  unfold LegalizerInfo.isLegal at h
  cases hq : LegalityQuery.ofTypes? #[dst, src] props with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    have hlegal : riscv64LegalizerInfo.getActionFor .g_select q = .legal := by
      split at h <;> simp_all
    have htypes := query_select q hlegal
    cases hd : LLT.ofType? dst <;> cases hs : LLT.ofType? src <;>
      simp [LegalityQuery.ofTypes?, Array.mapM, ↓Array.mapM.map, hd, hs] at hq
    cases hq
    simpa [LegalityQuery.getLLT!] using htypes

theorem isLegal_g_select_types (dst cond : TypeAttr) (props : GMIR.propertiesOf .g_select)
    (h : riscv64LegalizerInfo.isLegal .g_select #[dst, cond] props = true) :
    ((∃ s, dst = TypeAttr.of IntegerType ⟨64, s⟩) ∨
      (∃ p : LLVM.PointerType, p.addressSpace = 0 ∧ dst = TypeAttr.of LLVM.PointerType p)) ∧
      (∃ s, cond = TypeAttr.of IntegerType ⟨64, s⟩) := by
  obtain ⟨hd | hd, hc⟩ := legal_select_llt dst cond props h
  · exact ⟨.inl (type_of_scalar64 dst hd), type_of_scalar64 cond hc⟩
  · exact ⟨.inr (type_of_pointer0 dst hd), type_of_scalar64 cond hc⟩

private theorem query_freeze (q : LegalityQuery (GMIR.propertiesOf .g_freeze))
    (h : riscv64LegalizerInfo.getActionFor .g_freeze q = .legal) :
    q.getLLT! (.type 0) = .scalar 64 := by
  change (([LegalizeRule.legalFor [LLT.scalar 64],
    LegalizeRule.minScalar (.type 0) 64]).findSome? (· q)).getD .unsupported = .legal at h
  simp only [List.findSome?_cons, LegalizeRule.legalFor, LegalizeRule.legalIf,
    List.contains_cons, List.contains_nil, Bool.or_false] at h
  split at h
  · rename_i ht
    simp_all
  · simp only [LegalizeRule.minScalar, LegalizeRule.widenScalarIf] at h
    repeat' split at h <;> simp_all

private theorem legal_freeze_llt (dst : TypeAttr) (props : GMIR.propertiesOf .g_freeze)
    (h : riscv64LegalizerInfo.isLegal .g_freeze #[dst] props = true) :
    LLT.ofType? dst = some (.scalar 64) := by
  unfold LegalizerInfo.isLegal at h
  cases hq : LegalityQuery.ofTypes? #[dst] props with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    have hlegal : riscv64LegalizerInfo.getActionFor .g_freeze q = .legal := by
      split at h <;> simp_all
    have htypes := query_freeze q hlegal
    cases hd : LLT.ofType? dst <;>
      simp [LegalityQuery.ofTypes?, Array.mapM, ↓Array.mapM.map, hd] at hq
    cases hq
    simpa [LegalityQuery.getLLT!] using htypes

/-- A legal `g_freeze` is on `i64`. -/
theorem isLegal_g_freeze_types (dst : TypeAttr) (props : GMIR.propertiesOf .g_freeze)
    (h : riscv64LegalizerInfo.isLegal .g_freeze #[dst] props = true) :
    ∃ s, dst = TypeAttr.of IntegerType ⟨64, s⟩ :=
  type_of_scalar64 dst (legal_freeze_llt dst props h)

/-! ## Extensions and pointer casts -/

private theorem ext_query (op : GMIR) (hop : op = .g_sext ∨ op = .g_zext)
    (q : LegalityQuery (GMIR.propertiesOf op))
    (h : riscv64LegalizerInfo.getActionFor op q = .legal) :
    q.getLLT! (.type 0) = .scalar 32 ∨ q.getLLT! (.type 0) = .scalar 64 := by
  rcases hop with rfl | rfl
  all_goals
    unfold LegalizerInfo.getActionFor at h
    dsimp only [riscv64LegalizerInfo] at h
    simp only [List.findSome?_cons, LegalizeRule.legalForTypePairs, LegalizeRule.legalIf,
      List.contains_cons, List.contains_nil, Bool.or_false] at h
    split at h
    · rename_i ht
      simp_all only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq, s32, s64]
      grind
    · simp only [LegalizeRule.lowerIf] at h
      repeat' split at h <;> simp_all

theorem isLegal_ext_result (op : GMIR) (hop : op = .g_sext ∨ op = .g_zext)
    (dst src : TypeAttr) (props : GMIR.propertiesOf op)
    (h : riscv64LegalizerInfo.isLegal op #[dst, src] props = true) :
    (∃ s, dst = TypeAttr.of IntegerType ⟨32, s⟩) ∨
      (∃ s, dst = TypeAttr.of IntegerType ⟨64, s⟩) := by
  unfold LegalizerInfo.isLegal at h
  cases hq : LegalityQuery.ofTypes? #[dst, src] props with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    have hlegal : riscv64LegalizerInfo.getActionFor op q = .legal := by
      split at h <;> simp_all
    have htypes := ext_query op hop q hlegal
    cases hd : LLT.ofType? dst <;> cases hs : LLT.ofType? src <;>
      simp [LegalityQuery.ofTypes?, Array.mapM, ↓Array.mapM.map, hd, hs] at hq
    cases hq
    change _ = LLT.scalar 32 ∨ _ = LLT.scalar 64 at htypes
    rcases htypes with htypes | htypes
    · exact .inl (ext_scalar_type dst 32 (htypes ▸ hd))
    · exact .inr (ext_scalar_type dst 64 (htypes ▸ hd))

/-- The types `riscv64LegalizerInfo` accepts for `g_ptrtoint`: an `i64` from a pointer. -/
theorem isLegal_ptrtoint_types (dst src : TypeAttr) (props : GMIR.propertiesOf .g_ptrtoint)
    (h : riscv64LegalizerInfo.isLegal .g_ptrtoint #[dst, src] props = true) :
    (∃ s, dst = TypeAttr.of IntegerType ⟨64, s⟩) ∧ ∃ p, src = TypeAttr.of LLVM.PointerType p := by
  unfold LegalizerInfo.isLegal at h
  cases hq : LegalityQuery.ofTypes? #[dst, src] props with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    have hlegal : riscv64LegalizerInfo.getActionFor .g_ptrtoint q = .legal := by
      split at h <;> simp_all
    unfold LegalizerInfo.getActionFor at hlegal
    dsimp only [riscv64LegalizerInfo] at hlegal
    simp only [List.findSome?_cons, List.findSome?_nil, LegalizeRule.legalForTypePairs,
      LegalizeRule.legalIf, List.contains_cons, List.contains_nil, Bool.or_false, s64, p0] at hlegal
    cases hd : LLT.ofType? dst <;> cases hs : LLT.ofType? src <;>
      simp [LegalityQuery.ofTypes?, Array.mapM, ↓Array.mapM.map, hd, hs] at hq
    subst hq
    rename_i a b
    simp only [LegalityQuery.getLLT!, show (#[a, b] : Array LLT)[0]! = a from rfl,
      show (#[a, b] : Array LLT)[1]! = b from rfl, beq_iff_eq, Prod.mk.injEq] at hlegal
    by_cases hpair : a = .scalar 64 ∧ b = .pointer 0
    · obtain ⟨rfl, rfl⟩ := hpair
      exact ⟨ext_scalar_type dst 64 hd, pointer_type src 0 hs⟩
    · simp [hpair] at hlegal

/-- The types `riscv64LegalizerInfo` accepts for `g_inttoptr`: a pointer from an `i64`. -/
theorem isLegal_inttoptr_types (dst src : TypeAttr) (props : GMIR.propertiesOf .g_inttoptr)
    (h : riscv64LegalizerInfo.isLegal .g_inttoptr #[dst, src] props = true) :
    (∃ p, dst = TypeAttr.of LLVM.PointerType p) ∧ ∃ s, src = TypeAttr.of IntegerType ⟨64, s⟩ := by
  unfold LegalizerInfo.isLegal at h
  cases hq : LegalityQuery.ofTypes? #[dst, src] props with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    have hlegal : riscv64LegalizerInfo.getActionFor .g_inttoptr q = .legal := by
      split at h <;> simp_all
    unfold LegalizerInfo.getActionFor at hlegal
    dsimp only [riscv64LegalizerInfo] at hlegal
    simp only [List.findSome?_cons, List.findSome?_nil, LegalizeRule.legalForTypePairs,
      LegalizeRule.legalIf, List.contains_cons, List.contains_nil, Bool.or_false, s64, p0] at hlegal
    cases hd : LLT.ofType? dst <;> cases hs : LLT.ofType? src <;>
      simp [LegalityQuery.ofTypes?, Array.mapM, ↓Array.mapM.map, hd, hs] at hq
    subst hq
    rename_i a b
    simp only [LegalityQuery.getLLT!, show (#[a, b] : Array LLT)[0]! = a from rfl,
      show (#[a, b] : Array LLT)[1]! = b from rfl, beq_iff_eq, Prod.mk.injEq] at hlegal
    by_cases hpair : a = .pointer 0 ∧ b = .scalar 64
    · obtain ⟨rfl, rfl⟩ := hpair
      exact ⟨pointer_type dst 0 hd, ext_scalar_type src 64 hs⟩
    · simp [hpair] at hlegal

/-! ## Loads -/

private theorem query_load (q : LegalityQuery (GMIR.propertiesOf .g_load))
    (h : riscv64LegalizerInfo.getActionFor .g_load q = .legal) :
    ((q.getLLT! (.type 0) = .scalar 64 ∨ q.getLLT! (.type 0) = .pointer 0) ∧
      q.getLLT! (.type 1) = .pointer 0) ∧
      (q.getLLT! (.type 0) = .pointer 0 → q.properties.size.toNat = 64) ∧
      (q.properties.size.toNat = 1 ∨ q.properties.size.toNat = 8 ∨ q.properties.size.toNat = 16 ∨
        q.properties.size.toNat = 32 ∨ q.properties.size.toNat = 64) := by
  change (([LegalizeRule.legalForTypesWithMemDesc
    [⟨.scalar 64, .pointer 0, 1, 8⟩, ⟨.scalar 64, .pointer 0, 8, 8⟩, ⟨.scalar 64, .pointer 0, 16, 16⟩,
      ⟨.scalar 64, .pointer 0, 32, 32⟩, ⟨.scalar 64, .pointer 0, 64, 64⟩,
      ⟨.pointer 0, .pointer 0, 64, 64⟩],
    LegalizeRule.widenScalarToNextPow2 (.type 0), LegalizeRule.minScalar (.type 0) 64]).findSome?
      (· q)).getD .unsupported = .legal at h
  simp only [List.findSome?_cons, LegalizeRule.legalForTypesWithMemDesc, LegalizeRule.legalIf,
    List.any_cons, List.any_nil, Bool.or_false] at h
  split at h
  · rename_i ht
    split at ht
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with h | h | h | h | h | h
      all_goals
        refine ⟨⟨by first | exact .inl h.1.1.1 | exact .inr h.1.1.1, h.1.1.2⟩, ?_, ?_⟩
        · intro hp
          first
          | exact h.1.2
          | have impossible := hp.symm.trans h.1.1.1
            cases impossible
        · simp [h.1.2]
    · contradiction
  · simp only [LegalizeRule.widenScalarToNextPow2, LegalizeRule.minScalar,
      LegalizeRule.widenScalarIf] at h
    cases ht : q.getLLT! (.type 0) with
    | scalar width =>
      by_cases hp : width.nextPowerOfTwo = width <;>
        simp only [ht, hp, ↓reduceIte] at h <;>
        repeat' split at h <;> simp_all
      all_goals cases h
    | pointer space =>
      simp only [ht] at h
      repeat' split at h <;> simp_all

/-- Legal RISC-V generic loads use a 64-bit result and a pointer address. -/
theorem isLegal_g_load_types (dst src : TypeAttr) (props : GMIR.propertiesOf .g_load)
    (h : riscv64LegalizerInfo.isLegal .g_load #[dst, src] props = true) :
    ((∃ sign, dst = TypeAttr.of IntegerType ⟨64, sign⟩) ∨
      (∃ p : LLVM.PointerType, p.addressSpace = 0 ∧ dst = TypeAttr.of LLVM.PointerType p)) ∧
      (∃ p : LLVM.PointerType, p.addressSpace = 0 ∧ src = TypeAttr.of LLVM.PointerType p) := by
  have hllt : (LLT.ofType? dst = some (.scalar 64) ∨ LLT.ofType? dst = some (.pointer 0)) ∧
      LLT.ofType? src = some (.pointer 0) := by
    unfold LegalizerInfo.isLegal at h
    cases hq : LegalityQuery.ofTypes? #[dst, src] props with
    | none => simp [hq] at h
    | some q =>
      simp only [hq] at h
      have hlegal : riscv64LegalizerInfo.getActionFor .g_load q = .legal := by
        split at h <;> simp_all
      have htypes := (query_load q hlegal).1
      cases hd : LLT.ofType? dst <;> cases hs : LLT.ofType? src <;>
        simp [LegalityQuery.ofTypes?, Array.mapM, ↓Array.mapM.map, hd, hs] at hq
      cases hq
      simpa [LegalityQuery.getLLT!] using htypes
  rcases hllt with ⟨hd, hs⟩
  constructor
  · rcases hd with hd | hd
    · left
      rcases dst with ⟨attr, ht⟩
      cases attr <;> simp only [LLT.ofType?, Option.some.injEq, reduceCtorEq, LLT.scalar.injEq] at hd
      rename_i integer
      rcases integer with ⟨w, sign⟩
      cases hd
      exact ⟨sign, rfl⟩
    · right
      rcases dst with ⟨attr, ht⟩
      cases attr <;> simp only [LLT.ofType?, Option.some.injEq, reduceCtorEq, LLT.pointer.injEq] at hd
      rename_i p
      exact ⟨p, hd, rfl⟩
  · rcases src with ⟨attr, ht⟩
    cases attr <;> simp only [LLT.ofType?, Option.some.injEq, reduceCtorEq, LLT.pointer.injEq] at hs
    rename_i p
    exact ⟨p, hs, rfl⟩

/-- A pointer-valued legal load reads all sixty-four pointer bits. -/
theorem isLegal_g_load_pointer_size (dst : LLVM.PointerType) (src : TypeAttr)
    (props : GMIR.propertiesOf .g_load)
    (h : riscv64LegalizerInfo.isLegal .g_load #[TypeAttr.of LLVM.PointerType dst, src] props = true) :
    props.size.toNat = 64 := by
  unfold LegalizerInfo.isLegal at h
  cases hq : LegalityQuery.ofTypes? #[TypeAttr.of LLVM.PointerType dst, src] props with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    have hlegal : riscv64LegalizerInfo.getActionFor .g_load q = .legal := by
      split at h <;> simp_all
    have htypes := query_load q hlegal
    have hd : LLT.ofType? (TypeAttr.of LLVM.PointerType dst) = some (.pointer dst.addressSpace) := by
      simp [LLT.ofType?, TypeAttr.of_def, ←Attribute.llvmPointerType_eq_of]
    cases hs : LLT.ofType? src <;>
      simp [LegalityQuery.ofTypes?, Array.mapM, ↓Array.mapM.map, hd, hs] at hq
    cases hq
    simp only [LegalityQuery.getLLT!] at htypes
    rcases htypes.1.1 with impossible | hp
    · cases impossible
    · exact htypes.2.1 hp

/-- A legal load reads one bit or one, two, four or eight bytes. -/
theorem isLegal_g_load_size (dst src : TypeAttr) (props : GMIR.propertiesOf .g_load)
    (h : riscv64LegalizerInfo.isLegal .g_load #[dst, src] props = true) :
    props.size.toNat = 1 ∨ props.size.toNat = 8 ∨ props.size.toNat = 16 ∨
      props.size.toNat = 32 ∨ props.size.toNat = 64 := by
  unfold LegalizerInfo.isLegal at h
  cases hq : LegalityQuery.ofTypes? #[dst, src] props with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    have hlegal : riscv64LegalizerInfo.getActionFor .g_load q = .legal := by
      split at h <;> simp_all
    have hsize := (query_load q hlegal).2.2
    cases hd : LLT.ofType? dst <;> cases hs : LLT.ofType? src <;>
      simp [LegalityQuery.ofTypes?, Array.mapM, ↓Array.mapM.map, hd, hs] at hq
    cases hq
    exact hsize

end

end Veir
