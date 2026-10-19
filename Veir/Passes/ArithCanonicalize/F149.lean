import Veir.Passes.ArithCanonicalize.CastSupport

/-! Nested `trunci` fold. Keep only overflow flags shared by both truncations. -/
namespace Veir.ArithCanonicalize.F149

open Veir Veir.Puddle Veir.Data Veir.ArithCanonicalize.CastSupport

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let sourceTy ← MatchProg.type (Attr := IntegerType)
      let middleTy ← MatchProg.type (Attr := IntegerType)
      let resultTy ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value sourceTy
      let inner ← MatchProg.operation (.arith .trunci) #[x] #[middleTy]
      let root ← MatchProg.root (.arith .trunci) #[inner.res[0]!] #[resultTy]
      return (resultTy, x, inner.properties, root.properties))
    (fun (resultTy, x, inner, outer) => do
      let flags ← CreateProg.applyNative
        (Outputs := Handle OpCode (.prop (.arith .trunci))) (inner, outer)
        (fun (p, q) => some { attr := {
          nsw := p.attr.nsw && q.attr.nsw
          nuw := p.attr.nuw && q.attr.nuw } })
      CreateProg.operation (.arith .trunci) #[x] #[resultTy] flags)
    (fun result => result)

private theorem trunci_width {s : IntegerType.Signedness} {a b : Nat}
    {props : Veir.propertiesOf (.arith .trunci : OpCode)} {x : LLVM.Int a} {v : RuntimeValue}
    (h : InterpretsTo (.arith .trunci) props #[IntegerType.mk b s] #[.int a x] #[v]) :
    b < a := by
  apply Nat.lt_of_not_ge
  intro he
  have hi := h.2 .empty
  simp [interpretOp', Arith.interpretOp'] at hi
  simp only [Attribute.of_def, IsAttr.inject, he, ↓reduceDIte] at hi
  contradiction

private theorem trunc_nested {a b c : Nat} (x : LLVM.Int a) (hba : b < a) (hcb : c < b)
    (s₁ u₁ s₂ u₂ : Bool) :
    RuntimeValue.int c (LLVM.Int.trunc (LLVM.Int.trunc x b s₁ u₁ hba) c s₂ u₂ hcb) ⊒
      .int c (LLVM.Int.trunc x c (s₁ && s₂) (u₁ && u₂) (by omega)) := by
  cases x with
  | poison => simp [LLVM.Int.trunc, RuntimeValue.isRefinedBy, LLVM.Int.isRefinedBy, Id.run]
  | val v =>
    have ht : (v.truncate b).truncate c = v.truncate c :=
      BitVec.setWidth_setWidth_of_le v (by omega)
    have hs : ((v.truncate c).signExtend b).signExtend a = (v.truncate c).signExtend a := by
      apply BitVec.eq_of_toInt_eq
      simp only [BitVec.toInt_signExtend_of_le (Nat.le_of_lt hba),
        BitVec.toInt_signExtend_of_le (Nat.le_of_lt hcb),
        BitVec.toInt_signExtend_of_le (by omega : c ≤ a)]
    have hu : ((v.truncate c).zeroExtend b).zeroExtend a = (v.truncate c).zeroExtend a :=
      BitVec.setWidth_setWidth (by omega)
    simp only [RuntimeValue.isRefinedBy, LLVM.Int.trunc, Id.run, pure,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨trivial, ?_⟩
    simp only [LLVM.Int.cast_self]
    split
    · rename_i _ _ heq
      split at heq
      · contradiction
      split at heq
      · contradiction
      cases heq
      simp only [ht]
      split
      · trivial
      split
      · trivial
      split
      · grind only
      split
      · grind only
      rfl
    · trivial

theorem pattern_valid : Pattern.Valid pattern := by
  unfold pattern
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType, forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨a, sa⟩ ⟨b, sb⟩ ⟨c, sc⟩ x p inner _ hi q result _ ho
  have hba : b < a := trunci_width hi
  obtain rfl := (trunci_iff b a hba p x inner).mp hi
  have hcb : c < b := trunci_width ho
  obtain rfl := (trunci_iff c b hcb q _ result).mp ho
  refine ⟨.int c (LLVM.Int.trunc x c (p.attr.nsw && q.attr.nsw)
    (p.attr.nuw && q.attr.nuw) (Nat.lt_trans hcb hba)), ?_, ?_⟩
  · apply (trunci_iff c a (Nat.lt_trans hcb hba) _ x _).mpr
    rfl
  · exact trunc_nested x hba hcb p.attr.nsw p.attr.nuw q.attr.nsw q.attr.nuw

end Veir.ArithCanonicalize.F149
