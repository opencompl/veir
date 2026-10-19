import Veir.Passes.ArithCanonicalize.ReassociationSupport

namespace Veir.ArithCanonicalize.TD003

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
open Veir.ArithCanonicalize.Reassociation

/-- Scalar `AddISubConstantLHS` rewrites `(a - x) + b` to `(a + b) - x`. -/
def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value ty
      let c0 ← MatchProg.operation (.arith .constant) #[] #[ty]
      let c1 ← MatchProg.operation (.arith .constant) #[] #[ty]
      let inner ← MatchProg.operation (.arith .subi) #[c0.res[0]!, x] #[ty]
      let root ← MatchProg.root (.arith .addi) #[inner.res[0]!, c1.res[0]!] #[ty]
      return (ty, x, c0.properties, c1.properties, inner.properties, root.properties))
    (fun (ty, x, c0, c1, p0, p1) => do
      let (newConst, flags) ← CreateProg.applyNative
        (Outputs := Handle OpCode (.prop (.arith .constant)) × Handle OpCode (.prop (.arith .subi)))
        (ty, c0, c1, p0, p1) (foldConstants .add)
      let c ← CreateProg.operation (.arith .constant) #[] #[ty] newConst
      CreateProg.operation (.arith .subi) #[c.res[0]!, x] #[ty] flags)
    (fun result => result)

theorem pattern_valid : Pattern.Valid pattern := by
  unfold pattern
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType, forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w, s⟩ x c0 v0 _ h0 c1 v1 _ h1 p v2 _ h2 q v3 _ h3
  obtain ⟨c0, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp h0
  obtain ⟨c1, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp h1
  obtain rfl := (subi_iff _ _ _ _ _).mp h2
  obtain rfl := (addi_iff _ _ _ _ _).mp h3
  simp only [foldConstants, IsTypeAttr.cast?_of, ArithConstantProperties.intAttr?]
  let a := BitVec.ofInt w c0.value
  let b := BitVec.ofInt w c1.value
  refine ⟨.int w (.val (a + b)), ?_, ?_⟩
  · apply (constant_iff _ _ _).mpr
    exact congrArg (fun bits => RuntimeValue.int w (.val bits))
      (BitwiseSupport.folded_bits (IntegerType.mk w s) (a + b)).symm
  refine ⟨_, (subi_iff _ _ _ _ _).mpr rfl, ?_⟩
  cases x with
  | poison => exact ⟨rfl, trivial⟩
  | val x =>
    have hs (hi : ¬ a.ssubOverflow x) (ho : ¬ (a - x).saddOverflow b)
        (hc : ¬ a.saddOverflow b) : ¬ (a + b).ssubOverflow x := by
      have hinner := BitVec.toInt_sub_of_not_ssubOverflow hi
      have hfold := BitVec.toInt_add_of_not_saddOverflow hc
      simp only [BitVec.saddOverflow, BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq] at ho ⊢
      omega
    have hu (hi : ¬ a.usubOverflow x) (ho : ¬ (a - x).uaddOverflow b)
        (hc : ¬ a.uaddOverflow b) : ¬ (a + b).usubOverflow x := by
      have hinner := BitVec.toNat_sub_of_not_usubOverflow hi
      have hfold := BitVec.toNat_add_of_not_uaddOverflow hc
      simp only [BitVec.uaddOverflow, BitVec.usubOverflow, decide_eq_true_eq] at hi ho hc ⊢
      omega
    refine ⟨rfl, ?_⟩
    simp only [LLVM.Int.cast_self, LLVM.Int.add, LLVM.Int.sub, LLVM.Int.isRefinedBy,
      Id.run, pure, Bool.and_eq_true, Bool.not_eq_true']
    grind

end Veir.ArithCanonicalize.TD003
