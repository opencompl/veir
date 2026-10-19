import Veir.Passes.ArithCanonicalize.ReassociationSupport

namespace Veir.ArithCanonicalize.TD006

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
open Veir.ArithCanonicalize.Reassociation

/-- Scalar `MulIMulIConstant` rewrites `(x * a) * b` to `x * (a * b)`. -/
def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value ty
      let c0 ← MatchProg.operation (.arith .constant) #[] #[ty]
      let c1 ← MatchProg.operation (.arith .constant) #[] #[ty]
      MatchProg.matchNative (ty, c0.properties, c1.properties) (fun (ty, a, b) =>
        match a.intAttr?, b.intAttr? with
        | some x, some y => (x.type : TypeAttr) == ty && (y.type : TypeAttr) == ty
        | _, _ => false)
      let inner ← MatchProg.operation (.arith .muli) #[x, c0.res[0]!] #[ty]
      let root ← MatchProg.root (.arith .muli) #[inner.res[0]!, c1.res[0]!] #[ty]
      return (ty, x, c0.properties, c1.properties, inner.properties, root.properties))
    (fun (ty, x, c0, c1, p0, p1) => do
      let (newConst, flags) ← CreateProg.applyNative
        (Outputs := Handle OpCode (.prop (.arith .constant)) × Handle OpCode (.prop (.arith .muli)))
        (ty, c0, c1, p0, p1) (foldConstants .mul)
      let c ← CreateProg.operation (.arith .constant) #[] #[ty] newConst
      CreateProg.operation (.arith .muli) #[x, c.res[0]!] #[ty] flags)
    (fun result => result)

theorem pattern_valid : Pattern.Valid pattern := by
  unfold pattern
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType, forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w, s⟩ x c0 v0 _ h0 c1 v1 _ h1 p v2 _ h2 q v3 _ h3 _
  obtain ⟨c0, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp h0
  obtain ⟨c1, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp h1
  obtain rfl := (muli_iff _ _ _ _ _).mp h2
  obtain rfl := (muli_iff _ _ _ _ _).mp h3
  simp only [foldConstants, IsTypeAttr.cast?_of, ArithConstantProperties.intAttr?]
  let a := BitVec.ofInt w c0.value
  let b := BitVec.ofInt w c1.value
  refine ⟨.int w (.val (a * b)), ?_, ?_⟩
  · apply (constant_iff _ _ _).mpr
    exact congrArg (fun bits => RuntimeValue.int w (.val bits))
      (BitwiseSupport.folded_bits (IntegerType.mk w s) (a * b)).symm
  refine ⟨_, (muli_iff _ _ _ _ _).mpr rfl, ?_⟩
  cases x with
  | poison => exact ⟨rfl, trivial⟩
  | val x =>
    have hs (hi : ¬ x.smulOverflow a) (ho : ¬ (x * a).smulOverflow b)
        (hc : ¬ a.smulOverflow b) : ¬ x.smulOverflow (a * b) := by
      rw [← BitVec.smulOverflow_assoc hi hc]
      exact ho
    have hu (hi : ¬ x.umulOverflow a) (ho : ¬ (x * a).umulOverflow b)
        (hc : ¬ a.umulOverflow b) : ¬ x.umulOverflow (a * b) := by
      rw [← BitVec.umulOverflow_assoc hi hc]
      exact ho
    refine ⟨rfl, ?_⟩
    simp only [LLVM.Int.cast_self, LLVM.Int.mul, LLVM.Int.isRefinedBy,
      Id.run, pure, Bool.and_eq_true, Bool.not_eq_true']
    grind

end Veir.ArithCanonicalize.TD006
