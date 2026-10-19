import Veir.Passes.ArithCanonicalize.FoldBitwiseSupport

/-! `arith.andi(arith.xori(x, all_ones), x) -> 0`. -/

namespace Veir.ArithCanonicalize.F055

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
open Veir.ArithCanonicalize

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value ty
      let ones ← MatchProg.operation (.arith .constant) #[] #[ty]
      MatchProg.matchNative (ty, ones.properties) (fun (ty, props) =>
        props.intAttr?.any fun attr =>
          (attr.type : TypeAttr) == ty &&
          (BitVec.ofInt attr.type.bitwidth attr.value) ==
            (BitVec.ofInt attr.type.bitwidth (-1)))
      let complement ← MatchProg.operation (.arith .xori) #[x, ones.res[0]!] #[ty]
      let _ ← MatchProg.root (.arith .andi) #[complement.res[0]!, x] #[ty]
      return ty)
    (fun ty => createConstant ty 0)
    (fun zero => zero)

theorem valid : Pattern.Valid pattern := by
  unfold pattern createConstant
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType,
    forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w, signedness⟩ x c vc _ hc _ vx _ hx _ va _ ha hguard
  obtain ⟨c, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp hc
  obtain rfl := (xori_iff _ _ _ _).mp hx
  obtain rfl := (andi_iff _ _ _ _).mp ha
  simp only [ArithConstantProperties.intAttr?, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hguard
  obtain ⟨hty, hbits⟩ := hguard
  have htype : c.type = IntegerType.mk w signedness := by grind
  rw [htype] at hbits
  simp only [IsTypeAttr.cast?_of, Option.bind_some]
  refine ⟨.int w (.val 0), ?_, ?_⟩
  · apply (constant_iff _ _ _).mpr
    simp [IntegerAttr.ofInt, IntegerAttr.normalizeValue]
  · rw [hbits]
    exact and_complement_comm_refines w x

end Veir.ArithCanonicalize.F055
