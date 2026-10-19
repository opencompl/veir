import Veir.Passes.ArithCanonicalize.FoldBitwiseSupport

/-! `arith.ori(arith.xori(x, all_ones), x) -> 0`. -/

namespace Veir.ArithCanonicalize.F061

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
      let _ ← MatchProg.root (.arith .ori) #[complement.res[0]!, x] #[ty]
      return ones.res[0]!)
    pure
    (fun ones => ones)

theorem valid : Pattern.Valid pattern := by
  unfold pattern
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType,
    forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w, signedness⟩ x c vc _ hc _ vx _ hx _ va _ ha hguard
  obtain ⟨c, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp hc
  obtain rfl := (xori_iff _ _ _ _).mp hx
  obtain rfl := (ori_iff _ _ _ _ _).mp ha
  simp only [ArithConstantProperties.intAttr?, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hguard
  obtain ⟨hty, hbits⟩ := hguard
  have htype : c.type = IntegerType.mk w signedness := by grind
  rw [htype] at hbits
  rw [hbits]
  exact or_complement_comm_refines w x _

end Veir.ArithCanonicalize.F061
