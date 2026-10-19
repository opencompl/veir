import Veir.Passes.ArithCanonicalize.ShiftSupport

/-! `arith.shrsi(all_ones, x) -> all_ones`. -/

namespace Veir.ArithCanonicalize.F079

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
open Veir.ArithCanonicalize

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let ones ← MatchProg.operation (.arith .constant) #[] #[ty]
      MatchProg.matchNative (ty, ones.properties) (fun (ty, props) =>
        props.intAttr?.any fun attr =>
          (attr.type : TypeAttr) == ty &&
          (BitVec.ofInt attr.type.bitwidth attr.value) ==
            (BitVec.ofInt attr.type.bitwidth (-1)))
      let x ← MatchProg.value ty
      let _ ← MatchProg.root (.arith .shrsi) #[ones.res[0]!, x] #[ty]
      return ones.res[0]!)
    pure
    (fun ones => ones)

theorem valid : Pattern.Valid pattern := by
  unfold pattern
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType,
    forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w, signedness⟩ c vc _ hc x opProp result _ hresult hguard
  obtain ⟨c, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp hc
  obtain rfl := (shrsi_iff _ _ _ _ _).mp hresult
  simp only [ArithConstantProperties.intAttr?, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hguard
  obtain ⟨hty, hbits⟩ := hguard
  have htype : c.type = IntegerType.mk w signedness := by grind
  rw [htype] at hbits
  rw [hbits]
  exact ashr_allones_refines w x opProp.exact

end Veir.ArithCanonicalize.F079
