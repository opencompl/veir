import Veir.Passes.ArithCanonicalize.FoldBitwiseSupport

/-! `arith.ori(x, 0) -> x`. -/

namespace Veir.ArithCanonicalize.F058

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
open Veir.ArithCanonicalize

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value ty
      let zero ← matchConstant ty 0
      let _ ← MatchProg.root (.arith .ori) #[x, zero] #[ty]
      return x)
    pure
    (fun result => result)

theorem valid : Pattern.Valid pattern := by
  simp only [pattern, matchConstant]
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType,
    forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w⟩ x cstProp val propzero _ hinterpCst
  obtain ⟨_, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp hinterpCst
  simp at propzero
  intro opProp result _ hinterpOp
  obtain rfl := (ori_iff _ _ _ _ _).mp hinterpOp
  simpa [propzero] using or_zero_refines w x opProp.disjoint

end Veir.ArithCanonicalize.F058
