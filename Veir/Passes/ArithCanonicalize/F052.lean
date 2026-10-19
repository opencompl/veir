import Veir.Passes.ArithCanonicalize.FoldBitwiseSupport

/-! `arith.andi(x, 0) -> zero`. -/

namespace Veir.ArithCanonicalize.F052

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
open Veir.ArithCanonicalize

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value ty
      let zero ← matchConstant ty 0
      let _ ← MatchProg.root (.arith .andi) #[x, zero] #[ty]
      return zero)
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
  obtain rfl := (andi_iff _ _ _ _).mp hinterpOp
  simpa [propzero] using and_zero_refines w x

end Veir.ArithCanonicalize.F052
