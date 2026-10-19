import Veir.Passes.ArithCanonicalize.ShiftSupport

/-! `arith.shli(x, 0) -> x`. -/

namespace Veir.ArithCanonicalize.F069

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
open Veir.ArithCanonicalize

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value ty
      let zero ← matchConstant ty 0
      let _ ← MatchProg.root (.arith .shli) #[x, zero] #[ty]
      return x)
    pure
    (fun x => x)

theorem valid : Pattern.Valid pattern := by
  simp only [pattern, matchConstant]
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType,
    forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w⟩ x cstProp val propzero _ hinterpCst
  obtain ⟨_, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp hinterpCst
  simp at propzero
  intro opProp result _ hinterpOp
  obtain rfl := (shli_iff _ _ _ _ _).mp hinterpOp
  simpa [propzero] using shl_zero_count_refines w x opProp.attr.nsw opProp.attr.nuw

end Veir.ArithCanonicalize.F069
