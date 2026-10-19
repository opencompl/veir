import Veir.Dialects.Arith.Puddle

/-! `arith.divui(x, 1) -> x`. -/

namespace Veir.ArithCanonicalize.F024

open Veir
open Veir.Puddle
open Veir.Data
open Veir.ArithPuddle

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value ty
      let one ← matchConstant ty 1
      let _ ← MatchProg.root (.arith .divui) #[x, one] #[ty]
      return x)
    pure
    (fun x => x)

theorem valid : Pattern.Valid pattern := by
  simp only [pattern, matchConstant]
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType,
    forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w⟩ x cstProp val propone _ hinterpCst
  obtain ⟨_, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp hinterpCst
  intro divProp divVal _ hinterpDiv
  obtain ⟨_, rfl⟩ := (divui_iff _ _ _ _ _).mp hinterpDiv
  grind [udiv_one_refines]

end Veir.ArithCanonicalize.F024
