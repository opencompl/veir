import Veir.Passes.ArithCanonicalize.SelectMinMaxSupport

/-! Pinned `SelectCmpIUgeToMinUI`, with the exact `slt` predicate guard. -/
namespace Veir.ArithCanonicalize.TD044

open Veir Veir.Puddle Veir.Data Veir.ArithCanonicalize.SelectSupport
open Veir.ArithCanonicalize.SelectMinMaxSupport

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let boolTy ← MatchProg.type (Attr := IntegerType) (fun t => t.bitwidth = 1)
      let a ← MatchProg.value ty
      let b ← MatchProg.value ty
      let cmp ← MatchProg.operation (.arith .cmpi) #[a, b] #[boolTy]
        (fun p => p.predicate == .uge)
      let _ ← MatchProg.root (.arith .select) #[cmp.res[0]!, b, a] #[ty]
      return (ty, a, b))
    (fun (ty, a, b) => do
      let props ← CreateProg.property (.arith .minui) ()
      CreateProg.operation (.arith .minui) #[a, b] #[ty] props)
    (fun result => result)

theorem pattern_valid : Pattern.Valid pattern := by
  simp only [pattern]
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType,
    forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w⟩ ⟨bw, s⟩ boolTy hType hWidth a b cmpProp cmpVal hPred _ hCmp rootProp result _ hResult
  cases hType
  cases boolTy with
  | mk n sign =>
    dsimp at hWidth
    subst n
    obtain rfl := (cmpi_iff _ _ _ _ _).mp hCmp
    obtain rfl := (select_iff _ _ _ _ _).mp hResult
    refine ⟨.int w (LLVM.Int.umin a b), ?_, ?_⟩
    · exact (minui_iff _ _ _ _).mpr rfl
    · simpa [hPred] using select_uge_umin_inverse a b

end Veir.ArithCanonicalize.TD044
