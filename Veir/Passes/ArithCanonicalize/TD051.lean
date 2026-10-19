import Veir.Passes.ArithCanonicalize.BitwiseExtensionSupport

/-! Pinned `andi(extsi(x), extsi(y)) -> extsi(andi(x,y))`. -/
namespace Veir.ArithCanonicalize.TD051

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
  Veir.ArithCanonicalize.CastSupport
  Veir.ArithCanonicalize.BitwiseExtensionSupport

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let sourceTy ← MatchProg.type (Attr := IntegerType)
      let resultTy ← MatchProg.type (Attr := IntegerType)
      let _ ← MatchProg.matchNative (sourceTy, resultTy)
        (fun (sourceTy, resultTy) =>
          match sourceTy.cast? IntegerType, resultTy.cast? IntegerType with
          | some a, some b => a.bitwidth < b.bitwidth
          | _, _ => false)
      let x ← MatchProg.value sourceTy
      let y ← MatchProg.value sourceTy
      let extX ← MatchProg.operation (.arith .extsi) #[x] #[resultTy]
      let extY ← MatchProg.operation (.arith .extsi) #[y] #[resultTy]
      let _ ← MatchProg.root (.arith .andi)
        #[extX.res[0]!, extY.res[0]!] #[resultTy]
      return (sourceTy, resultTy, x, y))
    (fun (sourceTy, resultTy, x, y) => do
      let andProps ← CreateProg.property (.arith .andi) ()
      let smallAnd ← CreateProg.operation (.arith .andi) #[x, y] #[sourceTy] andProps
      let extProps ← CreateProg.property (.arith .extsi) ()
      CreateProg.operation (.arith .extsi) #[smallAnd.res[0]!] #[resultTy] extProps)
    (fun result => result)

theorem valid : Pattern.Valid pattern := by
  simp only [pattern]
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType,
    forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨a, sa⟩ ⟨b, sb⟩ x y pX vX _ hX pY vY _ hY rootProps result _ hResult hWidths
  simp only [IsTypeAttr.cast?_of, decide_eq_true_eq] at hWidths
  obtain rfl := (extsi_iff a b hWidths x vX).mp hX
  obtain rfl := (extsi_iff a b hWidths y vY).mp hY
  obtain rfl := (andi_iff b _ _ _).mp hResult
  refine ⟨.int a (LLVM.Int.and x y), ?_, .int b (LLVM.Int.sext (LLVM.Int.and x y) b hWidths), ?_, ?_⟩
  · exact (andi_iff a x y _).mpr rfl
  · exact (extsi_iff a b hWidths (LLVM.Int.and x y) _).mpr rfl
  · exact sext_and x y hWidths

end Veir.ArithCanonicalize.TD051
