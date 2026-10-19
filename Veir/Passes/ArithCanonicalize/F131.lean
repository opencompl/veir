import Veir.Passes.ArithCanonicalize.ConstSupport
import Veir.Passes.ArithCanonicalize.SelectSupport

/-! Constant-fold unsigned minimum for scalar integers. -/
namespace Veir.ArithCanonicalize.F131

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
open Veir.ArithCanonicalize.SelectSupport

private def folded (w : Nat) (a b : Int) : BitVec w :=
  let a := BitVec.ofInt w a
  let b := BitVec.ofInt w b
  if a.ule b then a else b

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let a ← MatchProg.operation (.arith .constant) #[] #[ty]
      let b ← MatchProg.operation (.arith .constant) #[] #[ty]
      let _ ← MatchProg.root (.arith .minui) #[a.res[0]!, b.res[0]!] #[ty]
      return (ty, a.properties, b.properties))
    (fun (ty, a, b) => do
      let p ← CreateProg.applyNative
        (Outputs := Handle OpCode (.prop (.arith .constant))) (ty, a, b)
        (fun (ty, a, b) => do
          let some intTy := ty.cast? IntegerType | none
          let a ← a.intAttr?
          let b ← b.intAttr?
          let bits := folded intTy.bitwidth a.value b.value
          some (.int (IntegerAttr.ofInt bits.toInt intTy)))
      CreateProg.operation (.arith .constant) #[] #[ty] p)
    (fun result => result)

theorem valid : Pattern.Valid pattern := by
  unfold pattern
  provePuddleValid
  simp only [IsTypeAttr.cast?_of]
  rintro ⟨w, s⟩ pa va _ ha pb vb _ hb p v _ hv
  obtain ⟨pa, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp ha
  obtain ⟨pb, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp hb
  obtain rfl := (minui_iff _ _ _ _).mp hv
  simp only [ArithConstantProperties.intAttr?, Option.bind_some]
  refine ⟨.int w (.val (folded w pa.value pb.value)), ?_, ?_⟩
  · apply (constant_iff _ _ _).mpr
    congr 1
    rw [ofInt_ofInt, BitVec.ofInt_toInt]
  · simp [folded, LLVM.Int.umin, RuntimeValue.isRefinedBy,
      LLVM.Int.isRefinedBy, Id.run]

end Veir.ArithCanonicalize.F131
