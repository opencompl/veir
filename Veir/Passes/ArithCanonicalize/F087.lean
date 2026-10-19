import Veir.Passes.ArithCanonicalize.ConstSupport
import Veir.Passes.ArithCanonicalize.SelectSupport

/-! Constant-fold scalar integer comparison under all ten predicates. -/
namespace Veir.ArithCanonicalize.F087

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
open Veir.ArithCanonicalize.SelectSupport

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let boolTy ← MatchProg.type (Attr := IntegerType)
        (fun t => t == IntegerType.signless 1)
      let a ← MatchProg.operation (.arith .constant) #[] #[ty]
      let b ← MatchProg.operation (.arith .constant) #[] #[ty]
      let root ← MatchProg.root (.arith .cmpi) #[a.res[0]!, b.res[0]!] #[boolTy]
      return (ty, boolTy, a.properties, b.properties, root.properties))
    (fun (ty, boolTy, a, b, root) => do
      let p ← CreateProg.applyNative
        (Outputs := Handle OpCode (.prop (.arith .constant))) (ty, a, b, root)
        (fun (ty, a, b, root) => do
          let some intTy := ty.cast? IntegerType | none
          let a ← a.intAttr?
          let b ← b.intAttr?
          let x := BitVec.ofInt intTy.bitwidth a.value
          let y := BitVec.ofInt intTy.bitwidth b.value
          let bit : Int := if LLVM.IntPred.eval root.predicate x y then 1 else 0
          some (.int (IntegerAttr.ofInt bit (IntegerType.signless 1))))
      CreateProg.operation (.arith .constant) #[] #[boolTy] p)
    (fun result => result)

theorem valid : Pattern.Valid pattern := by
  unfold pattern
  provePuddleValid
  simp only [IsTypeAttr.cast?_of]
  rintro ⟨w, s⟩ boolTy ⟨bw, bs⟩ hTy hBool pa va _ ha pb vb _ hb p v _ hv
  cases hTy
  cases hBool
  obtain ⟨pa, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp ha
  obtain ⟨pb, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp hb
  obtain rfl := (cmpi_iff _ _ _ _ _).mp hv
  simp only [ArithConstantProperties.intAttr?, Option.bind_some]
  refine ⟨.int 1 (.val (BitVec.ofBool
    (LLVM.IntPred.eval p.predicate
      (BitVec.ofInt w pa.value) (BitVec.ofInt w pb.value)))), ?_, ?_⟩
  · apply (constant_iff _ _ _).mpr
    simp [IntegerAttr.ofInt, IntegerAttr.normalizeValue]
    cases h : LLVM.IntPred.eval p.predicate
      (BitVec.ofInt w pa.value) (BitVec.ofInt w pb.value) <;> rfl
  · simp [LLVM.Int.icmp, RuntimeValue.isRefinedBy, LLVM.Int.isRefinedBy, Id.run]

end Veir.ArithCanonicalize.F087
