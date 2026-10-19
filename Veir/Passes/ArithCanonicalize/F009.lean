import Veir.Passes.ArithCanonicalize.ExtendedSupport
import Veir.Passes.ArithCanonicalize.ConstSupport

/-! Constant folding of both results of `arith.subui_extended`. -/
namespace Veir.ArithCanonicalize.F009

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle Veir.ArithCanonicalize
  Veir.ArithCanonicalize.ExtendedSupport

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let borrowTy ← MatchProg.type (Attr := IntegerType)
        (fun t => t = IntegerType.signless 1)
      let c0 ← MatchProg.operation (.arith .constant) #[] #[ty]
      let c1 ← MatchProg.operation (.arith .constant) #[] #[ty]
      MatchProg.matchNative (ty, c0.properties, c1.properties)
        (fun (ty, a, b) =>
          match a, b with
          | .int a, .int b =>
            (a.type : TypeAttr) == ty &&
            (b.type : TypeAttr) == ty
          | _, _ => false)
      let _ ← MatchProg.root (.arith .subui_extended)
        #[c0.res[0]!, c1.res[0]!] #[ty, borrowTy]
      return (ty, borrowTy, c0.properties, c1.properties))
    (fun (ty, borrowTy, c0, c1) => do
      let lowProps ← CreateProg.applyNative
          (Outputs := Handle OpCode (.prop (.arith .constant))) (ty, c0, c1)
          (fun (ty, c0, c1) => do
            let some intTy := ty.cast? IntegerType | none
            let c0 ← c0.intAttr?
            let c1 ← c1.intAttr?
            let a := BitVec.ofInt intTy.bitwidth c0.value
            let b := BitVec.ofInt intTy.bitwidth c1.value
            some (.int (IntegerAttr.ofInt (a - b).toInt intTy)))
      let highProps ← CreateProg.applyNative
          (Outputs := Handle OpCode (.prop (.arith .constant))) (ty, c0, c1)
          (fun (ty, c0, c1) => do
            let some intTy := ty.cast? IntegerType | none
            let c0 ← c0.intAttr?
            let c1 ← c1.intAttr?
            let a := BitVec.ofInt intTy.bitwidth c0.value
            let b := BitVec.ofInt intTy.bitwidth c1.value
            let bit := BitVec.ofBool (BitVec.usubOverflow a b)
            some (.int (IntegerAttr.ofInt bit.toInt (IntegerType.signless 1))))
      let low ← CreateProg.operation (.arith .constant) #[] #[ty] lowProps
      let high ← CreateProg.operation (.arith .constant) #[] #[borrowTy] highProps
      return (low.res[0]!, high.res[0]!))
    (fun (low, high) => #[low, high])

theorem valid : Pattern.Valid pattern := by
  unfold pattern
  provePuddleValid
  rintro ⟨w, s⟩ borrowTy ⟨cw, cs⟩ rfl hBorrow c0 v0 _ h0 c1 v1 _ h1
    _ r0 r1 _ hResult _
  cases hBorrow
  obtain ⟨c0, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp h0
  obtain ⟨c1, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp h1
  obtain ⟨rfl, rfl⟩ := (subui_extended_iff _ _ _ _ _).mp hResult
  simp only [IsTypeAttr.cast?_of, ArithConstantProperties.intAttr?, Option.bind_some]
  let a := BitVec.ofInt w c0.value
  let b := BitVec.ofInt w c1.value
  let bit := BitVec.ofBool (BitVec.usubOverflow a b)
  let lo := IntegerAttr.ofInt (a - b).toInt (IntegerType.mk w s)
  let hi := IntegerAttr.ofInt bit.toInt (IntegerType.signless 1)
  refine ⟨.int w (.val (BitVec.ofInt w lo.value)), ?_,
    .int 1 (.val (BitVec.ofInt 1 hi.value)), ?_, ?_⟩
  · exact (constant_iff _ _ _).mpr rfl
  · exact (constant_iff _ _ _).mpr rfl
  · have hlo : BitVec.ofInt w lo.value = a - b := by
      calc
        _ = BitVec.ofInt w (a - b).toInt := ofInt_ofInt _ _
        _ = _ := BitVec.ofInt_toInt
    have hhi : BitVec.ofInt 1 hi.value = bit := by
      calc
        _ = BitVec.ofInt 1 bit.toInt := ofInt_ofInt _ _
        _ = _ := BitVec.ofInt_toInt
    simp [LLVM.Int.sub, LLVM.Int.usubOverflowFlag, hlo, hhi, a, b, bit,
      RuntimeValue.isRefinedBy, LLVM.Int.isRefinedBy, Id.run]

end Veir.ArithCanonicalize.F009
