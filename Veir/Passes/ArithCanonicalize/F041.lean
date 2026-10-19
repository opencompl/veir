import Veir.Passes.ArithCanonicalize.SignedDivisionConstSupport
import Veir.Passes.ArithCanonicalize.BitwiseSupport

/-! Scalar `arith.ceildivsi` constant evaluation. -/

namespace Veir.ArithCanonicalize.F041

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
open Veir.ArithCanonicalize.BitwiseSupport
open Veir.ArithCanonicalize

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let c0 ← MatchProg.operation (.arith .constant) #[] #[ty]
      let c1 ← MatchProg.operation (.arith .constant) #[] #[ty]
      MatchProg.matchNative (ty, c0.properties, c1.properties)
        (fun (ty, a, b) =>
          match a, b with
          | .int a, .int b =>
            (a.type : TypeAttr) == ty &&
            (b.type : TypeAttr) == ty &&
            (BitVec.ofInt b.type.bitwidth b.value) != 0 &&
            !((BitVec.ofInt a.type.bitwidth a.value) ==
                BitVec.intMin a.type.bitwidth &&
              (BitVec.ofInt a.type.bitwidth b.value) ==
                BitVec.ofInt a.type.bitwidth (-1)) &&
            !(let x := BitVec.ofInt a.type.bitwidth a.value
              let y := BitVec.ofInt a.type.bitwidth b.value
              let q := x.sdiv y
              x != q * y && (x.slt 0 == y.slt 0) &&
                q.saddOverflow (BitVec.ofInt a.type.bitwidth 1))
          | _, _ => false)
      let _ ← MatchProg.root (.arith .ceildivsi) #[c0.res[0]!, c1.res[0]!] #[ty]
      return (ty, c0.properties, c1.properties))
    (fun (ty, c0, c1) => do
      let props ← CreateProg.applyNative
          (Outputs := Handle OpCode (.prop (.arith .constant))) (ty, c0, c1)
          (fun (ty, c0, c1) => do
            let some intTy := ty.cast? IntegerType | none
            let c0 ← c0.intAttr?
            let c1 ← c1.intAttr?
            let a := BitVec.ofInt intTy.bitwidth c0.value
            let b := BitVec.ofInt intTy.bitwidth c1.value
            some (.int (IntegerAttr.ofInt (Int.ofNat (sceilBits a b).toNat) intTy)))
      let result ← CreateProg.operation (.arith .constant) #[] #[ty] props
      return result.res[0]!)
    (fun result => result)

theorem valid : Pattern.Valid pattern := by
  unfold pattern
  provePuddleValid
  rintro ⟨w, signedness⟩ c0 v0 _ h0 c1 v1 _ h1 opProp v2 _ h2 _
  obtain ⟨c0, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp h0
  obtain ⟨c1, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp h1
  obtain ⟨hdiv, rfl⟩ := (Veir.ArithCanonicalize.ceildivsi_iff _ _ _ _).mp h2
  have hcast : (TypeAttr.of IntegerType (IntegerType.mk w signedness)).cast? IntegerType =
      some (IntegerType.mk w signedness) := by rfl
  simp only [hcast, ArithConstantProperties.intAttr?, Option.bind_some]
  let a : BitVec w := BitVec.ofInt w c0.value
  let b : BitVec w := BitVec.ofInt w c1.value
  let q := sceilBits a b
  let folded := IntegerAttr.ofInt (Int.ofNat q.toNat)
    (IntegerType.mk w signedness)
  refine ⟨.int w (.val (BitVec.ofInt w folded.value)), ?_, ?_⟩
  · apply (constant_iff _ _ _).mpr
    rfl
  · have hb : BitVec.ofInt w folded.value = q := folded_bits _ _
    rw [hb]
    exact sceil_const_refines w a b hdiv

end Veir.ArithCanonicalize.F041
