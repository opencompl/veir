import Veir.Passes.ArithCanonicalize.ExtendedFoldSupport

/-! `arith.subui_extended(x, 0) -> (x, false)`. -/

namespace Veir.ArithCanonicalize.F007

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
open Veir.ArithCanonicalize Veir.ArithCanonicalize.ExtendedSupport

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let carryTy ← MatchProg.type (Attr := IntegerType)
        (fun t => t == IntegerType.signless 1)
      let x ← MatchProg.value ty
      let zero ← matchConstant ty 0
      let _ ← MatchProg.root (.arith .subui_extended)
        #[x, zero] #[ty, carryTy]
      return (carryTy, x))
    (fun (carryTy, x) => do
      let falseFlag ← createConstant carryTy 0
      return (x, falseFlag))
    (fun (x, flag) => #[x, flag])

theorem valid : Pattern.Valid pattern := by
  unfold pattern matchConstant createConstant
  provePuddleValid
  rintro ⟨w, s⟩ carryTy ⟨cw, t⟩ hTy hSign x hx c vc hc0 _ hc _ v0 v1 _ hi
  cases hTy
  cases hSign
  obtain ⟨xv, rfl⟩ := RuntimeValue.Conforms.integerType.mp hx
  obtain ⟨c, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp hc
  simp at hc0
  obtain ⟨rfl, rfl⟩ := (subui_extended_iff _ _ _ _ _).mp hi
  simp only [IsTypeAttr.cast?_of, Option.bind_some]
  refine ⟨.int 1 (.val 0), ?_, ?_, ?_⟩
  · apply (constant_iff _ _ _).mpr
    simp [IntegerAttr.ofInt, IntegerAttr.normalizeValue]
  · simpa [hc0] using (usub_zero_extended_refines w xv).1
  · simpa [hc0] using (usub_zero_extended_refines w xv).2

end Veir.ArithCanonicalize.F007
