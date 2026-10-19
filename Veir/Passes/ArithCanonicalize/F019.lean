import Veir.Passes.ArithCanonicalize.ExtendedMoreSupport

/-! Pinned `mulsi_extended(x, 0) -> (0, 0)`. -/
namespace Veir.ArithCanonicalize.F019

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
  Veir.ArithCanonicalize.ExtendedSupport
  Veir.ArithCanonicalize.ExtendedMoreSupport

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value ty
      let zero ← matchConstant ty 0
      let _ ← MatchProg.root (.arith .mulsi_extended) #[x, zero] #[ty, ty]
      return zero)
    pure
    (fun zero => #[zero, zero])

theorem valid : Pattern.Valid pattern := by
  unfold pattern matchConstant
  provePuddleValid
  rintro ⟨w, s⟩ x hx c vc hZero _ hConst rootProps v0 v1 _ hResult
  obtain ⟨xv, rfl⟩ := RuntimeValue.Conforms.integerType.mp hx
  obtain ⟨_, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp hConst
  simp at hZero
  obtain ⟨rfl, rfl⟩ := (mulsi_extended_iff _ _ _ _ _).mp hResult
  simpa [hZero] using smul_zero xv

end Veir.ArithCanonicalize.F019
