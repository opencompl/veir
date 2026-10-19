import Veir.Passes.ArithCanonicalize.SelectSupport

/-! Pinned fold `cmpi ne, x:i1, 0 -> x`. -/
namespace Veir.ArithCanonicalize.F084

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle Veir.ArithCanonicalize.SelectSupport

theorem ne_zero_refines (x : LLVM.Int 1) :
    RuntimeValue.int 1 (LLVM.Int.icmp x (.val (0#1)) .ne) ⊒ .int 1 x := by
  cases x with
  | poison => simp [LLVM.Int.icmp, RuntimeValue.isRefinedBy, LLVM.Int.isRefinedBy, Id.run]
  | val v =>
    rcases BitVec.eq_zero_or_eq_one v with h | h <;> subst v <;>
      simp [LLVM.Int.icmp, LLVM.IntPred.eval,
        RuntimeValue.isRefinedBy, LLVM.Int.isRefinedBy, Id.run]

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType) (fun t => t.bitwidth = 1)
      let x ← MatchProg.value ty
      let zero ← matchConstant ty 0
      let _ ← MatchProg.root (.arith .cmpi) #[x, zero] #[ty]
        (fun p => p.predicate == .ne)
      return x)
    pure
    (fun x => x)

theorem valid : Pattern.Valid pattern := by
  simp only [pattern, matchConstant]
  provePuddleValid
  rintro ty ⟨w, sign⟩ rfl hWidth x hx zeroProp zeroVal hZero _ hZeroInterp
    rootProp result hPred _ hResult
  dsimp at hWidth
  subst w
  obtain ⟨x, rfl⟩ := RuntimeValue.Conforms.integerType.mp hx
  obtain ⟨_, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp hZeroInterp
  simp at hZero
  obtain rfl := (cmpi_iff _ _ _ _ _).mp hResult
  cases x with
  | poison => simp [LLVM.Int.icmp, RuntimeValue.isRefinedBy, LLVM.Int.isRefinedBy, Id.run]
  | val v =>
    have hv := BitVec.eq_zero_or_eq_one v
    rcases hv with hv | hv <;> subst v <;>
      simp [hPred, hZero, LLVM.Int.icmp, LLVM.IntPred.eval,
        RuntimeValue.isRefinedBy, LLVM.Int.isRefinedBy, Id.run]

end Veir.ArithCanonicalize.F084
