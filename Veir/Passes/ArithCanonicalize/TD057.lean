import Veir.Passes.ArithCanonicalize.CastSupport
import Veir.Passes.ArithCanonicalize.ShiftSupport

/-! `TruncIShrSIToTrunciShrUI` retains `exact` and `nuw`, dropping `nsw`. -/
namespace Veir.ArithCanonicalize.TD057

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle Veir.ArithCanonicalize.CastSupport

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let wide ← MatchProg.type (Attr := IntegerType)
      let narrow ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value wide
      let shiftOp ← MatchProg.operation (.arith .constant) #[] #[wide]
      let _ ← MatchProg.matchNative (wide, narrow, shiftOp.properties)
        (fun (wide, narrow, p) =>
          match wide.cast? IntegerType, narrow.cast? IntegerType, p.intAttr? with
          | some w, some n, some attr => w.bitwidth > n.bitwidth &&
              (BitVec.ofInt w.bitwidth attr.value).toNat == w.bitwidth - n.bitwidth
          | _, _, _ => false)
      let shr ← MatchProg.operation (.arith .shrsi) #[x, shiftOp.res[0]!] #[wide]
      let root ← MatchProg.root (.arith .trunci) #[shr.res[0]!] #[narrow]
      return (wide, narrow, x, shiftOp.properties, shr.properties, root.properties))
    (fun (wide, narrow, x, shift, exact, overflow) => do
      let c ← CreateProg.operation (.arith .constant) #[] #[wide] shift
      let exact' ← CreateProg.applyNative
        (Outputs := Handle OpCode (.prop (.arith .shrui))) exact (fun p => some p)
      let shr ← CreateProg.operation (.arith .shrui) #[x, c.res[0]!] #[wide] exact'
      let flags ← CreateProg.applyNative
        (Outputs := Handle OpCode (.prop (.arith .trunci))) overflow
        (fun p => some { attr := { nsw := false, nuw := p.attr.nuw } })
      CreateProg.operation (.arith .trunci) #[shr.res[0]!] #[narrow] flags)
    (fun result => result)

private theorem trunc_shift {w n : Nat} (x : LLVM.Int w) (y : BitVec w)
    (h : n < w) (hy : y.toNat = w - n) (exact nsw nuw : Bool) :
    RuntimeValue.int n (LLVM.Int.trunc (LLVM.Int.ashr x (.val y) exact) n nsw nuw h) ⊒
      .int n (LLVM.Int.trunc (LLVM.Int.lshr x (.val y) exact) n false nuw h) := by
  cases x with
  | poison => simp [LLVM.Int.ashr, LLVM.Int.trunc, RuntimeValue.isRefinedBy,
      LLVM.Int.isRefinedBy, Id.run]
  | val v =>
    -- The retained bits are identical. Only the discarded bits may differ.
    have hlo : (v.sshiftRight y.toNat).truncate n = (v >>> y.toNat).truncate n := by
      ext i hi
      simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth,
        BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight]
      simp [show y.toNat + i < w by omega, show ¬ w ≤ i by omega]
    -- The logical shift fills the discarded bits with zeros, satisfying nuw.
    have hzero : ((v >>> y.toNat).truncate n).zeroExtend w = v >>> y.toNat := by
      ext i hi
      simp only [BitVec.truncate_eq_setWidth,
        BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        BitVec.getElem_ushiftRight]
      by_cases hi' : i < n
      · simp [hi']
      · simp [hi']
        apply BitVec.getLsbD_of_ge
        omega
    simp only [LLVM.Int.ashr, LLVM.Int.lshr, RuntimeValue.isRefinedBy, Id.run, pure]
    refine ⟨trivial, ?_⟩
    simp only [LLVM.Int.cast_self]
    split
    · trivial
    split
    · trivial
    simp [LLVM.Int.trunc, Id.run, pure, hlo, hzero]
    split
    · trivial
    split
    · trivial
    rfl

theorem pattern_valid : Pattern.Valid pattern := by
  unfold pattern
  provePuddleValid
  simp only [RuntimeValue.Conforms.integerType, forall_exists_index, forall_eq_apply_imp_iff]
  rintro ⟨w, sw⟩ ⟨n, sn⟩ x c vc _ hc p shifted _ hshr q result _ htr hmatch
  obtain ⟨c, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp hc
  simp only [IsTypeAttr.cast?_of, ArithConstantProperties.intAttr?, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hmatch
  have h : n < w := hmatch.1
  let y := BitVec.ofInt w c.value
  obtain rfl := (shrsi_iff w p x (.val y) shifted).mp hshr
  obtain rfl := (trunci_iff n w h q _ result).mp htr
  refine ⟨.int w (.val y), ?_, .int w (LLVM.Int.lshr x (.val y) p.exact), ?_,
    .int n (LLVM.Int.trunc (LLVM.Int.lshr x (.val y) p.exact) n false q.attr.nuw h), ?_, ?_⟩
  · exact (constant_iff _ _ _).mpr rfl
  · exact (shrui_iff w p x (.val y) _).mpr rfl
  · apply (trunci_iff n w h _ _ _).mpr
    rfl
  · exact trunc_shift x y h hmatch.2 p.exact q.attr.nsw q.attr.nuw

end Veir.ArithCanonicalize.TD057
