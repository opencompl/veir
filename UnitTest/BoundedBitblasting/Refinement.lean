import Veir.Meta.Tactic.PBVDecide
import Veir.Data.LLVM

/-! # Refinement of `LLVM.Int` operations with `veir_bv_normalize` and `pbv_decide` -/

open Veir.Data

/-- Add is refined by extension and truncation -/
example {w t : Nat} (i i' : LLVM.Int w) (ext ext' : BitVec (t - w)) (nuw nsw : Bool) (bound : t ≤ 8) (h : w < t) :
  LLVM.Int.add i i' nuw nsw ⊒
    LLVM.Int.trunc (LLVM.Int.add
      (LLVM.Int.ext i t ext (by grind))
      (LLVM.Int.ext i' t ext' (by grind))
      false false
    ) w false false (by grind) := by
  veir_bv_normalize
  pbv_decide 8

/-- The overflow flag of an LLVM addition is symmetric -/
example {w : Nat} (x y : LLVM.Int w) (hw : w ≤ 4) :
    LLVM.Int.uaddOverflowFlag x y ⊒ LLVM.Int.uaddOverflowFlag y x := by
  veir_bv_normalize
  pbv_decide 4

/-- `2 ^ w` wraps to zero at width `w` -/
example {w : Nat} (x : LLVM.Int w) (hw : w ≤ 4) :
    LLVM.Int.add x (LLVM.Int.constant w (2 ^ w)) ⊒ x := by
  veir_bv_normalize
  pbv_decide 4

/-- `-2 ^ w` wraps to zero at width `w` -/
example {w : Nat} (x : LLVM.Int w) (hw : w ≤ 4) :
    LLVM.Int.add x (LLVM.Int.constant w (-2 ^ w)) ⊒ x := by
  veir_bv_normalize
  pbv_decide 4

/-- `2 ^ w - 1` is all ones at width `w` -/
example {w : Nat} (hw : w ≤ 4) :
    LLVM.Int.constant w (2 ^ w - 1) ⊒ LLVM.Int.constant w (-1) := by
  veir_bv_normalize
  pbv_decide 4

/-- `-2 ^ (w - 1)` is the signed minimum, which is its own negation -/
example {w : Nat} (hw : w ≤ 4) :
    LLVM.Int.constant w (-2 ^ (w - 1)) ⊒ LLVM.Int.constant w (2 ^ (w - 1)) := by
  veir_bv_normalize
  pbv_decide 4
