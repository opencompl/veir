import Veir.Passes.ArithCanonicalize.BitwiseSupport

namespace Veir.ArithCanonicalize.Reassociation

open Veir

/-- Arithmetic performed on the two constants, in folding order. -/
inductive FoldOp where
  | add | sub | mul

/-- As in MLIR's `mergeOverflowFlagsForReassociation`, preserve each common
    flag only if the corresponding fixed-width calculation is exact. -/
def foldConstants (op : FoldOp)
    (args : TypeAttr × ArithConstantProperties × ArithConstantProperties ×
      ArithIntegerOverflowFlagsProperties × ArithIntegerOverflowFlagsProperties) :
    Option (ArithConstantProperties × ArithIntegerOverflowFlagsProperties) := do
  let (ty, lhs, rhs, p, q) := args
  let some ty := ty.cast? IntegerType | none
  let a := BitVec.ofInt ty.bitwidth (← lhs.intAttr?).value
  let b := BitVec.ofInt ty.bitwidth (← rhs.intAttr?).value
  let (bits, signedOverflow, unsignedOverflow) := match op with
    | .add => (a + b, a.saddOverflow b, a.uaddOverflow b)
    | .sub => (a - b, a.ssubOverflow b, a.usubOverflow b)
    | .mul => (a * b, a.smulOverflow b, a.umulOverflow b)
  some (.int (IntegerAttr.ofInt (Int.ofNat bits.toNat) ty),
    { attr := { nsw := p.attr.nsw && q.attr.nsw && !signedOverflow
                nuw := p.attr.nuw && q.attr.nuw && !unsignedOverflow } })

end Veir.ArithCanonicalize.Reassociation
