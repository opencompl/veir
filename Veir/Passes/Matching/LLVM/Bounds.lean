module

public import Veir.Passes.Matching.LLVM.Basic
public import Veir.IR.Fields

import all Veir.Passes.Matching.LLVM.Basic

public section
namespace Veir

variable {OpCode : Type} [HasOpInfo OpCode] [HasDialect OpCode Llvm]
variable {ctx : IRContext OpCode} {op : OperationPtr} {lhs rhs value : ValuePtr}
variable {hop : op.InBounds ctx} {hvalue : value.InBounds ctx}

@[grind .]
private theorem matched_operand_inBounds
    {code : Llvm} {operands : Array ValuePtr} {props : propertiesOf code}
    (hctx : ctx.FieldsInBounds) (hmatch : matchOp op ctx code n = some (operands, props))
    (hi : i < n) : (operands[i]'(by
      have h := matchOp_implies hmatch
      grind)).InBounds ctx := by
  have h := matchOp_implies hmatch
  have hsize : operands.size = n := by grind
  apply OperationPtr.getOperands_inBounds (operation := op) hctx hop
  have hmem : operands[i]'(by grind) ∈ operands := Array.getElem_mem (by grind)
  grind

@[grind →]
theorem matchMuli_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchMuli op ctx = some (lhs, rhs, props)) : lhs.InBounds ctx ∧ rhs.InBounds ctx := by
  simp only [matchMuli, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

@[grind →]
theorem matchSubi_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchSubi op ctx = some (lhs, rhs, props)) : lhs.InBounds ctx ∧ rhs.InBounds ctx := by
  simp only [matchSubi, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

@[grind →]
theorem matchAndi_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchAndi op ctx = some (lhs, rhs)) : lhs.InBounds ctx ∧ rhs.InBounds ctx := by
  simp only [matchAndi, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

@[grind →]
theorem matchOri_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchOri op ctx = some (lhs, rhs, props)) : lhs.InBounds ctx ∧ rhs.InBounds ctx := by
  simp only [matchOri, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

@[grind →]
theorem matchXori_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchXori op ctx = some (lhs, rhs)) : lhs.InBounds ctx ∧ rhs.InBounds ctx := by
  simp only [matchXori, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

@[grind →]
theorem matchMul_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchMul op ctx = some (lhs, rhs, props)) : lhs.InBounds ctx ∧ rhs.InBounds ctx := by
  simp only [matchMul, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

@[grind →]
theorem matchUrem_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchUrem op ctx = some (lhs, rhs, props)) : lhs.InBounds ctx ∧ rhs.InBounds ctx := by
  simp only [matchUrem, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

@[grind →]
theorem matchSext_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchSext op ctx = some (lhs, props)) : lhs.InBounds ctx := by
  simp only [matchSext, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

/-- A successful extension match certifies the result accessed by its rewrites. -/
@[grind →]
theorem matchSext_numResults (hop : op.InBounds ctx)
    (h : matchSext op ctx = some (lhs, props)) : op.getNumResults ctx hop = 1 := by
  simp only [matchSext, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

@[grind →]
theorem matchBitreverse_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchBitreverse op ctx = some lhs) : lhs.InBounds ctx := by
  simp only [matchBitreverse, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

@[grind →]
theorem matchNot_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchNot value ctx = some lhs) : lhs.InBounds ctx := by
  unfold matchNot at h
  split at h
  · simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨result, _, heq⟩ := h
    simpa only [← heq] using result.property
  · contradiction

@[grind →]
theorem matchSmax_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchSmax op ctx = some (lhs, rhs)) : lhs.InBounds ctx ∧ rhs.InBounds ctx := by
  simp only [matchSmax, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

@[grind →]
theorem matchSmin_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchSmin op ctx = some (lhs, rhs)) : lhs.InBounds ctx ∧ rhs.InBounds ctx := by
  simp only [matchSmin, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

@[grind →]
theorem matchUmax_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchUmax op ctx = some (lhs, rhs)) : lhs.InBounds ctx ∧ rhs.InBounds ctx := by
  simp only [matchUmax, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

@[grind →]
theorem matchUmin_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchUmin op ctx = some (lhs, rhs)) : lhs.InBounds ctx ∧ rhs.InBounds ctx := by
  simp only [matchUmin, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  grind

@[grind →]
theorem matchGetelementptrIndices_numResults
    (h : matchGetelementptrIndices op ctx = some (base, indices, props)) :
    op.getNumResults ctx hop = 1 := by
  simp only [matchGetelementptrIndices, guard, failure, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  all_goals repeat' split at h
  all_goals grind [Option.bind_eq_some_iff]

@[grind →]
theorem matchGetelementptrIndices_inBounds (hctx : ctx.FieldsInBounds)
    (h : matchGetelementptrIndices op ctx = some (ptr, indices, props)) :
    ptr.InBounds ctx ∧ ∀ value ∈ indices, value.InBounds ctx := by
  simp only [matchGetelementptrIndices, guard, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at h
  all_goals repeat' split at h
  all_goals grind [Option.bind_eq_some_iff, Array.mem_of_getElem?, Array.mem_of_mem_extract]

end Veir
