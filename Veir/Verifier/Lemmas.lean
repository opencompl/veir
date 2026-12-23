module

public import Veir.Verifier.Basic
import all Veir.Verifier.Basic

namespace Veir

public section

variable {OpInfo : Type} [HasOpInfo OpInfo]

/--
  Structural facts shared by successful integer binary-operation checks.
-/
def OperationPtr.IsVerifiedIntegerBinop
    (op : OperationPtr) (ctx : WfIRContext OpInfo) : Prop :=
  op.getNumResults! ctx.raw = 1 ∧
  op.getNumOperands! ctx.raw = 2 ∧
  op.getNumSuccessors! ctx.raw = 0 ∧
  op.getNumRegions! ctx.raw = 0 ∧
  ∃ integerType,
    (op.getResult 0).getType! ctx.raw =
      .of IntegerType integerType ∧
    ((op.getOperand! ctx.raw 0).getType! ctx.raw) =
      .of IntegerType integerType ∧
    ((op.getOperand! ctx.raw 1).getType! ctx.raw) =
      .of IntegerType integerType

/-- A successful `verifyNonOperandCounts` pins the number of results. -/
theorem OperationPtr.verifyNonOperandCounts_eq_ok {op : OperationPtr}
    {ctx : WfIRContext OpInfo} {opIn : op.InBounds ctx.raw} {results regions successors : Nat}
    (h : op.verifyNonOperandCounts ctx opIn results regions successors = .ok ()) :
    op.getNumResults! ctx.raw = results := by
  rw [OperationPtr.getNumResults!_eq_getNumResults opIn]
  simp only [OperationPtr.verifyNonOperandCounts] at h
  split at h
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · rename_i hne; simpa using hne

/-- A successful `verifyTerminatorCounts` leaves the operation without results. -/
theorem OperationPtr.verifyTerminatorCounts_eq_ok {op : OperationPtr}
    {ctx : WfIRContext OpInfo} {opIn : op.InBounds ctx.raw} {successors : Nat}
    (h : op.verifyTerminatorCounts ctx opIn successors = .ok ()) :
    op.getNumResults! ctx.raw = 0 :=
  OperationPtr.verifyNonOperandCounts_eq_ok h

/-- A successful `verifyPlainOpCounts` pins the number of results. -/
theorem OperationPtr.verifyPlainOpCounts_eq_ok {op : OperationPtr}
    {ctx : WfIRContext OpInfo} {opIn : op.InBounds ctx.raw} {operands results : Nat}
    (h : op.verifyPlainOpCounts ctx opIn operands results = .ok ()) :
    op.getNumResults! ctx.raw = results := by
  grind [verifyPlainOpCounts, verifyOpCounts, → verifyNonOperandCounts_eq_ok, Except.bind_eq_ok]

/-- Extract structural facts from a successful `verifyIntegerBinop` check. -/
theorem OperationPtr.verifyIntegerBinop_eq_ok
    {ctx : WfIRContext OpInfo} {op : OperationPtr}
    {opInBounds : op.InBounds ctx.raw}
    (h : op.verifyIntegerBinop ctx opInBounds = .ok ()) :
    op.IsVerifiedIntegerBinop ctx := by
  simp only [IsVerifiedIntegerBinop, verifyIntegerBinop, verifyPlainOpCounts, verifyOpCounts,
    verifyNonOperandCounts, verifyOperandTypesMatch, verifyResultTypeMatches,
    TypeAttr.verifyIntegerType, ne_eq, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    pure, Except.pure] at h ⊢
  simp only [TypeAttr.inj]
  grind

/-- Recover the complete type arrays of a verified integer binary operation. -/
theorem OperationPtr.IsVerifiedIntegerBinop.types
    {ctx : WfIRContext OpInfo} {op : OperationPtr} (h : op.IsVerifiedIntegerBinop ctx) :
    ∃ type : IntegerType,
      op.getOperandTypes! ctx.raw = #[(type : TypeAttr), (type : TypeAttr)] ∧
      op.getResultTypes! ctx.raw = #[(type : TypeAttr)] := by
  obtain ⟨_, _, _, _, type, _, _, _⟩ := h
  refine ⟨type, ?_, ?_⟩ <;> apply Array.ext <;> grind

/--
  Structural facts shared by successful select-operation checks.
-/
def OperationPtr.IsVerifiedSelect
    (op : OperationPtr) (ctx : WfIRContext OpInfo) : Prop :=
  op.getNumResults! ctx.raw = 1 ∧
  op.getNumOperands! ctx.raw = 3 ∧
  (∃ it,
    ((op.getOperand! ctx.raw 0).getType! ctx.raw).val = Attribute.of IntegerType it ∧
    it.bitwidth = 1) ∧
  ((op.getResult 0).getType! ctx.raw).val =
    ((op.getOperand! ctx.raw 1).getType! ctx.raw).val ∧
  ((op.getResult 0).getType! ctx.raw).val =
    ((op.getOperand! ctx.raw 2).getType! ctx.raw).val

/-- Extract structural facts from a successful `verifySelectTypes` check. -/
theorem OperationPtr.verifySelectTypes_eq_ok
    {ctx : WfIRContext OpInfo} {op : OperationPtr}
    {opInBounds : op.InBounds ctx.raw}
    (h : op.verifySelectTypes ctx opInBounds = .ok ()) :
    op.IsVerifiedSelect ctx := by
  simp only [IsVerifiedSelect] at ⊢
  simp [verifySelectTypes, verifyPlainOpCounts, verifyOpCounts, verifyNonOperandCounts,
    verifyOperandTypesMatch, verifyResultTypeMatches, TypeAttr.verifyI1, bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  grind [getNumOperands!_eq_getNumOperands, getNumResults!_eq_getNumResults]

/--
  Structural facts shared by successful integer unary-operation checks.
-/
def OperationPtr.IsVerifiedIntegerUnop
    (op : OperationPtr) (ctx : WfIRContext OpInfo) : Prop :=
  op.getNumResults! ctx.raw = 1 ∧
  op.getNumOperands! ctx.raw = 1 ∧
  op.getNumSuccessors! ctx.raw = 0 ∧
  op.getNumRegions! ctx.raw = 0 ∧
  (op.getResult 0).getType! ctx.raw =
    (op.getOperand! ctx.raw 0).getType! ctx.raw ∧
  ∃ integerType,
    (op.getResult 0).getType! ctx.raw = .of IntegerType integerType

/-- The result of a verified integer unary operation has the type of its operand. -/
theorem OperationPtr.IsVerifiedIntegerUnop.operandType_eq_resultType {ctx : WfIRContext OpInfo}
    {op : OperationPtr} {operandType resultType : TypeAttr} (h : op.IsVerifiedIntegerUnop ctx)
    (hops : op.getOperandTypes! ctx.raw = #[operandType])
    (hres : op.getResultTypes! ctx.raw = #[resultType]) : operandType = resultType := by
  obtain ⟨hn, hm, -, -, heq, -⟩ := h
  have hget := OperationPtr.getResultTypes!.getElem!_eq (ctx := ctx.raw) (op := op) (index := 0)
    (by omega)
  have hget' := OperationPtr.getOperandTypes!.getElem!_eq (ctx := ctx.raw) (op := op) (index := 0)
    (by omega)
  grind

/-- Extract structural facts from a successful `verifyIntegerUnop` check. -/
theorem OperationPtr.verifyIntegerUnop_eq_ok
    {ctx : WfIRContext OpInfo} {op : OperationPtr}
    {opInBounds : op.InBounds ctx.raw} {ty}
    (h : op.verifyIntegerUnop ctx opInBounds = .ok ty) :
    op.IsVerifiedIntegerUnop ctx := by
  simp only [IsVerifiedIntegerUnop, verifyIntegerUnop, verifyPlainOpCounts, verifyOpCounts,
    verifyNonOperandCounts, verifyResultTypeMatches, TypeAttr.verifyIntegerType, ne_eq, bind,
    Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h ⊢
  simp only [TypeAttr.inj]
  split at h <;> grind

/--
  Structural facts shared by successful integer ternary-operation checks.
-/
def OperationPtr.IsVerifiedIntegerTernop
    (op : OperationPtr) (ctx : WfIRContext OpInfo) : Prop :=
  op.getNumResults! ctx.raw = 1 ∧
  op.getNumOperands! ctx.raw = 3 ∧
  op.getNumSuccessors! ctx.raw = 0 ∧
  op.getNumRegions! ctx.raw = 0 ∧
  ∃ integerType,
    (op.getResult 0).getType! ctx.raw =
      TypeAttr.of IntegerType integerType ∧
    ((op.getOperand! ctx.raw 0).getType! ctx.raw) =
      TypeAttr.of IntegerType integerType ∧
    ((op.getOperand! ctx.raw 1).getType! ctx.raw) =
      TypeAttr.of IntegerType integerType ∧
    ((op.getOperand! ctx.raw 2).getType! ctx.raw) =
      TypeAttr.of IntegerType integerType

/-- Extract structural facts from a successful `verifyIntegerTernop` check. -/
theorem OperationPtr.verifyIntegerTernop_eq_ok
    {ctx : WfIRContext OpInfo} {op : OperationPtr}
    {opInBounds : op.InBounds ctx.raw}
    (h : op.verifyIntegerTernop ctx opInBounds = .ok ()) :
    op.IsVerifiedIntegerTernop ctx := by
  simp only [IsVerifiedIntegerTernop, verifyIntegerTernop, verifyPlainOpCounts, verifyOpCounts,
    verifyNonOperandCounts, verifyOperandTypesMatch, verifyResultTypeMatches,
    TypeAttr.verifyIntegerType, ne_eq, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    pure, Except.pure] at h ⊢
  simp only [TypeAttr.inj]
  split at h <;> grind

/--
  Structural facts shared by successful integer extension-operation checks.
-/
def OperationPtr.IsVerifiedIntegerExtop
    (op : OperationPtr) (ctx : WfIRContext OpInfo) : Prop :=
  op.getNumResults! ctx.raw = 1 ∧
  op.getNumOperands! ctx.raw = 1 ∧
  op.getNumSuccessors! ctx.raw = 0 ∧
  op.getNumRegions! ctx.raw = 0 ∧
  ∃ operandType resultType,
    ((op.getOperand! ctx.raw 0).getType! ctx.raw) =
      .of IntegerType operandType ∧
    (op.getResult 0).getType! ctx.raw =
      .of IntegerType resultType ∧
    operandType.bitwidth < resultType.bitwidth

/-- Extract structural facts from a successful `verifyIntegerExtTypes` check. -/
theorem OperationPtr.verifyIntegerExtTypes_eq_ok
    {ctx : WfIRContext OpInfo} {op : OperationPtr}
    {opInBounds : op.InBounds ctx.raw}
    (h : op.verifyIntegerExtTypes ctx opInBounds = .ok ()) :
    op.IsVerifiedIntegerExtop ctx := by
  simp only [IsVerifiedIntegerExtop, verifyIntegerExtTypes, verifyPlainOpCounts, verifyOpCounts,
    verifyNonOperandCounts, ne_eq, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
    Except.pure] at h ⊢
  simp only [TypeAttr.inj]
  split at h <;> grind

end

end Veir
