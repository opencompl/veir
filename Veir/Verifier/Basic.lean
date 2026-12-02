module

public import Veir.IR.OpInfo
public import Veir.IR.WellFormed
public import Veir.IR.Attribute

/-!
# Verifier

This file contains a collection of utilities for building program verifiers.
A verifier is a function that checks invariants of programs that go beyond the basic
well-formedness checks of the IR. For instance, checking that the operands of a binary
add have the same type, or that a branch instruction forwards the correct number of operands to
its successor blocks.
-/

namespace Veir

public section

variable {OpInfo : Type} [IsOpCode OpInfo]

/--
  Type compatibility for values forwarded to block arguments or returned from
  functions. Register types are compatible when their register constraints
  agree and they are of the same type of register, treating an unconstrained `!riscv.reg` (no index) as matching any
  physical register such as `!riscv.reg<x0>`. All other types must be equal.
-/
def Attribute.branchArgCompatible (opTy argTy : Attribute) : Bool :=
  match opTy, argTy with
  | .registerType r1, .registerType r2 =>
      r1.cls == r2.cls &&
        (decide (r1.index = r2.index) || r1.index.isNone || r2.index.isNone)
  | _, _ => decide (opTy = argTy)

/-- Whether `attr` is definitely a non-zero initializer. -/
def Attribute.isKnownNonZero (attr : Attribute) : Bool :=
  match attr with
  | .integerAttr intAttr => intAttr.value != 0
  | .floatAttr fltAttr => !fltAttr.value.isPositiveZero
  | _ => false

/--
  Verify the result, region, and successor counts of an operation against fixed
  expected values, leaving the operand count to the caller. The instruction name
  is included in each error message.
-/
def OperationPtr.verifyNonOperandCounts (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) (results regions successors : Nat) :
    Except String PUnit := do
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  if op.getNumResults ctx.raw opIn ≠ results then
    throw s!"{instrName}: Expected {results} result(s)"
  if op.getNumRegions ctx.raw opIn ≠ regions then
    throw s!"{instrName}: Expected {regions} region(s)"
  if op.getNumSuccessors ctx.raw opIn ≠ successors then
    throw s!"{instrName}: Expected {successors} successor(s)"

@[grind →]
theorem OperationPtr.verifyNonOperandCounts_success
    {op : OperationPtr} {ctx : WfIRContext OpInfo} {hop : op.InBounds ctx.raw}
    {results regions successors : Nat} {value : PUnit}
    (h : op.verifyNonOperandCounts ctx hop results regions successors = .ok value) :
    op.getNumResults ctx.raw hop = results ∧ op.getNumRegions ctx.raw hop = regions ∧
      op.getNumSuccessors ctx.raw hop = successors := by
  by_cases hr : op.getNumResults ctx.raw hop = results
  · by_cases hg : op.getNumRegions ctx.raw hop = regions
    · by_cases hs : op.getNumSuccessors ctx.raw hop = successors
      · exact ⟨hr, hg, hs⟩
      · simp [verifyNonOperandCounts, hr, hg, hs, bind, Except.bind, throw] at h
    · simp [verifyNonOperandCounts, hr, hg, bind, Except.bind, throw] at h
  · simp [verifyNonOperandCounts, hr, bind, Except.bind, throw] at h

/--
  Verify the result, region, and successor counts of a terminator: one that
  produces no results, has no regions, and transfers control to `successors`
  successor blocks. The operand count is left to the caller, since terminators
  are typically variadic in their forwarded arguments. The instruction name is
  included in each error message.
-/
def OperationPtr.verifyTerminatorCounts (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) (successors : Nat) : Except String PUnit :=
  op.verifyNonOperandCounts ctx opIn 0 0 successors

@[grind →]
theorem OperationPtr.verifyTerminatorCounts_success
    {op : OperationPtr} {ctx : WfIRContext OpInfo} {hop : op.InBounds ctx.raw}
    {successors : Nat} {value : PUnit}
    (h : op.verifyTerminatorCounts ctx hop successors = .ok value) :
    op.getNumResults ctx.raw hop = 0 ∧ op.getNumRegions ctx.raw hop = 0 ∧
      op.getNumSuccessors ctx.raw hop = successors := by
  exact verifyNonOperandCounts_success h

/--
  Check that the operands forwarded to a successor block match the types of that
  block's arguments. `operandBase` is the index of the first forwarded operand;
  the forwarded operands are `operandBase .. operandBase + dest.numArguments`,
  mapped positionally onto `dest`'s arguments. Callers must have already verified
  that this operand range is in bounds (i.e. the relevant segment size equals the
  successor's argument count).
-/
def OperationPtr.verifyBranchSuccessorArgTypes
    (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (operandBase : Nat) (dest : BlockPtr) (errPrefix : String)
    (hdest : dest.InBounds ctx.raw := by grind)
    (hop : op.InBounds ctx.raw := by grind) : Except String PUnit := do
  if hrange : operandBase + dest.getNumArguments ctx.raw hdest ≤ op.getNumOperands ctx.raw hop then
    for hj : j in 0...(dest.getNumArguments ctx.raw hdest) do
      let opTy := (op.getOperand ctx.raw (operandBase + j) hop (by grind)).getType ctx.raw
      let argTy := (dest.getArgument j).getType ctx.raw
      if !Attribute.branchArgCompatible opTy.val argTy.val then
        throw s!"{errPrefix} argument {j} type mismatch: operand has type {opTy}, block argument has type {argTy}"
  else
    throw s!"{errPrefix}: successor argument range exceeds operand count"

/--
  Verify an unconditional branch with a single successor: every operand is
  forwarded positionally to the successor block's arguments, so the operand
  count must equal the successor's argument count and the operand types must
  match the block argument types.
-/
def OperationPtr.verifyUnconditionalBranch (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyTerminatorCounts ctx opIn 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  let dest := op.getSuccessor ctx.raw 0
  if op.getNumOperands ctx.raw opIn ≠ dest.getNumArguments ctx.raw then
    throw s!"{instrName}: branch expected operand count {dest.getNumArguments ctx.raw}, got {op.getNumOperands ctx.raw opIn}"
  op.verifyBranchSuccessorArgTypes ctx 0 dest s!"{instrName}: successor"

/-- Return the only block of `region`, throwing `errMsg` unless it has exactly one. -/
def RegionPtr.getSingleBlock (region : RegionPtr) (ctx : WfIRContext OpInfo)
    (errMsg : String) (hregion : region.InBounds ctx.raw := by grind) :
    Except String {block : BlockPtr // block.InBounds ctx.raw} := do
  match hfirst : region.getFirstBlock ctx.raw hregion with
  | none => throw errMsg
  | some block =>
    if region.getLastBlock ctx.raw hregion ≠ some block then
      throw errMsg
    return ⟨block, by grind⟩

/--
  Check that `block` ends with the operation `terminator`, as MLIR's
  `SingleBlockImplicitTerminator` trait does. An empty block passes, since the
  generic verifier already rejects a block without a terminator.
-/
def BlockPtr.verifyImplicitTerminator {Dialect : Type} [IsOpCode Dialect]
    [HasDialect OpInfo Dialect] [DecidableEq Dialect] (block : BlockPtr)
    (ctx : WfIRContext OpInfo) (terminator : Dialect)
    (hblock : block.InBounds ctx.raw := by grind) : Except String PUnit := do
  rlet some last := block.getLastOp ctx.raw
    | return
  let lastType := last.getOpType ctx.raw
  if toDialect? Dialect lastType ≠ some terminator then
    throw s!"expects regions to end with \
      '{String.fromUTF8! (IsOpCode.name (ofDialect OpInfo terminator))}', \
      found '{String.fromUTF8! (IsOpCode.name lastType)}'"

/--
  Validate an `operandSegmentSizes` property that splits an operation's operands
  into `expectedSegments` consecutive groups, and return the group sizes.
-/
def OperationPtr.verifyOperandSegmentSizes
    (op : OperationPtr) (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw)
    (sizes : DenseArrayAttr) (expectedSegments : Nat) :
    Except String (Array Nat) := do
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  if sizes.elementType.bitwidth ≠ 32 then
    throw s!"{instrName}: Expected 'operandSegmentSizes' to be an i32 dense array attribute"
  if sizes.values.size ≠ expectedSegments then
    throw s!"{instrName}: operandSegmentSizes expected {expectedSegments} entries, got {sizes.values.size}"
  let mut segmentSizes : Array Nat := #[]
  for size in sizes.values do
    if size < 0 then
      throw s!"{instrName}: operandSegmentSizes contains negative size {size}"
    segmentSizes := segmentSizes.push size.toNat
  let segmentSum := segmentSizes.foldl (init := 0) fun acc size => acc + size
  if segmentSum ≠ op.getNumOperands ctx.raw opIn then
    throw s!"{instrName}: operandSegmentSizes describes {segmentSum} operands, got {op.getNumOperands ctx.raw opIn}"
  return segmentSizes

/--
  Check the operand bundles described by `op_bundle_sizes` and `op_bundle_tags`
  as MLIR's `verifyOperandBundles` does, and return the number of bundle operands.
-/
def verifyOperandBundles (sizes : DenseArrayAttr) (tags : Option ArrayAttr) :
    Except String Nat := do
  if sizes.elementType.bitwidth ≠ 32 then
    throw "Expected 'op_bundle_sizes' to be an i32 dense array attribute"
  if sizes.values.any (· < 0) then
    throw "op_bundle_sizes contains a negative size"
  let tags := (tags.map (·.value)).getD #[]
  if tags.size ≠ sizes.values.size then
    throw s!"Expected {sizes.values.size} operand bundle tag(s), but got {tags.size}"
  for tag in tags do
    let .stringAttr _ := tag
      | throw "Expected operand bundle tags to be string attributes"
  return (sizes.values.foldl (· + ·) 0).toNat

def OperationPtr.verifyCondBranchOperandSegmentSizes
    (op : OperationPtr) (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw)
    (sizes : DenseArrayAttr) (fixedOperands : Nat)
    (hsucc : 2 ≤ op.getNumSuccessors ctx.raw opIn := by grind) :
    Except String PUnit := do
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  if _ : sizes.values.size ≠ fixedOperands + 2 then
    throw s!"{instrName}: operandSegmentSizes expected {fixedOperands + 2} entries, got {sizes.values.size}"
  let mut operandSegmentSizes : Array Nat := #[]
  for size in sizes.values do
    if size < 0 then
      throw s!"{instrName}: operandSegmentSizes contains negative size {size}"
    operandSegmentSizes := operandSegmentSizes.push size.toNat
  for i in [0:fixedOperands] do
    if operandSegmentSizes[i]! ≠ 1 then
      throw s!"{instrName}: fixed operand segment {i} expected size 1, got {operandSegmentSizes[i]!}"
  let operandSegmentSum := operandSegmentSizes.foldl (init := 0) fun acc size => acc + size
  if operandSegmentSum ≠ op.getNumOperands ctx.raw opIn then
    throw s!"{instrName}: operandSegmentSizes describes {operandSegmentSum} operands, got {op.getNumOperands ctx.raw opIn}"
  let trueArgCount := operandSegmentSizes[fixedOperands]!
  let falseArgCount := operandSegmentSizes[fixedOperands + 1]!
  let trueDest := op.getSuccessor ctx.raw 0
  let falseDest := op.getSuccessor ctx.raw 1
  if trueArgCount ≠ trueDest.getNumArguments ctx.raw then
    throw s!"{instrName}: true operand segment expected operand count {trueDest.getNumArguments ctx.raw}, got {trueArgCount}"
  if falseArgCount ≠ falseDest.getNumArguments ctx.raw then
    throw s!"{instrName}: false operand segment expected operand count {falseDest.getNumArguments ctx.raw}, got {falseArgCount}"
  op.verifyBranchSuccessorArgTypes ctx fixedOperands trueDest s!"{instrName}: true successor"
  op.verifyBranchSuccessorArgTypes ctx (fixedOperands + trueArgCount) falseDest s!"{instrName}: false successor"

/--
  Walk up from `op` (a return-like terminator named `opName`) to the
  operation that encloses its parent region, i.e. the enclosing function
  operation.
-/
def OperationPtr.getEnclosingFunctionOp (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opName : String) (hop : op.InBounds ctx.raw := by grind) :
    Except String {parent : OperationPtr // parent.InBounds ctx.raw} :=
  match op.getParentOp ctx.raw hop ctx.wellFormed.inBounds with
  | some funcOp => pure funcOp
  | none => throw s!"Expected {opName} to have an enclosing function operation"

def TypeAttr.verifyIntegerType
    (ty : TypeAttr) (errMsg : String) : Except String PUnit :=
  match ty.val with
  | .integerType _ => pure ()
  | _ => throw errMsg

def TypeAttr.verifyFloatType
    (ty : TypeAttr) (errMsg : String) : Except String PUnit :=
  match ty.val with
  | .floatType _ => pure ()
  | _ => throw errMsg

def TypeAttr.verifyIntegerOrByteType
    (ty : TypeAttr) (errMsg : String) : Except String PUnit :=
  match ty.val with
  | .integerType _ => pure ()
  | .byteType _ => pure ()
  | _ => throw errMsg

def TypeAttr.verifyIntegerOrPointerType
    (ty : TypeAttr) (errMsg : String) : Except String PUnit :=
  match ty.val with
  | .integerType _ => pure ()
  | .llvmPointerType _ => pure ()
  | _ => throw errMsg

def TypeAttr.verifyLlvmPointerType
    (ty : TypeAttr) (errMsg : String) : Except String PUnit :=
  match ty.val with
  | .llvmPointerType _ => pure ()
  | _ => throw errMsg

def TypeAttr.verifyI1
    (ty : TypeAttr) (errMsg : String) : Except String PUnit :=
  match ty.val with
  | .integerType intType =>
    if intType.bitwidth ≠ 1 then
      throw errMsg
    else
      pure ()
  | _ => throw errMsg

def TypeAttr.verifyI64
    (ty : TypeAttr) (errMsg : String) : Except String PUnit :=
  match ty.val with
  | .integerType { bitwidth := 64, .. } => pure ()
  | _ => throw errMsg

def TypeAttr.verifyIndexType
    (ty : TypeAttr) (errMsg : String) : Except String PUnit :=
  match ty.val with
  | .indexType _ => pure ()
  | type => throw s!"{errMsg}, but found {type}"

def TypeAttr.verifyTensorType
    (ty : TypeAttr) (errMsg : String) : Except String TensorType :=
  match ty.val with
  | .tensorType type => pure type
  | type => throw s!"{errMsg}, but found {type}"

/--
  Verify the operand, result, region, and successor counts of an operation
  against fixed expected values. The instruction name is included in each error
  message.
-/
def OperationPtr.verifyOpCounts (op : OperationPtr)
    (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw)
    (operands results regions successors : Nat) : Except String PUnit := do
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  if op.getNumOperands ctx.raw opIn ≠ operands then
    throw s!"{instrName}: Expected {operands} operand(s)"
  op.verifyNonOperandCounts ctx opIn results regions successors

@[grind →]
theorem OperationPtr.verifyOpCounts_success
    {op : OperationPtr} {ctx : WfIRContext OpInfo} {hop : op.InBounds ctx.raw}
    {operands results regions successors : Nat} {value : PUnit}
    (h : op.verifyOpCounts ctx hop operands results regions successors = .ok value) :
    op.getNumOperands ctx.raw hop = operands ∧ op.getNumResults ctx.raw hop = results ∧
      op.getNumRegions ctx.raw hop = regions ∧ op.getNumSuccessors ctx.raw hop = successors := by
  by_cases ho : op.getNumOperands ctx.raw hop = operands
  · cases hrest : op.verifyNonOperandCounts ctx hop results regions successors with
    | error err =>
      simp only [verifyOpCounts, ho, ne_eq, not_true_eq_false, ↓reduceIte, bind, Except.bind, pure] at h
      rw [hrest] at h
      contradiction
    | ok result => exact ⟨ho, verifyNonOperandCounts_success hrest⟩
  · simp [verifyOpCounts, ho, bind, Except.bind, throw] at h

/--
  Verify the operand and result counts of a "plain" operation: one that has no
  regions and no successors. The instruction name is included in each error
  message.
-/
def OperationPtr.verifyPlainOpCounts (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) (operands results : Nat) : Except String PUnit :=
  op.verifyOpCounts ctx opIn operands results 0 0

@[grind →]
theorem OperationPtr.verifyPlainOpCounts_success
    {op : OperationPtr} {ctx : WfIRContext OpInfo} {hop : op.InBounds ctx.raw}
    {operands results : Nat} {value : PUnit}
    (h : op.verifyPlainOpCounts ctx hop operands results = .ok value) :
    op.getNumOperands ctx.raw hop = operands ∧ op.getNumResults ctx.raw hop = results ∧
      op.getNumRegions ctx.raw hop = 0 ∧ op.getNumSuccessors ctx.raw hop = 0 := by
  exact verifyOpCounts_success h

/-- Retain a successful numerical shape check as erased evidence. -/
def verifyCountEq (actual expected : Nat) (errMsg : String) :
    Except String (PLift (actual = expected)) :=
  if h : actual = expected then .ok ⟨h⟩ else .error errMsg

def OperationPtr.verifyOperandTypesMatch (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (firstIdx secondIdx : Nat) (errMsg : String)
    (hop : op.InBounds ctx.raw := by grind)
    (hfirst : firstIdx < op.getNumOperands ctx.raw hop := by grind)
    (hsecond : secondIdx < op.getNumOperands ctx.raw hop := by grind) : Except String TypeAttr := do
  let firstType := (op.getOperand ctx.raw firstIdx hop hfirst).getType ctx.raw
  let secondType := (op.getOperand ctx.raw secondIdx hop hsecond).getType ctx.raw
  if secondType.val ≠ firstType.val then
    throw errMsg
  pure firstType

def OperationPtr.verifyResultTypeMatches (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (expectedType : TypeAttr) (errMsg : String)
    (hop : op.InBounds ctx.raw := by grind)
    (hresult : 0 < op.getNumResults ctx.raw hop := by grind) : Except String PUnit := do
  if ((op.getResult 0).getType ctx.raw).val ≠ expectedType.val then
    throw errMsg

/-- Check that the operands `start .. start + count` all have `index` type. -/
def OperationPtr.verifyIndexOperands (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (start count : Nat) (instrName : String)
    (hop : op.InBounds ctx.raw := by grind)
    (hrange : start + count ≤ op.getNumOperands ctx.raw hop := by grind) : Except String PUnit := do
  for hi : i in start...(start + count) do
    ((op.getOperand ctx.raw i hop (by grind)).getType ctx.raw).verifyIndexType
      s!"{instrName}: Expected operand {i} to be of index type"

def OperationPtr.verifyIntegerBinop (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 2 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  ((op.getOperand ctx.raw 0).getType ctx.raw).verifyIntegerType
    s!"{instrName}: Expected operand 0 to have integer type"
  ((op.getOperand ctx.raw 1).getType ctx.raw).verifyIntegerType
    s!"{instrName}: Expected operand 1 to have integer type"
  let operandType ← op.verifyOperandTypesMatch ctx 0 1
    s!"{instrName}: Expected operands to have the same type"
  op.verifyResultTypeMatches ctx operandType
    s!"{instrName}: Expected result type to match operand type"

def OperationPtr.verifyFloatBinop (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 2 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  ((op.getOperand ctx.raw 0).getType ctx.raw).verifyFloatType
    s!"{instrName}: Expected operand 0 to have floating point type"
  ((op.getOperand ctx.raw 1).getType ctx.raw).verifyFloatType
    s!"{instrName}: Expected operand 1 to have floating point type"
  let operandType ← op.verifyOperandTypesMatch ctx 0 1
    s!"{instrName}: Expected operands to have the same type"
  op.verifyResultTypeMatches ctx operandType
    s!"{instrName}: Expected result type to match operand type"

def OperationPtr.verifyFloatUnop (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 1 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  let operandType := (op.getOperand ctx.raw 0).getType ctx.raw
  operandType.verifyFloatType s!"{instrName}: Expected operand 0 to have floating point type"
  op.verifyResultTypeMatches ctx operandType
    s!"{instrName}: Expected result type to match operand type"

def OperationPtr.verifyFloatTernop (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 3 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  for hi : i in 0...3 do
    ((op.getOperand ctx.raw i).getType ctx.raw).verifyFloatType
      s!"{instrName}: Expected operand {i} to have floating point type"
  let operandType ← op.verifyOperandTypesMatch ctx 0 1
    s!"{instrName}: Expected operands to have the same type"
  let _ ← op.verifyOperandTypesMatch ctx 1 2
    s!"{instrName}: Expected operands to have the same type"
  op.verifyResultTypeMatches ctx operandType
    s!"{instrName}: Expected result type to match operand type"

def OperationPtr.verifyFCmp (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 2 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  ((op.getOperand ctx.raw 0).getType ctx.raw).verifyFloatType
    s!"{instrName}: Expected operand 0 to have floating point type"
  ((op.getOperand ctx.raw 1).getType ctx.raw).verifyFloatType
    s!"{instrName}: Expected operand 1 to have floating point type"
  let _ ← op.verifyOperandTypesMatch ctx 0 1
    s!"{instrName}: Expected operands to have the same type"
  ((op.getResult 0).getType ctx.raw).verifyI1 s!"{instrName}: Expected i1 result"

def OperationPtr.verifyIntegerTernop (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 3 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  ((op.getOperand ctx.raw 0).getType ctx.raw).verifyIntegerType
    s!"{instrName}: Expected operand 0 to have integer type"
  ((op.getOperand ctx.raw 1).getType ctx.raw).verifyIntegerType
    s!"{instrName}: Expected operand 1 to have integer type"
  ((op.getOperand ctx.raw 2).getType ctx.raw).verifyIntegerType
    s!"{instrName}: Expected operand 2 to have integer type"
  let _ ← op.verifyOperandTypesMatch ctx 0 1
    s!"{instrName}: Expected operands to have the same type"
  let operandType ← op.verifyOperandTypesMatch ctx 0 2
    s!"{instrName}: Expected operands to have the same type"
  op.verifyResultTypeMatches ctx operandType
    s!"{instrName}: Expected result type to match operand type"

def OperationPtr.verifyIntegerUnop (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String TypeAttr := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 1 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  let operandType := (op.getOperand ctx.raw 0).getType ctx.raw
  operandType.verifyIntegerType s!"{instrName}: Expected operand 0 to have integer type"
  op.verifyResultTypeMatches ctx operandType
    s!"{instrName}: Expected result type to match operand type"
  pure operandType

def OperationPtr.verifyICmp (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 2 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  ((op.getOperand ctx.raw 0).getType ctx.raw).verifyIntegerType
    s!"{instrName}: Expected operand 0 to have integer type"
  ((op.getOperand ctx.raw 1).getType ctx.raw).verifyIntegerType
    s!"{instrName}: Expected operand 1 to have integer type"
  let _ ← op.verifyOperandTypesMatch ctx 0 1
    s!"{instrName}: Expected operands to have the same type"
  ((op.getResult 0).getType ctx.raw).verifyI1 s!"{instrName}: Expected i1 result"

def OperationPtr.verifySelectTypes (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 3 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  ((op.getOperand ctx.raw 0).getType ctx.raw).verifyI1 s!"{instrName}: Expected i1 condition"
  let operandType ← op.verifyOperandTypesMatch ctx 1 2
    s!"{instrName}: Expected select values to have the same type"
  op.verifyResultTypeMatches ctx operandType
    s!"{instrName}: Expected result type to match select value type"

def OperationPtr.verifyTruncTypes (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) (allowByte : Bool) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 1 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  let operandType := (op.getOperand ctx.raw 0).getType ctx.raw
  let resultType := (op.getResult 0).getType ctx.raw
  match operandType.val, resultType.val, allowByte with
  | .integerType ⟨bw1, _⟩, .integerType ⟨bw2, _⟩, _ =>
    if bw1 ≤ bw2 then
      throw s!"{instrName}: Result's width must be smaller than operand's width"
    else
      pure ()
  | .byteType ⟨bw1⟩, .byteType ⟨bw2⟩, true =>
    if bw1 ≤ bw2 then
      throw s!"{instrName}: Result's width must be smaller than operand's width"
    else
      pure ()
  | _, _, _ => throw s!"{instrName}: Expected 1 integer operand and 1 integer result"

def OperationPtr.verifyIntToFloatTypes (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 1 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  ((op.getOperand ctx.raw 0).getType ctx.raw).verifyIntegerType
    s!"{instrName}: Expected operand 0 to have integer type"
  ((op.getResult 0).getType ctx.raw).verifyFloatType
    s!"{instrName}: Expected floating point result type"

def OperationPtr.verifyFloatToIntTypes (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 1 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  ((op.getOperand ctx.raw 0).getType ctx.raw).verifyFloatType
    s!"{instrName}: Expected operand 0 to have floating point type"
  ((op.getResult 0).getType ctx.raw).verifyIntegerType
    s!"{instrName}: Expected integer result type"

/--
  A conversion between floating point types. MLIR does not check that
  `llvm.fpext` widens, so neither does this.
-/
def OperationPtr.verifyFloatExtTypes (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 1 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  ((op.getOperand ctx.raw 0).getType ctx.raw).verifyFloatType
    s!"{instrName}: Expected operand 0 to have floating point type"
  ((op.getResult 0).getType ctx.raw).verifyFloatType
    s!"{instrName}: Expected floating point result type"

def OperationPtr.verifyIntegerExtTypes (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let ⟨_, hShape⟩ ← (op.verifyPlainOpCounts ctx opIn 1 1).withSuccessProof
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  let operandType := (op.getOperand ctx.raw 0).getType ctx.raw
  let resultType := (op.getResult 0).getType ctx.raw
  let .integerType operandInt := operandType.val
    | throw s!"{instrName}: Expected operand 0 to have integer type"
  let .integerType resultInt := resultType.val
    | throw s!"{instrName}: Expected integer result type"
  if resultInt.bitwidth ≤ operandInt.bitwidth then
    throw s!"{instrName}: Operand's width must be smaller than result's width"
  else
    pure ()

/--
  Whether `type` is compatible with the LLVM dialect: integers, bytes, floats,
  pointers, arrays, structs and vectors of compatible types, void, and the
  `!llvm.*` types VeIR keeps opaque, such as opaque structs.
-/
partial def Attribute.isLLVMCompatibleType : Attribute → Bool
  | .integerType _ | .byteType _ | .floatType _ | .llvmPointerType _ | .llvmVoidType _ => true
  | .llvmFunctionType _ => true
  | .llvmArrayType arrType => arrType.type.isLLVMCompatibleType
  | .llvmStructType structType => structType.body.all (·.isLLVMCompatibleType)
  | .vectorType vecType => vecType.elementType.isLLVMCompatibleType
  | .unregisteredAttr attr => attr.isType && attr.value.startsWith "!llvm."
  | _ => false

/-- Check that every operand and result has an LLVM dialect-compatible type. -/
def OperationPtr.verifyLLVMCompatibleTypes (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  let opTypes := op.getOperandTypes ctx.raw
  for i in [0:opTypes.size] do
    if !(opTypes[i]!).val.isLLVMCompatibleType then
      throw s!"{instrName}: operand {i} must be an LLVM dialect-compatible type, but got {opTypes[i]!}"
  for hi : i in 0...(op.getNumResults ctx.raw opIn) do
    let type := (op.getResult i).getType ctx.raw
    if !type.val.isLLVMCompatibleType then
      throw s!"{instrName}: result {i} must be an LLVM dialect-compatible type, but got {type}"

/--
  Reject any operand or result whose type is a zero-width integer (`i0`), or an integer that is
  not signless (`si<n>` or `ui<n>`).
  Whether `i0` is legal is a per-dialect policy, so callers must apply this
  check explicitly to operations that forbid it.
-/
def OperationPtr.checkIsNonNullIntegerType (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  let opTypes := op.getOperandTypes ctx.raw
  for i in [0:opTypes.size] do
    if let .integerType intType := (opTypes[i]!).val then
      if intType.bitwidth = 0 then
        throw s!"{instrName}: operand {i} has forbidden i0 type"
      if intType.signedness ≠ .signless then
        throw s!"{instrName}: operand {i} must be a signless integer, but got {intType}"
  for hi : i in 0...(op.getNumResults ctx.raw opIn) do
    if let .integerType intType := ((op.getResult i).getType ctx.raw).val then
      if intType.bitwidth = 0 then
        throw s!"{instrName}: result {i} has forbidden i0 type"
      if intType.signedness ≠ .signless then
        throw s!"{instrName}: result {i} must be a signless integer, but got {intType}"

/--
  Reject an integer constant whose value is not normalized for its type (see
  `IntegerAttr.normalizeValue`). The parser only produces normalized values, and
  MLIR cannot represent any other, so this catches rewrites that build them.
-/
def OperationPtr.verifyNormalizedIntegerAttr (op : OperationPtr)
    (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) (attr : IntegerAttr) : Except String PUnit := do
  unless attr.isNormalized do
    let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
    throw s!"{instrName}: value {attr.value} is not normalized for {attr.type}"

def denseElementsElementType? (typeStr : String) : Option String :=
  let s := typeStr.replace " " ""
  let segments := s.splitOn "x"
  if ("tensor<".isPrefixOf s || "vector<".isPrefixOf s) && s.endsWith ">" && segments.length ≥ 2 then
    some ((segments.getLast!.splitOn ">").head!)
  else
    none

/-- Check that every successor belongs to the same region as its predecessor. -/
def WfIRContext.successorsHaveSameParent (ctx : WfIRContext OpInfo) : Bool :=
  ctx.raw.blockPtrs.all fun ⟨block, hblock⟩ =>
    match hlast : block.getLastOp ctx.raw hblock with
    | none => true
    | some term =>
      have hterm : term.InBounds ctx.raw := by grind
      (term.getSuccessors ctx.raw hterm).attach.all fun ⟨successor, hsuccessor⟩ =>
        successor.getParent ctx.raw (by grind) = block.getParent ctx.raw hblock

end

@[grind →]
public theorem OperationPtr.verifyIntegerUnop_numResults_success {OpInfo : Type} [IsOpCode OpInfo]
    {op : OperationPtr}
    {ctx : WfIRContext OpInfo} {hop : op.InBounds ctx.raw} {value}
    (h : op.verifyIntegerUnop ctx hop = .ok value) : op.getNumResults ctx.raw hop = 1 := by
  simp only [verifyIntegerUnop, bind, Except.bind, Except.withSuccessProof] at h
  split at h <;> grind

@[grind →]
public theorem OperationPtr.verifyIntegerBinop_numResults_success {OpInfo : Type} [IsOpCode OpInfo]
    {op : OperationPtr}
    {ctx : WfIRContext OpInfo} {hop : op.InBounds ctx.raw} {value}
    (h : op.verifyIntegerBinop ctx hop = .ok value) : op.getNumResults ctx.raw hop = 1 := by
  simp only [verifyIntegerBinop, bind, Except.bind, Except.withSuccessProof] at h
  split at h <;> grind

end Veir
