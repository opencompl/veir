module

public import Veir.Interpreter
public import Veir.PatternRewriter.Basic
import Veir.Dominance.Basic

import all Veir.Interpreter.VariableState

public section

namespace Veir

variable {OpInfo : Type} [HasOpInfo OpInfo]

/-- Erase construction certificates when stating the observable semantic contract. -/
def LocalRewritePattern.run (pattern : LocalRewritePattern OpCode) (ctx : WfIRContext OpCode)
    (op : OperationPtr) (hop : op.InBounds ctx.raw) :
    Option (WfIRContext OpCode × Option (Array OperationPtr × Array ValuePtr)) :=
  (pattern ctx op hop).map (fun result => (result.ctx, result.replacements))

/--
Asserts that the pattern returns the input context whenever there are no errors and no match.
-/
def LocalRewritePattern.ReturnsCtxNoChanges (pattern : LocalRewritePattern OpCode) : Prop :=
  ∀ ctx op (hop : op.InBounds ctx.raw) newCtx, pattern.run ctx op hop = some (newCtx, none) → ctx = newCtx

/--
`WithCreatedOps ctx₁ ctx₂` asserts that `ctx₂` can be constructed by creating new operations
in `ctx₁` without inserting them in a block.
-/
inductive WfIRContext.WithCreatedOps : WfIRContext OpInfo → WfIRContext OpInfo → Prop
| Nil ctx : WithCreatedOps ctx ctx
| CreatedOp
    (ctx₁ ctx₂ ctx₃ : WfIRContext OpInfo)
    (h : WithCreatedOps ctx₁ ctx₂)
    (h₂ : ∃ (opType : OpInfo), ∃ resultTypes operands successors regions properties h₁ h₂ h₃ h₄,
      WfRewriter.createOp ctx₂ opType resultTypes operands successors
        regions properties none h₁ h₂ h₃ h₄ = some (ctx₃, newOp))
    : WithCreatedOps ctx₁ ctx₃

@[grind .]
theorem WfIRContext.WithCreatedOps.inBounds_mono {ctx₁ ctx₂ : WfIRContext OpInfo}
    (h : WfIRContext.WithCreatedOps ctx₁ ctx₂) :
    ∀ ptr : GenericPtr, ptr.InBounds ctx₁.raw → ptr.InBounds ctx₂.raw := by
  intro ptr inBounds
  induction h <;> grind

@[local grind =>]
theorem WfIRContext.WithCreatedOps.preserves_VariableState_conforms {ctx₁ ctx₂ : WfIRContext OpInfo}
    (state : InterpreterState ctx₁) :
    WfIRContext.WithCreatedOps ctx₁ ctx₂ →
    VariableState.ValuesConform state.variables.variables ctx₂ := by
  intro h
  induction h
  case Nil => grind [cases InterpreterState, cases VariableState]
  case CreatedOp ctx₁ ctx₂ ctx₃ _ hctx₃ hi =>
    simp only [VariableState.ValuesConform] at hi ⊢
    grind [cases InterpreterState, cases VariableState]

@[local grind →]
theorem WfIRContext.WithCreatedOps.preserves_VariableState_inBounds {ctx₁ ctx₂ : WfIRContext OpInfo}
    (state : InterpreterState ctx₁) :
    WfIRContext.WithCreatedOps ctx₁ ctx₂ →
    ∀ (val : ValuePtr), val ∈ state.variables.variables → val.InBounds ctx₂.raw := by
  grind [cases InterpreterState, cases VariableState]

/--
When there is a match and no errors, the output context is only modified by creating
new operations.
-/
@[local grind]
def LocalRewritePattern.ReturnCtxChanges (pattern : LocalRewritePattern OpCode) : Prop :=
  ∀ ctx op (hop : op.InBounds ctx.raw) newCtx newOps newValues, pattern.run ctx op hop = some (newCtx, some (newOps, newValues)) →
  WfIRContext.WithCreatedOps ctx newCtx

/--
When there is a match and no errors, the returned operations are exactly the new ones
created in the pattern.
-/
def LocalRewritePattern.ReturnOps
  (pattern : LocalRewritePattern OpCode) : Prop :=
  ∀ ctx op (hop : op.InBounds ctx.raw) newCtx newOps newValues,
  pattern.run ctx op hop = some (newCtx, some (newOps, newValues)) →
  ∀ newOp, newOp ∈ newOps ↔ newOp.InBounds newCtx.raw ∧ ¬newOp.InBounds ctx.raw

/--
The operations returned by the pattern are pairwise distinct.

Since we insert the returned operations one by one before the matched operation, the rewrite
must not return the same operation twice.
-/
def LocalRewritePattern.ReturnOpsNodup (pattern : LocalRewritePattern OpCode) : Prop :=
  ∀ ctx op (hop : op.InBounds ctx.raw) newCtx newOps newValues,
  pattern.run ctx op hop = some (newCtx, some (newOps, newValues)) →
  newOps.toList.Nodup

/--
The pattern returns the same number of values as the number of results of the matched operation.
-/
def LocalRewritePattern.ReturnValues (pattern : LocalRewritePattern OpCode) : Prop :=
  ∀ ctx op (hop : op.InBounds ctx.raw) newCtx newOps newValues,
  pattern.run ctx op hop = some (newCtx, some (newOps, newValues)) →
  newValues.size = op.getNumResults! ctx.raw

/--
All values returned by the pattern are in bounds of the new context.
-/
def LocalRewritePattern.ReturnValuesInBounds (pattern : LocalRewritePattern OpCode) : Prop :=
  ∀ ctx op (hop : op.InBounds ctx.raw) newCtx newOps newValues, pattern.run ctx op hop = some (newCtx, some (newOps, newValues)) →
  ∀ v ∈ newValues, v.InBounds newCtx.raw

/-- No value returned by the pattern is one of `op`'s own result pointers. -/
def LocalRewritePattern.ReturnValuesNotOwnResults (pattern : LocalRewritePattern OpCode) : Prop :=
  ∀ ctx op (hop : op.InBounds ctx.raw) newCtx newOps newValues, pattern.run ctx op hop = some (newCtx, some (newOps, newValues)) →
  ∀ hop' : op.InBounds newCtx.raw, ∀ v ∈ newValues, v ∉ op.getResults! newCtx.raw

/--
Every new value that comes from the original context has to dominate the program point where the
old operation is being replaced.
-/
def LocalRewritePattern.ReturnValuesDominate (pattern : LocalRewritePattern OpCode) : Prop :=
  ∀ ctx op (hop : op.InBounds ctx.raw) newCtx newOps newValues, pattern.run ctx op hop = some (newCtx, some (newOps, newValues)) →
  ∀ v ∈ newValues, v.InBounds ctx.raw → v.DominatesIp (InsertPoint.before op) ctx

/-- The matched operation has no regions. -/
def LocalRewritePattern.MatchedOpHasNoRegions (pattern : LocalRewritePattern OpCode) : Prop :=
  ∀ ctx op (hop : op.InBounds ctx.raw) newCtx newOps newValues, pattern.run ctx op hop = some (newCtx, some (newOps, newValues)) →
  op.getNumRegions! ctx.raw = 0

/--
Indexed access on the returned values is in bounds of the new context.
Discharges the second `sorry` in `LocalRewritePattern.Mapping`.
-/
theorem LocalRewritePattern.ReturnValuesInBounds.getElem_inBounds
    {pattern : LocalRewritePattern OpCode}
    (hReturn : pattern.ReturnValuesInBounds)
    (hpattern : pattern.run ctx op hop = some (newCtx, some (newOps, newValues)))
    {index : Nat} (hindex : index < newValues.size) :
    newValues[index]!.InBounds newCtx.raw := by
  rw [getElem!_pos newValues index hindex]
  exact hReturn ctx op hop newCtx newOps newValues hpattern newValues[index] (Array.getElem_mem hindex)

/--
A value that is in bounds of the input context is also in bounds of the new context returned
by the pattern. Discharges the third `sorry` in `LocalRewritePattern.Mapping`.
-/
theorem LocalRewritePattern.ReturnCtxChanges.valuePtr_inBounds
    {pattern : LocalRewritePattern OpCode}
    (hReturn : pattern.ReturnCtxChanges)
    (hpattern : pattern.run ctx op hop = some (newCtx, some (newOps, newValues)))
    {v : ValuePtr} (vInBounds : v.InBounds ctx.raw) :
    v.InBounds newCtx.raw := by
  have hCreated := hReturn ctx op hop newCtx newOps newValues hpattern
  have := hCreated.inBounds_mono (GenericPtr.value v) (by grind)
  grind

def LocalRewritePattern.mapping
    {pattern : LocalRewritePattern OpCode}
    (hpattern : pattern.run ctx op hop = some (newCtx, some (newOps, newValues)))
    (hreturn : pattern.ReturnValuesInBounds := by grind)
    (hreturn₂ : pattern.ReturnValues := by grind)
    (hreturn₃ : pattern.ReturnCtxChanges := by grind) :
    ValueMapping ctx newCtx :=
  fun ⟨v, vInBounds⟩ =>
    if h : v ∈ op.getResults ctx.raw then
      let index := (op.getResults ctx.raw).idxOf v
      have : v = op.getResult index :=
        (OperationPtr.getResult_eq_of_idxOf_getResults (hCount_op := hop) h rfl).symm
      ⟨newValues[index]!, by
        apply LocalRewritePattern.ReturnValuesInBounds.getElem_inBounds hreturn hpattern
        grind [LocalRewritePattern.ReturnValues]⟩
    else
      ⟨v, by grind⟩

/--
Preservation of semantics for a local rewrite pattern.
If the pattern matches an operation and return new operations and values, then interpreting
the matched operation in a state is refined by interpreting the new operations in a refined state.
The resulting memory and replacement values refine their source counterparts.
-/
def LocalRewritePattern.PreservesSemantics
  (pattern : LocalRewritePattern OpCode)
  (_ : pattern.ReturnOps) (_ : pattern.ReturnCtxChanges)
  (_ : pattern.ReturnValuesInBounds) (_ : pattern.ReturnValues) : Prop :=
  ∀ ctx (root : OperationPtr) (ctxDom : ctx.Dom root) (ctxVerif : ctx.Verified root)
    (op : OperationPtr) (opInBounds : op.InBounds ctx.raw) (opInRoot : root.Ancestor op ctx),
  ∀ newCtx newOps newValues (hpattern : pattern.run ctx op opInBounds = some (newCtx, some (newOps, newValues))),
  ∀ (state : InterpreterState ctx), state.EquationLemmaAt (InsertPoint.before op) →
  ∀ newState cf, interpretOp op state = some (newState, cf) →
  ∀ sourceValues, (op.getResults! ctx.raw).mapM (newState.variables.getVar? ·) = some sourceValues →
  ∀ (state' : InterpreterState newCtx), state'.EquationLemmaAt (InsertPoint.before op) →
  state'.DefinesDominating (InsertPoint.before op) →
  state.isRefinedByAt state' (LocalRewritePattern.mapping hpattern) (.at (.before op)) (.at (.before op)) →
  ∃ newState',
    interpretOpList newOps.toList state' (by grind [ReturnOps]) = some (newState', cf) ∧
    MemoryState.isRefinedBy newState.memory newState'.memory ∧
    ∃ targetValues,
      newValues.mapM (newState'.variables.getVar? ·) = some targetValues ∧
      sourceValues ⊒ targetValues

/--
Applying the pattern as a local rewrite preserves the dominance-wellformedness of the context.
-/
def LocalRewritePattern.RewritePreservesDom (pattern : LocalRewritePattern OpCode) : Prop :=
  ∀ (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (opInBounds : op.InBounds rewriter.ctx.raw) (rewriter' : PatternRewriter OpCode),
    RewritePattern.fromLocalRewrite pattern rewriter op opInBounds = some rewriter' →
    ∀ root, rewriter.ctx.Dom root → rewriter'.ctx.Dom root

/--
Applying the pattern as a local rewrite preserves the verification-wellformedness of the context.
-/
def LocalRewritePattern.RewritePreservesVerified (pattern : LocalRewritePattern OpCode) : Prop :=
  ∀ (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (opInBounds : op.InBounds rewriter.ctx.raw) (rewriter' : PatternRewriter OpCode),
    RewritePattern.fromLocalRewrite pattern rewriter op opInBounds = some rewriter' →
    ∀ root, rewriter.ctx.Verified root → rewriter'.ctx.Verified root

/--
Preserves block-level dominance.
This is a strong property that will be simplified in the future in favor of a condition
on the successors of the matched operation and the new operations.
-/
def LocalRewritePattern.RewritePreservesBlockDominance (pattern : LocalRewritePattern OpCode) : Prop :=
  ∀ (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (opInBounds : op.InBounds rewriter.ctx.raw) (rewriter' : PatternRewriter OpCode),
    RewritePattern.fromLocalRewrite pattern rewriter op opInBounds = some rewriter' →
    ∀ (b₁ b₂ : BlockPtr), b₁.InBounds rewriter.ctx.raw → b₂.InBounds rewriter.ctx.raw →
      (b₁.Dominates b₂ rewriter'.ctx ↔ b₁.Dominates b₂ rewriter.ctx)

/--
This proposition contains all the correctness obligations that a `LocalRewritePattern` must satisfy
to derive a proof of global soundness of the transformation.
-/
structure LocalRewritePattern.Sound (pattern : LocalRewritePattern OpCode) : Prop where
  /-- The pattern returns the input context whenever there are no errors and no match. -/
  returnsCtxNoChanges : pattern.ReturnsCtxNoChanges
  /-- On a match, the output context is only modified by creating new operations. -/
  returnCtxChanges : pattern.ReturnCtxChanges
  /-- On a match, the returned operations are exactly the newly created ones. -/
  returnOps : pattern.ReturnOps
  /-- The returned operations are pairwise distinct (required for the driver's insert loop). -/
  returnOpsNodup : pattern.ReturnOpsNodup
  /-- The pattern returns one value per result of the matched operation. -/
  returnValues : pattern.ReturnValues
  /-- All returned values are in bounds of the new context. -/
  returnValuesInBounds : pattern.ReturnValuesInBounds
  /-- No returned value is one of `op`'s own result pointers. -/
  returnValuesNotOwnResults : pattern.ReturnValuesNotOwnResults
  /-- Every forwarded pre-existing returned value dominates the point before `op`. -/
  returnValuesDominate : pattern.ReturnValuesDominate
  /-- The matched operation has no regions. -/
  matchedOpHasNoRegions : pattern.MatchedOpHasNoRegions
  /-- Interpreting the matched operation is refined by interpreting the new operations. -/
  preservesSemantics :
    pattern.PreservesSemantics returnOps returnCtxChanges returnValuesInBounds returnValues
  /-- The driver-applied rewrite preserves dominance-wellformedness. -/
  rewritePreservesDom : pattern.RewritePreservesDom
  /-- The driver-applied rewrite preserves verification. -/
  rewritePreservesVerified : pattern.RewritePreservesVerified
  /-- The driver-applied rewrite preserves block-level dominance. -/
  rewritePreservesBlockDominance : pattern.RewritePreservesBlockDominance
