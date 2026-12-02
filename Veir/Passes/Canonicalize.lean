module

public import Veir.Pass
public import Veir.PatternRewriter.Basic
import Veir.Analysis.DataFlow.SparseConstantPropagationAnalysis
import Veir.Analysis.DataFlow.DeadCodeAnalysis
import Veir.Interfaces.FoldInterfaces
import Veir.Interfaces.ControlFlowInterfaces
import Veir.Passes.Matching
import Veir.Passes.Canonicalize.UniqueConstants
import Veir.PatternRewriter.Puddle.Builders
import Veir.PatternRewriter.Puddle.Execution
import Veir.Rewriter.ContextExtension

namespace Veir

/-!
  # Canonicalize pass

  Rewrites operations into canonical forms, including propagating constants,
  folding operations, turning branches with constant conditions into unconditional
  branches, moving constants to the right side of commutative operations,
  and reducing modular constants to their canonical representatives.
-/

def canonicalizeModArithConstant (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (_ : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  rlet some (_, props) := matchOp op rewriter.ctx.raw Mod_Arith.constant 0
    | return rewriter
  let resultType := (op.getResult 0 : ValuePtr).getType rewriter.ctx.raw
  let .modArithType modArithType := resultType.val
    | return rewriter
  let canonicalValue := props.value.value % modArithType.modulus.value
  if canonicalValue = props.value.value then return rewriter
  let canonicalProps : ModArithConstantProperties :=
    { value := { props.value with value := canonicalValue } }
  return rewriter.setProperties op Mod_Arith.constant canonicalProps

open Puddle in
/-- Commute a constant-like left operand on a fixed-shape GMIR operation, retaining all results. -/
private def commuteGmirConstantPattern (opcode : GMIR) (numResults : Nat := 1) : Pattern OpCode :=
  Pattern.Builder
    (do
      let lhs ← MatchProg.value (← MatchProg.type (Attr := TypeAttr))
      let rhs ← MatchProg.value (← MatchProg.type (Attr := TypeAttr))
      let resultTypes ← (Array.range numResults).mapM fun _ => MatchProg.type (Attr := TypeAttr)
      let root ← MatchProg.root (.gmir opcode) #[lhs, rhs] resultTypes
      let () ← MatchProg.inspectOperation (Outputs := Unit) root.op fun ctx op hop => do
        if hcount : 2 ≤ op.getNumOperands ctx.raw hop then
          guard ((op.getOperand ctx.raw 0 hop (by grind)).isConstantLike ctx.raw &&
            !(op.getOperand ctx.raw 1 hop (by grind)).isConstantLike ctx.raw)
        else none
      return (lhs, rhs, resultTypes, root.properties))
    (fun (lhs, rhs, resultTypes, props) =>
      CreateProg.operation (.gmir opcode) #[rhs, lhs] resultTypes (.inr props))
    (fun op => op)

/-- Closed patterns for GMIR's commutative binary operations; g_uaddo has two results. -/
private def commuteGmirConstant : GMIR → Option (Puddle.CompiledPattern OpCode)
  | .g_add => some (commuteGmirConstantPattern .g_add).compile
  | .g_mul => some (commuteGmirConstantPattern .g_mul).compile
  | .g_and => some (commuteGmirConstantPattern .g_and).compile
  | .g_or => some (commuteGmirConstantPattern .g_or).compile
  | .g_xor => some (commuteGmirConstantPattern .g_xor).compile
  | .g_smulh => some (commuteGmirConstantPattern .g_smulh).compile
  | .g_umulh => some (commuteGmirConstantPattern .g_umulh).compile
  | .g_smin => some (commuteGmirConstantPattern .g_smin).compile
  | .g_smax => some (commuteGmirConstantPattern .g_smax).compile
  | .g_umin => some (commuteGmirConstantPattern .g_umin).compile
  | .g_umax => some (commuteGmirConstantPattern .g_umax).compile
  | .g_uaddsat => some (commuteGmirConstantPattern .g_uaddsat).compile
  | .g_saddsat => some (commuteGmirConstantPattern .g_saddsat).compile
  | .g_uaddo => some (commuteGmirConstantPattern .g_uaddo 2).compile
  | _ => none

public def commutativeConstantRHS (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  let opType := op.getOpType rewriter.ctx.raw
  if let .gmir opcode := opType then
    if let some pattern := commuteGmirConstant opcode then
      return ← pattern.run rewriter op opInBounds
  -- Other dialects retain the generic stable partition, including variable operand counts.
  if ¬ opType.isCommutative then return rewriter
  let operands := op.getOperands rewriter.ctx.raw
  let certified : Array {value : ValuePtr // value.InBounds rewriter.ctx.raw} :=
    operands.attach.map fun value =>
      ⟨value.val, OperationPtr.getOperands_inBounds (by grind) opInBounds value.property⟩
  let partitioned :=
    if htwo : certified.size = 2 then
      let lhs := certified[0]'(by grind)
      let rhs := certified[1]'(by grind)
      if lhs.val.isConstantLike rewriter.ctx.raw lhs.property &&
          !rhs.val.isConstantLike rewriter.ctx.raw rhs.property then
        #[rhs, lhs]
      else certified
    else
      /- Stable partition: non-constant operands first, then the constants. -/
      certified.filter (fun v => !v.val.isConstantLike rewriter.ctx.raw v.property) ++
        certified.filter (fun v => v.val.isConstantLike rewriter.ctx.raw v.property)
  let reordered : Array ValuePtr := partitioned.map (·.val)
  have hreordered : ∀ (value : ValuePtr), value ∈ reordered → value.InBounds rewriter.ctx.raw := by
    intro value hmem
    obtain ⟨certified, _, rfl⟩ := Array.mem_map.mp hmem
    exact certified.property
  if reordered == operands then return rewriter
  let resultTypes := op.getResultTypes rewriter.ctx.raw
  let properties := op.getProperties rewriter.ctx.raw opType
  rlet! (rewriter, newOp) ← rewriter.createOp opType resultTypes reordered
    #[] #[] properties (some $ .before op)
  return ← rewriter.tryReplaceOp op newOp

/-- Replace a branch whose constant operands select a single successor with an
    unconditional branch to that successor. -/
def simplifyConstantBranch (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (hop : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  if op.getNumSuccessors rewriter.ctx.raw < 2 then return rewriter
  let opType := op.getOpType rewriter.ctx.raw
  let some ⟨brOpCode, brProperties⟩ :=
      opType.unconditionalBranch? (op.getProperties rewriter.ctx.raw opType)
    | return rewriter
  let operands := (op.getOperands rewriter.ctx.raw hop).attach.map fun value =>
    value.val.constantValue rewriter.ctx.raw
      (OperationPtr.getOperands_inBounds (by grind) hop value.property)
  rlet some index := BranchOpInterface.getSuccessorIndexForOperands? op operands rewriter.ctx.raw
    | return rewriter
  rlet some forwarded := BranchOpInterface.getSuccessorOperands? op index rewriter.ctx.raw
    | return rewriter
  let successor := op.getSuccessor rewriter.ctx.raw index
  have hforward : ∀ value ∈ forwarded.forwardedOperands, value.InBounds rewriter.ctx.raw := by grind
  have hsuccessor : successor.InBounds rewriter.ctx.raw := by
    apply OperationPtr.getSuccessors_inBounds (operation := op) (by grind) (by assumption)
    exact OperationPtr.getSuccessors.mem_getSuccessor (by assumption) (by grind)
  rlet! (rewriter, _) ← rewriter.createOp brOpCode #[] forwarded.forwardedOperands
    #[successor] #[] brProperties (some (.before op))
  return ← rewriter.tryEraseOp op

/-! ## Pass implementation -/

/-- Replace a used SSA value with the constant found by the analysis, if its
    recorded dialect can materialize it. -/
private def replaceKnownConstant {bounds : LatticeAnchor → Prop} (ctx : WfIRContext OpCode)
    (facts : DataFlowContext bounds) (value : ValuePtr) (ip : InsertPoint)
    (hv : value.InBounds ctx.raw) (hip : ip.InBounds ctx.raw) :
    Option (ContextExtension ctx) := do
  if !value.hasUses ctx.raw || value.isConstantLike ctx.raw then return .refl ctx
  let some fact := facts.getFact? .sparseConstant (.ValuePtr value) | return .refl ctx
  let .constant constant := fact.payload.latticeElement | return .refl ctx
  let some opCode := fact.payload.metadata | return .refl ctx
  let type := value.getType ctx.raw hv
  let some ⟨constantOpCode, properties⟩ := opCode.materializeConstant constant type
    | return .refl ctx
  rlet! (extension, constantOp) ← (ContextExtension.refl ctx).createOp constantOpCode #[type]
    #[] #[] #[] properties (some ip) (by grind) (by grind) (by grind) (by grind)
  return ← extension.replaceValue value (constantOp.getResult 0) (extension.value_inBounds hv) (by grind)

/-- Run constant propagation and then perform the rewrites it exposes. -/
private def propagateConstants (ctx : WfIRContext OpCode) (root : OperationPtr)
    (hroot : root.InBounds ctx.raw) :
    Option (ContextExtension ctx) := do
  let facts ← fixpointSolve root #[SparseConstantPropagationAnalysis, DeadCodeAnalysis] ctx hroot
  let (ops, blocks) := ctx.raw.pointerSnapshot
  let mut extension := ContextExtension.refl ctx
  for op in ops do
    have hop := extension.operation_inBounds op.property
    if (op.val.getParent extension.ctx.raw hop).isSome then
      let snapshot := extension
      let inner ← (op.val.getResults snapshot.ctx.raw).attach.foldlM
          (init := ContextExtension.refl snapshot.ctx)
          fun (inner : ContextExtension snapshot.ctx)
            (result : {value : ValuePtr // value ∈ op.val.getResults snapshot.ctx.raw}) => do
        have hresult : result.val.InBounds snapshot.ctx.raw := by
          exact OperationPtr.getResults_mem_inBounds hop result.val result.property
        let changed ← replaceKnownConstant inner.ctx facts result.val (.before op.val)
          (inner.value_inBounds hresult) (by grind)
        return inner.trans changed
      extension := snapshot.trans inner
  for block in blocks do
    have hblock : block.val.InBounds extension.ctx.raw := by
      have h := extension.preserves (.block block.val) (by simpa using block.property)
      simpa using h
    let snapshot := extension
    let start := InsertPoint.atStart block.val snapshot.ctx.raw hblock
    have hstart : start.InBounds snapshot.ctx.raw := by grind
    let inner ← (block.val.argumentPtrs snapshot.ctx.raw hblock).foldlM
        (init := ContextExtension.refl snapshot.ctx)
        fun (inner : ContextExtension snapshot.ctx)
          (argument : {value : ValuePtr // value.InBounds snapshot.ctx.raw}) => do
      let changed ← replaceKnownConstant inner.ctx facts argument.val start
        (inner.value_inBounds argument.property) (inner.insertPoint_inBounds hstart)
      return inner.trans changed
    extension := snapshot.trans inner
  return extension

def CanonicalizePass.impl (options : PassOptions) (ctx : WfIRContext OpCode)
    (op : OperationPtr) (hop : op.InBounds ctx.raw) :
    ExceptT String IO {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := do
  let mut current : {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := ⟨ctx, hop⟩
  let mut patterns : Array (RewritePattern OpCode) := #[]
  if (options.get? "sccp").getD true then
    let some propagated := propagateConstants current.val op current.property
      | throw "Error while propagating constants"
    current := ⟨propagated.ctx, propagated.operation_inBounds current.property⟩
    patterns := patterns.push foldOperation
  if (options.get? "constant-branch").getD true then
    patterns := patterns.push simplifyConstantBranch
  if (options.get? "mod-arith-constant").getD true then
    patterns := patterns.push canonicalizeModArithConstant
  if (options.get? "commutative-constant-rhs").getD true then
    patterns := patterns.push commutativeConstantRHS
  let pattern := RewritePattern.GreedyRewritePattern patterns
  let some result := RewritePattern.applyInContext pattern current.val op (hroot := current.property)
    | throw "Error while applying canonicalization patterns"
  current := result
  if (options.get? "unique-constants").getD true then
    current ← UniqueConstants.run current.val op current.property
  return current

public def CanonicalizePass : Pass OpCode :=
  { name := "canonicalize"
    description := "Rewrite operations into a canonical form."
    options := .ofList [
      ("sccp",
        { description := "Propagate constants, then fold operations to constants or operands."
          defaultValue := true }),
      ("constant-branch",
        { description := "Replace branches with constant conditions by unconditional branches."
          defaultValue := true }),
      ("mod-arith-constant",
        { description := "Reduce modular constants to their canonical representatives."
          defaultValue := true }),
      ("unique-constants",
        { description := "Deduplicate constants and hoist them to the top of their isolated scope."
          defaultValue := true }),
      ("commutative-constant-rhs",
        { description := "Move constants to the right side of commutative operations."
          defaultValue := true })]
    run := CanonicalizePass.impl }

end Veir
