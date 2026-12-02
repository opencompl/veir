module

public import Veir.Passes.Legalization.LegalizerInfo
import Veir.PatternRewriter.Basic
import Veir.Passes.Legalization.LegalizerHelper
import Veir.Passes.Legalization.LegalizationArtifactCombiner
import Veir.PatternRewriter.Puddle.Execution
import Veir.Interfaces.ControlFlowInterfaces

/-!
# GMIR Legalizer

This file implements the target-independent legalizer. A target builds its legalization pass by
calling `LegalizerInfo.legalize` with its target specific `LegalizerInfo`.

Also see:
https://github.com/llvm/llvm-project/blob/main/llvm/include/llvm/CodeGen/GlobalISel/Legalizer.h
-/

namespace Veir

public section

namespace LegalizerInfo

/-- Whether `opcode` is an artifact, as in LLVM's `Legalizer.cpp`. -/
private def isArtifact : GMIR → Bool
  | .g_trunc | .g_zext | .g_anyext | .g_sext | .g_merge_values | .g_unmerge_values => true
  | _ => false

/-- Whether an operand of `op` is the result of a gMIR operation that is not legal yet. -/
private def hasIllegalSource (info : LegalizerInfo) (ctx : WfIRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx.raw) : Bool :=
  (op.getOperands ctx.raw hop).attach.any fun operand =>
    have hoperand : operand.val.InBounds ctx.raw :=
      OperationPtr.getOperands_inBounds (by grind) hop operand.property
    match hvalue : operand.val with
    | .opResult result =>
      match hsource : toDialect? GMIR (result.op.getOpType ctx.raw (by grind)) with
      | some opcode => !(info.getAction ctx.raw result.op opcode matches .legal)
      | none => false
    | _ => false

/--
Applies the action of the rules to `op`. Does not match legal operations or illegal ones.

An artifact is not legalized while its source is still illegal. LLVM's legalizer legalizes all
other instructions before it combines artifacts, and only legalizes the artifacts it cannot combine.
Legalizing the source first may turn it into an artifact that the artifact combiner folds away,
e.g. widening a `g_icmp` under a `g_zext` leaves `g_zext (g_trunc (g_icmp))`.
-/
private def legalizeInstrStep (info : LegalizerInfo) : LocalRewritePattern OpCode :=
  fun ctx op hop => do
    rlet some opcode := toDialect? GMIR (op.getOpType ctx.raw) | return {ctx, replacements := none}
    if isArtifact opcode && hasIllegalSource info ctx op hop then return {ctx, replacements := none}
    let pattern? : Option (LocalRewritePattern OpCode) := match info.getAction ctx.raw op opcode with
      | .widenScalar typeIdx width => widenScalar? opcode typeIdx width
      | .narrowScalar typeIdx width =>
        (narrowScalar? opcode typeIdx width).map Puddle.Pattern.interpret
      | .lower => (lower? opcode).map Puddle.Pattern.interpret
      | .custom => (info.legalizeCustom opcode).map Puddle.Pattern.interpret
      | .legal | .unsupported => none
    let some pattern := pattern? | return {ctx, replacements := none}
    pattern ctx op hop

/-- Combines the artifact `op` away with the first `tryCombineInstruction` pattern that applies. -/
private def combineArtifactStep : LocalRewritePattern OpCode :=
  fun ctx op hop => do
    rlet some opcode := toDialect? GMIR (op.getOpType ctx.raw) | return {ctx, replacements := none}
    go ctx op hop (tryCombineInstruction opcode)
where
  go (ctx : WfIRContext OpCode) (op : OperationPtr) (hop : op.InBounds ctx.raw) :
      List (Puddle.Pattern OpCode) → Option (LocalRewriteResult ctx)
    | [] => some {ctx, replacements := none}
    | pattern :: patterns => do
      let result ← pattern.interpret ctx op hop
      match result.replacements with
      | some _ => return result
      | none =>
        have hop' : op.InBounds result.ctx.raw := by
          have h := result.preserves (.operation op) (by simpa using hop)
          simpa using h
        let next ← go result.ctx op hop' patterns
        return { next with preserves := fun ptr hptr => next.preserves ptr (result.preserves ptr hptr) }

/-- The error message when `action` cannot legalize `name`, whose type groups have `types`. -/
private def illegalReason (name : String) (types : Array TypeAttr) (action : LegalizeAction) :
    String :=
  let reason := match action, types.find? fun type => (LLT.ofType? type).isNone with
    | .widenScalar (.type idx) _, _ => s!"widening type group {idx} is not implemented"
    | .narrowScalar (.type idx) _, _ => s!"narrowing type group {idx} is not implemented"
    | .lower, _ => "the lowering is not implemented"
    | .custom, _ => "the custom legalization does not apply"
    | _, some type => s!"unsupported type {type}"
    | _, none => "no legalization rule matches"
  s!"unable to legalize {name}: {reason}"

/-! ## Block arguments -/

/-- The action for a block argument of type `type`, or `none` if it has no low-level type. -/
private def blockArgumentAction? (info : LegalizerInfo) (type : TypeAttr) :
    Option LegalizeAction :=
  (LegalityQuery.ofTypes? #[type] ()).map info.getBlockArgumentAction

/--
  The blocks in the functions under `root` that a branch jumps to. Only their arguments are phis:
  the arguments of an entry block are the parameters of the function.
-/
private def phiBlocks (ctx : WfIRContext OpCode) (root : OperationPtr) (hroot : root.InBounds ctx.raw) :
    List {block : BlockPtr // block.InBounds ctx.raw} := Id.run do
  let functions := collectNestedFunctions ctx root hroot
  let mut blocks := []
  for ⟨func, hmem⟩ in functions.val.attach do
    have hfunc := functions.property func hmem
    if hregions : 0 < func.getNumRegions ctx.raw hfunc then
      let region := func.getRegion ctx.raw 0 hfunc hregions
      have hregion : region.InBounds ctx.raw := by grind
      let mut next : {p : Option BlockPtr // p.maybe BlockPtr.InBounds ctx.raw} :=
        ⟨region.getFirstBlock ctx.raw hregion, by grind⟩
      while hn : next.val.isSome do
        let block := next.val.get hn
        have hblock : block.InBounds ctx.raw := by grind
        if block.hasPredecessor ctx.raw then blocks := ⟨block, hblock⟩ :: blocks
        next := ⟨block.getNextBlock ctx.raw hblock, by grind⟩
  return blocks.reverse

/-- Widens the block arguments in the functions under `root` as the block-argument rules ask. -/
private def legalizeBlockArguments (info : LegalizerInfo) (ctx : WfIRContext OpCode)
    (root : OperationPtr) (hroot : root.InBounds ctx.raw) : Except String (ContextExtension ctx) :=
  (phiBlocks ctx root hroot).foldlM (init := ContextExtension.refl ctx)
      fun (extension : ContextExtension ctx) (block : {b : BlockPtr // b.InBounds ctx.raw}) => do
    have hblock : block.val.InBounds extension.ctx.raw := by
      have h := extension.preserves (.block block.val) (by simpa using block.property)
      simpa using h
    let args := (block.val.argumentPtrs extension.ctx.raw hblock).toList.zipIdx.filterMap fun (arg, i) => do
      let .widenScalar (.type 0) width ← blockArgumentAction? info (arg.val.getType extension.ctx.raw arg.property) | none
      return (i, width)
    if args.isEmpty then return extension
    let some widened := widenBlockArguments block.val args extension.ctx hblock
      | throw "unable to widen a block argument: a predecessor is not a branch"
    return ⟨widened.ctx, fun ptr hptr => widened.preserves ptr (extension.preserves ptr hptr)⟩

/-- Fails if a block argument that is a phi is not legal. -/
private def checkBlockArguments (info : LegalizerInfo) (ctx : IRContext OpCode) :
    Except String Unit :=
  ctx.forBlocksDepM fun block hblock => do
    if !block.hasPredecessor ctx hblock then return
    for arg in block.argumentPtrs ctx hblock do
      let type := arg.val.getType ctx arg.property
      match blockArgumentAction? info type with
      | none | some .legal => pure ()
      | some action => throw (illegalReason s!"a block argument of type {type}" #[type] action)

/--
Legalizes the block arguments and all GMIR operations in the functions under `root`. Fails if one of
them remains illegal.
-/
def legalize (info : LegalizerInfo) (ctx : WfIRContext OpCode) (root : OperationPtr)
    (hroot : root.InBounds ctx.raw) :
    Except String {ctx' : WfIRContext OpCode // root.InBounds ctx'.raw} := do
  let extension ← info.legalizeBlockArguments ctx root hroot
  have hroot' := extension.operation_inBounds hroot
  -- As in LLVM, an artifact is combined before it is legalized.
  -- TODO: Use a proper worklist for artifacts.
  let pattern := RewritePattern.GreedyRewritePattern
    #[.fromLocalRewrite combineArtifactStep, .fromLocalRewrite info.legalizeInstrStep]
  let some result := RewritePattern.applyToFunctions pattern extension.ctx root (hroot := hroot')
    | throw "error while applying legalization"
  let ctx := result.val
  -- The greedy rewriter does not report the operations it could not rewrite, so we check the
  -- legality of every operation afterwards.
  ctx.raw.forOpsDepM fun op _ => do
    rlet some opcode := toDialect? GMIR (op.getOpType ctx.raw) | return
    match info.getAction ctx.raw op opcode with
    | .legal => pure ()
    | action =>
      let name := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw))
      throw (illegalReason name (opcode.getTypeGroupTypes op ctx.raw) action)
  info.checkBlockArguments ctx.raw
  return result

end LegalizerInfo

end

end Veir
