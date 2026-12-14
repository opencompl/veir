module

public import Veir.PatternRewriter.Puddle.Execution.Basic
public import Veir.Rewriter.WfRewriter.Retag
import all Veir.PatternRewriter.Puddle.Execution.Emit
import all Veir.PatternRewriter.Basic
import all Veir.Rewriter.WfRewriter.Basic
import all Veir.Rewriter.Basic
import all Veir.IR.Fields
import all Veir.IR.Basic
import all Veir.IR.OpCode
import all Veir.IR.Mutators
import Veir.GlobalOpInfo

/-! Shared in-place semantics for single patterns and merged matchers. -/

namespace Veir.Puddle.Scoped
namespace Single

/-- All inputs to one detached, single-result creation, before allocating an ID. -/
public structure Producer where
  kind : OpKind OpCode
  type : TypeAttr
  operands : Array ValuePtr

@[inline] private def Producer.write (p : Producer) (ctx : WfIRContext OpCode) : Option (WfIRContext OpCode × OperationPtr) :=
  if hv : ∀ v ∈ p.operands, v.InBounds ctx.raw then
    createOne ctx p.kind.1 p.type p.operands p.kind.2 hv
  else none

/-- The exact contribution of this producer to the reference local rewrite. -/
public def Producer.materialize (p : Producer) (ctx : WfIRContext OpCode) :
    Option (WfIRContext OpCode × Array OperationPtr × Array ValuePtr) := do
  let (ctx, op) ← p.write ctx
  return (ctx, #[op], #[op.getResult 0])

end Single

namespace InPlace

/-- The original result and every operand edge must be reusable. Reject a
self-reference and preserve the ordinary allocator's failure on ID collision. -/
@[expose] public def Fits (p : Single.Producer) (ctx : IRContext OpCode) (o : OperationPtr) : Prop :=
  o.getNumRegions! ctx = 0 ∧ o.getNumSuccessors! ctx = 0 ∧ (o.getParent! ctx).isSome ∧
  p.operands = o.getOperands! ctx ∧ #[p.type] = o.getResultTypes! ctx ∧
  (o.getResult 0 : ValuePtr) ∉ p.operands ∧
  ctx.operations.contains ⟨ctx.nextID⟩ = false

@[inline] private instance (p ctx o) : Decidable (Fits p ctx o) := by
  -- Fetch the root just once. Operand bounds follow from well-formedness.
  let root := o.get! ctx
  exact decidable_of_iff (root.regions.size = 0 ∧ root.blockOperands.size = 0 ∧
    root.parent.isSome ∧ p.operands = root.operands.map (·.value) ∧
    #[p.type] = root.results.map (·.type) ∧ (o.getResult 0 : ValuePtr) ∉ p.operands ∧
    ctx.operations.contains ⟨ctx.nextID⟩ = false) Iff.rfl

/-- Revisit the replacement and its users. An operand producer becomes
a single-user candidate exactly when all its uses belong to this root. -/
public def reschedule (rw : PatternRewriter OpCode) (o : OperationPtr) (operands : Array ValuePtr) :
    PatternRewriter.Worklist := Id.run do
  let next := {rw with worklist := rw.worklist.push o}
  let result := (o.getResult 0 : ValuePtr)
  let next := if hv : result.InBounds next.ctx.raw then next.addUsersInWorklist result hv else next
  let mut work := next.worklist
  for operand in operands do
    let some defOp := operand.definingOp? | continue
    if PatternRewriter.useChainHasAtMostOneUserBesides rw.ctx.raw
        (operand.getFirstUse! rw.ctx.raw) o (some o) then
      work := work.push defOp
  return work

def updateRoot (rw : PatternRewriter OpCode) (o : OperationPtr)
    (h : o.InBounds rw.ctx.raw) (p : Single.Producer) : PatternRewriter OpCode :=
  let work := reschedule rw o p.operands
  ⟨WfRewriter.retag rw.ctx o p.kind h, true, work⟩

/-- A single pattern resets the action flag on a miss. The greedy driver
preserves the incoming flag. The in-place case is the same for both drivers.

Reference semantics allowing a root to keep its identity. The second
case requires a successful allocation witness from the local rule
with exactly the proposed opcode, properties, operands and result. -/
public inductive Step (greedy : Bool) (pat : LocalRewritePattern OpCode) (rw : PatternRewriter OpCode)
    (o : OperationPtr) (h : o.InBounds rw.ctx.raw) : Option (PatternRewriter OpCode) → Prop where
  | ordinary : Step greedy pat rw o h
      ((if greedy then RewritePattern.GreedyRewritePattern #[RewritePattern.fromLocalRewrite pat]
        else RewritePattern.fromLocalRewrite pat) rw o h)
  | inPlace (p : Single.Producer) (fits : Fits p rw.ctx.raw o)
      (after : WfIRContext OpCode) (fresh : OperationPtr)
      (hv : ∀ v ∈ p.operands, v.InBounds rw.ctx.raw)
      (alloc : WfRewriter.createOp rw.ctx p.kind.1 #[p.type] p.operands #[] #[] p.kind.2 none hv =
        some (after, fresh))
      (reference : pat rw.ctx o = some (after, some (#[fresh], #[(fresh.getResult 0 : ValuePtr)])))
      (next : PatternRewriter OpCode) (action : next.hasDoneAction)
      (work : next.worklist = reschedule rw o p.operands)
      (effect : next.ctx.raw = {rw.ctx.raw with
        operations := rw.ctx.raw.operations.insert o {rw.ctx.raw.operations[o]! with
          opType := p.kind.1, properties := p.kind.2, attrs := DictionaryAttr.empty}}) :
      Step greedy pat rw o h (some next)

private theorem created (p : Single.Producer) (ctx : WfIRContext OpCode)
    (hv : ∀ v ∈ p.operands, v.InBounds ctx.raw)
    (free : ctx.raw.operations.contains ⟨ctx.raw.nextID⟩ = false) :
    ∃ pair, Single.createOne ctx p.kind.1 p.type p.operands p.kind.2 hv = some pair := by
  cases ha : Single.createOne ctx p.kind.1 p.type p.operands p.kind.2 hv with
  | some pair => exact ⟨pair, rfl⟩
  | none =>
    unfold Single.createOne at ha
    split at ha <;> try contradiction
    rename_i hn
    unfold Single.alloc at hn
    split at hn <;> try contradiction
    rename_i he
    simp [Rewriter.createEmptyOp, OperationPtr.allocEmpty, free] at he

theorem update_correct {greedy : Bool} {pat : LocalRewritePattern OpCode}
    (rw : PatternRewriter OpCode) (o : OperationPtr) (h : o.InBounds rw.ctx.raw)
    (p : Single.Producer) (fits : Fits p rw.ctx.raw o)
    (ref : pat rw.ctx o = (do
      let (ctx, ops, vs) ← p.materialize rw.ctx
      return (ctx, some (ops, vs)))) :
    Step greedy pat rw o h (some (updateRoot rw o h p)) := by
  have ⟨_, _, _, operands, _, _, free⟩ := fits
  have hv : ∀ v ∈ p.operands, v.InBounds rw.ctx.raw := by
    rw [operands]
    exact fun _ v => OperationPtr.getOperands!_inBounds rw.ctx.wellFormed.1 h v
  obtain ⟨⟨after, fresh⟩, alloc⟩ := created p rw.ctx hv free
  refine Step.inPlace p fits after fresh hv ?_ ?_ (updateRoot rw o h p) rfl rfl
    (WfRewriter.retag_eq rw.ctx o p.kind h)
  · rw [← Single.createOne_eq]
    exact alloc
  · rw [ref]
    simp only [Single.Producer.materialize, Single.Producer.write, dite_eq_left hv, alloc]
    rfl

end InPlace
end Veir.Puddle.Scoped
