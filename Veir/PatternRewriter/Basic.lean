module

public import Veir.Rewriter.WfRewriter
public import Veir.Meta.Tactic.Bounds
public import Veir.Interfaces.DeadCodeInterfaces
public import Veir.Interfaces.FunctionInterfaces



public section

open Std (HashMap)

namespace Veir

variable {OpInfo : Type} [HasOpInfo OpInfo]
variable {ctx : WfIRContext OpInfo}

namespace PatternRewriter

section array_inv

variable [Hashable α] [DecidableEq α] [BEq α]

abbrev ArrayInv (stack : Array (Option α)) (index : HashMap α Nat) :=
  ∀ (op : α) (i : Nat), index[op]? = some i → stack[i]? = some op

omit [DecidableEq α] in
@[grind .]
theorem ArrayInv.pop_nones (h : ArrayInv (α := α) stack index) : ArrayInv (stack.popWhile (· = none)) index := by
  grind [Array.getElem_of_getElem?, Array.getElem?_popWhile_of_false]

end array_inv

/--
- A worklist of operations to be processed by the pattern rewriter.
- This is essentially a LIFO stack, but we can also remove operations in O(1) time.
-/
@[grind]
structure Worklist where
  stack: Array (Option OperationPtr)
  indexInStack: HashMap OperationPtr Nat
  wf_index : ArrayInv stack indexInStack

def Worklist.empty : Worklist where
  stack := #[]
  indexInStack := HashMap.emptyWithCapacity
  wf_index := by grind

instance : Inhabited Worklist := ⟨Worklist.empty⟩

def Worklist.isEmpty (worklist: Worklist) : Bool :=
  worklist.indexInStack.size = 0

def Worklist.push (worklist: Worklist) (op: OperationPtr) : Worklist :=
  if h : worklist.indexInStack.contains op then
    worklist
  else
    let newIndex := worklist.stack.size
    { stack := worklist.stack.push (some op),
      indexInStack := worklist.indexInStack.insert op newIndex,
      wf_index := by grind }

/-- Push an operation during initial seeding, where the traversal visits it only once. -/
@[inline]
private def Worklist.pushNew (worklist : Worklist) (op : OperationPtr) : Worklist :=
  let newIndex := worklist.stack.size
  { stack := worklist.stack.push (some op)
    indexInStack := worklist.indexInStack.insert op newIndex
    wf_index := by grind }

def Worklist.pop (worklist: Worklist) : (Option OperationPtr) × Worklist :=
  let newStack := worklist.stack.popWhile (· = none)
  let hwf : ArrayInv newStack worklist.indexInStack := by grind
  let worklist : Worklist := { worklist with stack := newStack, wf_index := hwf }
  if h : newStack.size = 0 then
    (none, { stack := newStack, indexInStack := HashMap.emptyWithCapacity, wf_index := by grind })
  else
    have hlen : 0 < newStack.size := by grind
    have : ((newStack.back hlen) ≠ none) := by grind
    let op := (newStack.back (by grind)).get (by cases h : newStack.back <;> grind [Option.isSome])
    have := hwf
    -- Inspect the old map before erasing: retaining it across erase forces a copy
    -- of its backing array on every pop.
    let present := worklist.indexInStack.contains op
    let newWorklist : Worklist := {
      stack := newStack.pop,
      indexInStack := worklist.indexInStack.erase op,
      wf_index := by grind
    }
    if present then
      (op, newWorklist)
    else
      (none, newWorklist)

def Worklist.remove (worklist: Worklist) (op: OperationPtr) : Worklist :=
  match h : worklist.indexInStack.get? op with
  | some index =>
    { stack := worklist.stack.set index none (by grind),
      indexInStack := worklist.indexInStack.erase op
      wf_index := by grind
    }
  | none =>
    worklist

variable {worklist rest : Worklist} {op candidate : OperationPtr}

@[grind →]
theorem Worklist.mem_push (h : candidate ∈ (worklist.push op).indexInStack) :
    candidate ∈ worklist.indexInStack ∨ candidate = op := by
  unfold push at h
  split at h <;> grind

@[grind →]
theorem Worklist.mem_remove (h : candidate ∈ (worklist.remove op).indexInStack) :
    candidate ∈ worklist.indexInStack ∧ candidate ≠ op := by
  unfold remove at h
  split at h <;> grind

@[grind →]
theorem Worklist.pop_mem (h : worklist.pop = (some op, rest)) :
    op ∈ worklist.indexInStack := by
  unfold pop at h
  dsimp only at h
  split at h
  · grind
  · split at h <;> grind

@[grind →]
theorem Worklist.pop_rest_mem (h : worklist.pop = (op?, rest))
    (hmem : candidate ∈ rest.indexInStack) : candidate ∈ worklist.indexInStack := by
  unfold pop at h
  dsimp only at h
  split at h
  · grind
  · split at h <;> grind

@[grind →]
private theorem Worklist.mem_pushNew (h : candidate ∈ (worklist.pushNew op).indexInStack) :
    candidate ∈ worklist.indexInStack ∨ candidate = op := by
  unfold pushNew at h
  grind

end PatternRewriter

@[grind]
structure PatternRewriter (OpInfo : Type) [HasOpInfo OpInfo] where
  ctx: WfIRContext OpInfo
  hasDoneAction: Bool
  worklist: PatternRewriter.Worklist
  worklistIn : ∀ op, op ∈ worklist.indexInStack → op.InBounds ctx.raw := by grind
  anchor : List OperationPtr := []
  anchorIn : ∀ op ∈ anchor, op.InBounds ctx.raw := by grind

instance : Inhabited (PatternRewriter OpInfo) :=
  ⟨{ ctx := default, hasDoneAction := false, worklist := .empty,
     worklistIn := by simp [PatternRewriter.Worklist.empty] }⟩

namespace PatternRewriter

private def addUseChainUserInWorklist (rewriter: PatternRewriter OpInfo) (useChain: Option OpOperandPtr) (maxIteration : Nat)
    (huc : useChain.maybe OpOperandPtr.InBounds rewriter.ctx.raw := by grind) : PatternRewriter OpInfo :=
  match maxIteration with
  | maxIteration + 1 =>
    match useChain with
    | some use =>
      let userOp := use.getOwner rewriter.ctx.raw (by grind)
      let nextUse := use.getNextUse rewriter.ctx.raw (by grind)
      let rewriter := {rewriter with worklist := rewriter.worklist.push userOp, worklistIn := by grind}
      rewriter.addUseChainUserInWorklist nextUse maxIteration
    | none => rewriter
  | 0 => rewriter

@[simp, grind =]
private theorem addUseChainUserInWorklist_same_ctx
    {rewriter : PatternRewriter OpInfo}
    {huc : Option.maybe OpOperandPtr.InBounds useChain rewriter.ctx.raw}:
    (addUseChainUserInWorklist rewriter useChain maxIteration huc).ctx = rewriter.ctx := by
  induction maxIteration generalizing rewriter useChain
  · grind [addUseChainUserInWorklist]
  · simp [addUseChainUserInWorklist]; grind

-- TODO: move this somewhere
private theorem ValuePtr.inBounds_getFirstUse {value : ValuePtr} (hv : value.InBounds ctx.raw) :
    (value.getFirstUse ctx.raw hv).maybe OpOperandPtr.InBounds ctx.raw := by
  grind [Option.maybe_def]

private def addUsersInWorklist (rewriter: PatternRewriter OpInfo) (value: ValuePtr)
    (hv : value.InBounds rewriter.ctx.raw) : PatternRewriter OpInfo :=
  let useChain := value.getFirstUse rewriter.ctx.raw (by grind)
  rewriter.addUseChainUserInWorklist useChain 1_000_000_000 (by
    grind [Option.maybe_def, ValuePtr.inBounds_getFirstUse])

@[grind =]
private theorem addUsersInWorklist_same_ctx {rewriter : PatternRewriter OpInfo}
    {value : ValuePtr} {hv : value.InBounds rewriter.ctx.raw} :
    (addUsersInWorklist rewriter value hv).ctx = rewriter.ctx := by
  simp [addUsersInWorklist]


def createOp (rewriter: PatternRewriter OpInfo) (opType: OpInfo)
    (resultTypes: Array TypeAttr) (operands: Array ValuePtr)
    (blockOperands: Array BlockPtr) (regions: Array RegionPtr) (properties: propertiesOf opType)
    (insertionPoint: Option InsertPoint)
    (hoper : ∀ oper, oper ∈ operands → oper.InBounds rewriter.ctx.raw := by grind)
    (hblockOperands : ∀ blockOper, blockOper ∈ blockOperands → blockOper.InBounds rewriter.ctx.raw := by grind)
    (hregions : ∀ region, region ∈ regions → region.InBounds rewriter.ctx.raw := by grind)
    (hins : insertionPoint.maybe InsertPoint.InBounds rewriter.ctx.raw := by grind) : Option ((PatternRewriter OpInfo) × OperationPtr) := do
  rlet (newCtx, op) ← WfRewriter.createOp rewriter.ctx opType resultTypes operands blockOperands regions properties insertionPoint hoper hblockOperands hregions hins
  if insertionPoint.isNone then
    ({ rewriter with ctx := newCtx, worklistIn := by grind, anchorIn := by grind}, op)
  else
    ({ rewriter with ctx := newCtx, hasDoneAction := true , worklist := rewriter.worklist.push op,
                      worklistIn := by grind, anchorIn := by grind}, op)

@[grind →]
theorem createOp_context {rewriter result : PatternRewriter OpInfo}
    {code : OpInfo} {types : Array TypeAttr} {operands : Array ValuePtr}
    {successors : Array BlockPtr} {regions : Array RegionPtr} {properties : propertiesOf code}
    {ip : Option InsertPoint} {hoper : ∀ v ∈ operands, v.InBounds rewriter.ctx.raw}
    {hsuccessors : ∀ b ∈ successors, b.InBounds rewriter.ctx.raw}
    {hregions : ∀ r ∈ regions, r.InBounds rewriter.ctx.raw}
    {hip : ip.maybe InsertPoint.InBounds rewriter.ctx.raw}
    (heq : rewriter.createOp code types operands successors regions properties ip
      hoper hsuccessors hregions hip = some (result, op)) :
    WfRewriter.createOp rewriter.ctx code types operands successors regions properties ip
      hoper hsuccessors hregions hip = some (result.ctx, op) := by
  unfold createOp at heq
  grind

def insertOp (rewriter: PatternRewriter OpInfo) (op: OperationPtr) (ip : InsertPoint)
    (newOpIn: op.InBounds rewriter.ctx.raw := by grind) (insIn : ip.InBounds rewriter.ctx.raw)
    : Option (PatternRewriter OpInfo) := do
  rlet newCtx ← WfRewriter.insertOp rewriter.ctx op ip (by grind) (by grind)
  some { rewriter with
    ctx := newCtx,
    hasDoneAction := true,
    worklist := rewriter.worklist.push op,
    worklistIn := by grind,
    anchorIn := by grind,
  }

/--
Set the properties of an operation in place, and re-enqueue it.
-/
def setProperties {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpInfo Dialect]
    (rewriter: PatternRewriter OpInfo) (op: OperationPtr) (opCode : Dialect)
    (newProps : propertiesOf opCode)
    (opIn : op.InBounds rewriter.ctx.raw := by grind)
    (hprop : op.getOpType rewriter.ctx.raw opIn = opCode := by grind)
    : PatternRewriter OpInfo :=
  { rewriter with
    ctx := WfRewriter.setProperties rewriter.ctx op opCode newProps opIn (by grind),
    hasDoneAction := true,
    worklist := rewriter.worklist.push op,
    worklistIn := by grind,
    anchorIn := by grind,
  }

/-- Walk a certified use chain, ignoring repeated uses by the same owner. -/
private partial def useChainHasAtMostOneUserBesides (ctx : IRContext OpInfo)
    (useChain : Option OpOperandPtr) (exceptOp : OperationPtr)
    (otherUser : Option OperationPtr) (hchain : useChain.maybe OpOperandPtr.InBounds ctx)
    (hctx : ctx.FieldsInBounds) : Bool :=
  match huse : useChain with
  | some use =>
    have hin : use.InBounds ctx := by grind
    let owner := use.getOwner ctx hin
    if owner = exceptOp ∨ otherUser = some owner then
      useChainHasAtMostOneUserBesides ctx (use.getNextUse ctx hin) exceptOp otherUser (by grind) hctx
    else if otherUser.isNone then
      useChainHasAtMostOneUserBesides ctx (use.getNextUse ctx hin) exceptOp (some owner) (by grind) hctx
    else false
  | none => true

def eraseOp (rewriter: PatternRewriter OpInfo) (op: OperationPtr)
    (opRegions : ∀ hop : op.InBounds rewriter.ctx.raw, op.getNumRegions rewriter.ctx.raw hop = 0 := by grind)
    (opUses : ∀ hop : op.InBounds rewriter.ctx.raw, !op.hasUses rewriter.ctx.raw hop := by grind)
    (hOp : op.InBounds rewriter.ctx.raw := by grind)
    : PatternRewriter OpInfo := Id.run do
  let ctx := rewriter.ctx.raw
  -- Ops defining this op's operands may become dead or newly canonicalizable
  -- once the uses from `op` disappear; re-enqueue those with at most one
  -- remaining user, mirroring MLIR's `addOperandsToWorklist`.
  let mut worklist : {w : Worklist // ∀ candidate, candidate ∈ w.indexInStack →
      candidate.InBounds ctx ∧ candidate ≠ op} :=
    ⟨rewriter.worklist.remove op, by grind⟩
  for ⟨operand, hoperand⟩ in (op.getOperands ctx hOp).attach do
    have hoperandIn : operand.InBounds ctx :=
      OperationPtr.getOperands_inBounds (by grind) hOp hoperand
    match hdef : operand.definingOp? with
    | none => pure ()
    | some defOp =>
      if huser : defOp ≠ op ∧ useChainHasAtMostOneUserBesides ctx
          (operand.getFirstUse ctx hoperandIn) op none (by grind) (by grind) then
        have hdefIn : defOp.InBounds ctx := by
          grind [ValuePtr.definingOp?_eq_some_iff]
        worklist := ⟨worklist.val.push defOp, by grind⟩
  return { rewriter with
    ctx := WfRewriter.eraseOp rewriter.ctx op opRegions opUses hOp,
    hasDoneAction := true,
    worklist := worklist.val,
    worklistIn := by grind,
    anchor := rewriter.anchor.filter (· != op),
    anchorIn := by grind
  }

/-- Erase a certified operation when its structural preconditions hold. -/
def tryEraseOp (rewriter: PatternRewriter OpInfo) (op: OperationPtr)
    (hOp : op.InBounds rewriter.ctx.raw := by grind) : Option (PatternRewriter OpInfo) :=
  if opRegions : op.getNumRegions rewriter.ctx.raw hOp = 0 then
    if opUses : !op.hasUses rewriter.ctx.raw hOp then
      some (rewriter.eraseOp op (by grind) (by grind) hOp)
    else none
  else none

/--
Seed the worklist with the operations nested under `op` (not `op` itself), pushing them in
reverse post-order so that they are popped in post-order. (Erasing trivially dead operations
here rather than pushing them -- a trick from InstCombine that allows removal of chains of dead
operations -- is currently disabled.)
-/
private partial def seedNestedReversePostOrder (ctx : WfIRContext OpInfo)
    (worklist : {w : Worklist // ∀ candidate, candidate ∈ w.indexInStack → candidate.InBounds ctx.raw})
    (op : OperationPtr) (hop : op.InBounds ctx.raw) :
    {w : Worklist // ∀ candidate, candidate ∈ w.indexInStack → candidate.InBounds ctx.raw} := Id.run do
  let mut worklist := worklist
  let numRegions := op.getNumRegions ctx.raw hop
  for h : i in 0...numRegions do
    let region := op.getRegion ctx.raw (numRegions - 1 - i) hop (by grind)
    have hregion : region.InBounds ctx.raw := by grind
    let mut blocks : {p : Option BlockPtr // p.maybe BlockPtr.InBounds ctx.raw} :=
      ⟨region.getLastBlock ctx.raw hregion, by grind⟩
    while hblock : blocks.val.isSome do
      let block := blocks.val.get hblock
      have hblockIn : block.InBounds ctx.raw := by grind
      let mut children : {p : Option OperationPtr // p.maybe OperationPtr.InBounds ctx.raw} :=
        ⟨block.getLastOp ctx.raw hblockIn, by grind⟩
      while hchild : children.val.isSome do
        let child := children.val.get hchild
        have hchildIn : child.InBounds ctx.raw := by grind
        let prev := child.getPrevOp ctx.raw hchildIn
        worklist := ⟨worklist.val.pushNew child, by grind⟩
        worklist := seedNestedReversePostOrder ctx worklist child hchildIn
        children := ⟨prev, by grind⟩
      blocks := ⟨block.getPrevBlock ctx.raw hblockIn, by grind⟩
  return worklist

def replaceOp (rewriter: PatternRewriter OpInfo) (oldOp newOp: OperationPtr)
    (opNe : oldOp ≠ newOp := by grind)
    (hpar : ∀ hop : oldOp.InBounds rewriter.ctx.raw, (oldOp.getParent rewriter.ctx.raw hop).isSome = true := by grind)
    (noRegions : ∀ hop : oldOp.InBounds rewriter.ctx.raw, oldOp.getNumRegions rewriter.ctx.raw hop = 0 := by grind)
    (oldIn : oldOp.InBounds rewriter.ctx.raw := by grind)
    (newIn : newOp.InBounds rewriter.ctx.raw := by grind)
    : Option (PatternRewriter OpInfo) := do
  let mut rw : {r : PatternRewriter OpInfo // r.ctx = rewriter.ctx } := ⟨rewriter, by grind⟩
  for h : i in 0...(oldOp.getNumResults rewriter.ctx.raw (by grind)) do
    rw := ⟨rw.val.addUsersInWorklist (oldOp.getResult i) (by grind), by grind⟩
  let rewriter := rw.val
  rlet newCtx ← WfRewriter.replaceOp? rewriter.ctx oldOp newOp (by grind) (by grind) (by grind) (by grind)
  some { rewriter with
    ctx := newCtx,
    hasDoneAction := true,
    worklist := rewriter.worklist.remove oldOp |>.push newOp,
    worklistIn := by grind,
    anchor := rewriter.anchor.filter (· != oldOp),
    anchorIn := by grind,
  }

/-- Replace certified operations when the attachment and result shapes permit it. -/
def tryReplaceOp (rewriter: PatternRewriter OpInfo) (oldOp newOp: OperationPtr)
    (oldIn : oldOp.InBounds rewriter.ctx.raw := by grind)
    (newIn : newOp.InBounds rewriter.ctx.raw := by grind) : Option (PatternRewriter OpInfo) :=
  if hne : oldOp ≠ newOp then
    if hparent : (oldOp.getParent rewriter.ctx.raw oldIn).isSome = true then
      if hregions : oldOp.getNumRegions rewriter.ctx.raw oldIn = 0 then
        rewriter.replaceOp oldOp newOp hne (by grind) (by grind) oldIn newIn
      else none
    else none
  else none

def replaceValue (rewriter: PatternRewriter OpInfo) (oldVal newVal: ValuePtr)
    (neValues : oldVal ≠ newVal := by grind)
    (oldIn: oldVal.InBounds rewriter.ctx.raw := by grind)
    (newIn: newVal.InBounds rewriter.ctx.raw := by grind) : PatternRewriter OpInfo :=
  -- TODO: add users of oldVal to worklist
  let rewriter := rewriter.addUsersInWorklist oldVal (by grind)
  let ctx := WfRewriter.replaceValue rewriter.ctx oldVal newVal
  { rewriter with ctx, hasDoneAction := true, worklistIn := by grind, anchorIn := by grind}

def createBlock (rewriter: PatternRewriter OpInfo)
    (argTypes: Array TypeAttr)
    (insertPoint : Option BlockInsertPoint)
    (insertPointIn : insertPoint.maybe BlockInsertPoint.InBounds rewriter.ctx.raw := by grind)
    : Option (PatternRewriter OpInfo × BlockPtr) := do
  rlet (newCtx, op) ← WfRewriter.createBlock rewriter.ctx argTypes insertPoint (by grind)
  ({ rewriter with ctx := newCtx, hasDoneAction := true, worklistIn := by grind, anchorIn := by grind }, op)

def insertBlock (rewriter: PatternRewriter OpInfo) (block: BlockPtr) (ip : BlockInsertPoint)
    (newBlockIn: block.InBounds rewriter.ctx.raw := by grind)
    (ipIn : ip.InBounds rewriter.ctx.raw := by grind) : Option (PatternRewriter OpInfo) := do
  rlet newCtx ← WfRewriter.insertBlock rewriter.ctx block ip
  some { rewriter with
    ctx := newCtx,
    hasDoneAction := true,
    worklistIn := by grind,
    anchorIn := by grind
  }

end PatternRewriter

/-- A locally constructed value, with erased certificates for it and all retained pointers. -/
@[grind]
structure PatternRewriter.ValueResultOf (oldBounds : GenericPtr → Prop) where
  rewriter : PatternRewriter OpInfo
  value : ValuePtr
  preserves : ∀ ptr : GenericPtr, oldBounds ptr → ptr.InBounds rewriter.ctx.raw := by grind
  valueIn : value.InBounds rewriter.ctx.raw := by grind

abbrev PatternRewriter.ValueResult (initial : PatternRewriter OpInfo) :=
  PatternRewriter.ValueResultOf (OpInfo := OpInfo) (fun ptr => ptr.InBounds initial.ctx.raw)

/-- A locally constructed result list of the requested arity. -/
@[grind]
structure PatternRewriter.ValuesResultOf (oldBounds : GenericPtr → Prop) (arity : Nat) where
  rewriter : PatternRewriter OpInfo
  values : Array ValuePtr
  preserves : ∀ ptr : GenericPtr, oldBounds ptr → ptr.InBounds rewriter.ctx.raw := by grind
  valuesIn : ∀ value ∈ values, value.InBounds rewriter.ctx.raw := by grind
  size : values.size = arity := by grind

abbrev PatternRewriter.ValuesResult (initial : PatternRewriter OpInfo) (arity : Nat) :=
  PatternRewriter.ValuesResultOf (OpInfo := OpInfo) (fun ptr => ptr.InBounds initial.ctx.raw) arity

/-- Construct a single-result operation, carrying certificates instead of inspecting allocation. -/
def PatternRewriter.createValue (rewriter : PatternRewriter OpInfo) (code : OpInfo)
    (type : TypeAttr) (operands : Array ValuePtr) (properties : propertiesOf code)
    (ip : InsertPoint)
    (hoper : ∀ value ∈ operands, value.InBounds rewriter.ctx.raw := by bounds)
    (hip : ip.InBounds rewriter.ctx.raw := by bounds) : Option (PatternRewriter.ValueResult rewriter) := do
  rlet! (rewriter, op) ← rewriter.createOp code #[type] operands #[] #[] properties (some ip)
  return { rewriter, value := op.getResult 0 }

abbrev RewritePattern (OpInfo : Type) [HasOpInfo OpInfo] :=
  (rewriter : PatternRewriter OpInfo) → (op : OperationPtr) →
  (opInBounds : op.InBounds rewriter.ctx.raw) → Option (PatternRewriter OpInfo)

/--
  A local rewrite that can only replace a matched operation with a list of new operations.
  The pattern returns, if successful, a list of new operations to insert and a list of values to
  replace the old results with.
-/
structure LocalRewriteResultOf (oldBounds : GenericPtr → Prop) where
  ctx : WfIRContext OpInfo
  replacements : Option (Array OperationPtr × Array ValuePtr)
  preserves : ∀ ptr : GenericPtr, oldBounds ptr → ptr.InBounds ctx.raw := by grind
  operationsIn : ∀ ops values, replacements = some (ops, values) →
    ∀ op ∈ ops, op.InBounds ctx.raw := by grind
  valuesIn : ∀ ops values, replacements = some (ops, values) →
    ∀ value ∈ values, value.InBounds ctx.raw := by grind

abbrev LocalRewriteResult (oldCtx : WfIRContext OpInfo) :=
  LocalRewriteResultOf (OpInfo := OpInfo) (fun ptr => ptr.InBounds oldCtx.raw)

abbrev LocalRewritePattern (OpInfo : Type) [HasOpInfo OpInfo] :=
  (ctx : WfIRContext OpInfo) → (op : OperationPtr) → (hop : op.InBounds ctx.raw) →
    Option (LocalRewriteResult ctx)

@[inline]
def PatternRewriter.insertOpCertified (rewriter : PatternRewriter OpInfo)
    (op : OperationPtr) (ip : InsertPoint) (hop : op.InBounds rewriter.ctx.raw)
    (hip : ip.InBounds rewriter.ctx.raw) :
    Option {result : PatternRewriter OpInfo // ∀ ptr : GenericPtr,
      ptr.InBounds result.ctx.raw ↔ ptr.InBounds rewriter.ctx.raw} := do
  rlet! result ← rewriter.insertOp op ip hop hip
  return ⟨result, by intro ptr; grind [PatternRewriter.insertOp]⟩

@[grind =]
theorem PatternRewriter.replaceValue_inBounds {rewriter : PatternRewriter OpInfo} {ptr : GenericPtr}
    {oldValue newValue : ValuePtr} {hne : oldValue ≠ newValue}
    {hold : oldValue.InBounds rewriter.ctx.raw} {hnew : newValue.InBounds rewriter.ctx.raw} :
    ptr.InBounds (rewriter.replaceValue oldValue newValue hne hold hnew).ctx.raw ↔
    ptr.InBounds rewriter.ctx.raw := by
  grind [PatternRewriter.replaceValue]

def RewritePattern.fromLocalRewrite (pattern : LocalRewritePattern OpInfo) : RewritePattern OpInfo :=
  fun rewriter op hop => do
    let oldResults := op.getResults rewriter.ctx.raw hop
    let result ← pattern rewriter.ctx op hop
    have hopNew : op.InBounds result.ctx.raw := by
      have h := result.preserves (.operation op) (by simpa using hop)
      simpa using h
    let base : PatternRewriter OpInfo := { rewriter with
      ctx := result.ctx
      hasDoneAction := false
      worklistIn := by
        intro candidate hmem
        have h := result.preserves (.operation candidate) (by
          simpa using rewriter.worklistIn candidate hmem)
        simpa using h
      anchorIn := by
        intro candidate heq
        have h := result.preserves (.operation candidate) (by
          simpa using rewriter.anchorIn candidate heq)
        simpa using h }
    match hresult : result.replacements with
    | none => return base
    | some (newOps, newRes) =>
      if hsize : newRes.size = op.getNumResults result.ctx.raw hopNew then
        guard (∀ value ∈ newRes, value ∉ oldResults)
        let mut rw : {r : PatternRewriter OpInfo // ∀ ptr : GenericPtr,
          ptr.InBounds r.ctx.raw ↔ ptr.InBounds result.ctx.raw} := ⟨base, by grind⟩
        for ⟨newOp, hmem⟩ in newOps.attach do
          have hnew := result.operationsIn newOps newRes hresult newOp hmem
          have hnew' : newOp.InBounds rw.val.ctx.raw := by
            have h := (rw.property (.operation newOp)).mpr (by simpa using hnew)
            simpa using h
          have hip : (InsertPoint.before op).InBounds rw.val.ctx.raw := by
            have h := (rw.property (.operation op)).mpr (by simpa using hopNew)
            grind
          let inserted ← rw.val.insertOpCertified newOp (.before op) hnew' hip
          rw := ⟨inserted.val, fun ptr => (inserted.property ptr).trans (rw.property ptr)⟩
        for hi : i in 0...newRes.size do
          let value := newRes[i]
          have hvalue := result.valuesIn newOps newRes hresult value (Array.getElem_mem (by grind))
          have hvalue' : value.InBounds rw.val.ctx.raw := by
            have h := (rw.property (.value value)).mpr (by simpa using hvalue)
            simpa using h
          have hold : (ValuePtr.opResult (op.getResult i)).InBounds result.ctx.raw := by grind
          have hold' : (ValuePtr.opResult (op.getResult i)).InBounds rw.val.ctx.raw := by
            have h := (rw.property (.value (.opResult (op.getResult i)))).mpr (by simpa using hold)
            simpa using h
          if hne : (op.getResult i : ValuePtr) ≠ value then
            rw := ⟨rw.val.replaceValue (op.getResult i) value hne hold' hvalue', by
              intro ptr
              exact (PatternRewriter.replaceValue_inBounds (ptr := ptr)).trans (rw.property ptr)⟩
          else failure
        have hop' : op.InBounds rw.val.ctx.raw := by
          have h := (rw.property (.operation op)).mpr (by simpa using hopNew)
          simpa using h
        rw.val.tryEraseOp op hop'
      else failure

/-- Replace pairs of certified values, retaining the bounds of all other local references. -/
def PatternRewriter.replaceValues (rewriter : PatternRewriter OpInfo)
    (oldValues newValues : Array ValuePtr)
    (hold : ∀ value ∈ oldValues, value.InBounds rewriter.ctx.raw)
    (hnew : ∀ value ∈ newValues, value.InBounds rewriter.ctx.raw) :
    Option {result : PatternRewriter OpInfo // ∀ ptr : GenericPtr,
      ptr.InBounds result.ctx.raw ↔ ptr.InBounds rewriter.ctx.raw} := do
  let mut state : {result : PatternRewriter OpInfo // ∀ ptr : GenericPtr,
      ptr.InBounds result.ctx.raw ↔ ptr.InBounds rewriter.ctx.raw} := ⟨rewriter, by grind⟩
  for ⟨(oldValue, newValue), hmem⟩ in (oldValues.zip newValues).attach do
    have holdBase : oldValue.InBounds rewriter.ctx.raw := by
      exact hold oldValue (Array.of_mem_zip hmem).1
    have hnewBase : newValue.InBounds rewriter.ctx.raw := by
      exact hnew newValue (Array.of_mem_zip hmem).2
    have hold' : oldValue.InBounds state.val.ctx.raw := by
      have h := (state.property (.value oldValue)).mpr (by simpa using holdBase)
      simpa using h
    have hnew' : newValue.InBounds state.val.ctx.raw := by
      have h := (state.property (.value newValue)).mpr (by simpa using hnewBase)
      simpa using h
    if hne : oldValue ≠ newValue then
      state := ⟨state.val.replaceValue oldValue newValue hne hold' hnew', fun ptr =>
        (PatternRewriter.replaceValue_inBounds (ptr := ptr)).trans (state.property ptr)⟩
    else failure
  return state

/-- Replace certified results and erase their operation, rejecting incompatible shapes. -/
def PatternRewriter.replaceOpWithValues (rewriter : PatternRewriter OpInfo) (op : OperationPtr)
    (values : Array ValuePtr) (hop : op.InBounds rewriter.ctx.raw := by grind)
    (hvalues : ∀ value ∈ values, value.InBounds rewriter.ctx.raw := by grind) :
    Option (PatternRewriter OpInfo) := do
  if values.size = op.getNumResults rewriter.ctx.raw hop then
    let replaced ← rewriter.replaceValues (op.getResults rewriter.ctx.raw hop) values
      (by grind) hvalues
    have hop' : op.InBounds replaced.val.ctx.raw := by
      have h := (replaced.property (.operation op)).mpr (by simpa using hop)
      simpa using h
    replaced.val.tryEraseOp op hop'
  else failure

/--
  Greedy pattern application: transforms a list of patterns into a single pattern that applies
  them repeatedly in order.
-/
def RewritePattern.GreedyRewritePattern (patterns : Array (RewritePattern OpInfo)) : RewritePattern OpInfo :=
  fun rewriter op hop => do
    let previousAction := rewriter.hasDoneAction
    let candidate := { rewriter with
      hasDoneAction := false, anchor := op :: rewriter.anchor, anchorIn := by grind }
    let mut state := candidate
    for pattern in patterns do
      if hretained : op ∈ state.anchor then
        state ← pattern state op (state.anchorIn op hretained)
        if state.hasDoneAction then
          state := { state with anchor := state.anchor.erase op, anchorIn := by grind }
          return state
      else failure
    if hretained : op ∈ state.anchor then
      return { state with
        hasDoneAction := previousAction,
        anchor := state.anchor.erase op, anchorIn := by grind }
    else failure

/-- Pop and process one operation. Either delete the operation if it is trivially dead, or
apply the given pattern to it. -/
def RewritePattern.worklistStep (pattern : RewritePattern OpInfo)
    (rewriter : PatternRewriter OpInfo) : Option (PatternRewriter OpInfo) := do
  match hpop : rewriter.worklist.pop with
  | (none, _) => failure
  | (some op, newWorklist) =>
    have hin : op.InBounds rewriter.ctx.raw :=
      rewriter.worklistIn op (PatternRewriter.Worklist.pop_mem hpop)
    let rewriter := { rewriter with worklist := newWorklist, worklistIn := by grind }
    if hdead : op.isTriviallyDead rewriter.ctx.raw ∧ (op.getEffects rewriter.ctx.raw).allocates = false then
      return rewriter.eraseOp op (by grind) (by grind) hin
    else
      pattern rewriter op hin

/-- Process the current worklist. -/
def RewritePattern.runWorklist (pattern : RewritePattern OpInfo)
    (rewriter : PatternRewriter OpInfo) : Option (PatternRewriter OpInfo) := do
  if rewriter.worklist.isEmpty then return rewriter
  let next ← pattern.worklistStep rewriter
  pattern.runWorklist next
partial_fixpoint

/-- Apply the given rewrite pattern to all operations nested under `root` (possibly multiple times).
Return the new context, and a boolean indicating whether any changes were made. If any pattern
failed, return none. -/
private def RewritePattern.applyOnceInContext
    (pattern : RewritePattern OpInfo) (state : PatternRewriter OpInfo) (root : OperationPtr)
    (hroot : root.InBounds state.ctx.raw) : Option (PatternRewriter OpInfo) := do
  let worklist := PatternRewriter.seedNestedReversePostOrder state.ctx ⟨.empty, by
    simp [PatternRewriter.Worklist.empty]⟩ root hroot
  let rewriter : PatternRewriter OpInfo := { state with
    hasDoneAction := false, worklist := worklist.val, worklistIn := worklist.property }
  pattern.runWorklist rewriter

/--
Apply the given rewrite pattern to the operations nested under `root`, visiting them in
post-order. Rounds are repeated until one makes no change, or until `maxRounds` rounds have run.
-/
def RewritePattern.applyInContext (pattern: RewritePattern OpInfo)
    (ctx: WfIRContext OpInfo) (root : OperationPtr) (maxRounds : Nat := 10)
    (hroot : root.InBounds ctx.raw := by grind) :
    Option {ctx' : WfIRContext OpInfo // root.InBounds ctx'.raw} := do
  let mut state : PatternRewriter OpInfo := {
    ctx, hasDoneAction := false, worklist := .empty,
    worklistIn := by simp [PatternRewriter.Worklist.empty],
    anchor := [root], anchorIn := by grind }
  for _ in 0...maxRounds do
    if hanchor : root ∈ (state : PatternRewriter OpInfo).anchor then
      let next ← pattern.applyOnceInContext state root (state.anchorIn root hanchor)
      state := next
      if !state.hasDoneAction then break
    else break
  if hanchor : root ∈ (state : PatternRewriter OpInfo).anchor then
    return ⟨state.ctx, state.anchorIn root hanchor⟩
  else failure

/--
The function-like operations nested under `op`, in program order. The search does not enter
functions, since rewriting a function also covers anything nested in it.
-/
partial def collectNestedFunctions (ctx : WfIRContext OpInfo) (op : OperationPtr)
    (hop : op.InBounds ctx.raw)
    (acc : {ops : Array OperationPtr // ∀ candidate ∈ ops, candidate.InBounds ctx.raw} := ⟨#[], by grind⟩) :
    {ops : Array OperationPtr // ∀ candidate ∈ ops, candidate.InBounds ctx.raw} := Id.run do
  let mut acc := acc
  for hi : i in 0...(op.getNumRegions ctx.raw hop) do
    let region := op.getRegion ctx.raw i hop (by grind)
    have hregion : region.InBounds ctx.raw := by grind
    let mut blocks : {p : Option BlockPtr // p.maybe BlockPtr.InBounds ctx.raw} :=
      ⟨region.getFirstBlock ctx.raw hregion, by grind⟩
    while hb : blocks.val.isSome do
      let block := blocks.val.get hb
      have hblock : block.InBounds ctx.raw := by grind
      let mut children : {p : Option OperationPtr // p.maybe OperationPtr.InBounds ctx.raw} :=
        ⟨block.getFirstOp ctx.raw hblock, by grind⟩
      while hc : children.val.isSome do
        let child := children.val.get hc
        have hchild : child.InBounds ctx.raw := by grind
        acc := if child.isFunctionLike ctx.raw then ⟨acc.val.push child, by grind⟩
          else collectNestedFunctions ctx child hchild acc
        children := ⟨child.getNextOp ctx.raw hchild, by grind⟩
      blocks := ⟨block.getNextBlock ctx.raw hblock, by grind⟩
  return acc

/--
Apply the given rewrite pattern to the body of each function nested under `root`, leaving
everything outside of functions alone. Code generation passes use this to lower functions but
not global initializers, which stay LLVM operations until they are printed, much as LLVM's
machine function passes never see the initializers that `AsmPrinter` emits.
-/
def RewritePattern.applyToFunctions (pattern: RewritePattern OpInfo)
    (ctx: WfIRContext OpInfo) (root : OperationPtr) (maxRounds : Nat := 10)
    (hroot : root.InBounds ctx.raw := by grind) :
    Option {ctx' : WfIRContext OpInfo // root.InBounds ctx'.raw} := do
  let functions := collectNestedFunctions ctx root hroot
  let mut state : PatternRewriter OpInfo := {
    ctx, hasDoneAction := false, worklist := .empty,
    worklistIn := by simp [PatternRewriter.Worklist.empty],
    anchor := root :: functions.val.toList, anchorIn := by grind [functions.property] }
  for func in functions.val do
    for _ in 0...maxRounds do
      if hanchor : func ∈ (state : PatternRewriter OpInfo).anchor then
        let next ← pattern.applyOnceInContext state func (state.anchorIn func hanchor)
        state := next
        if !state.hasDoneAction then break
      else break
  if hanchor : root ∈ (state : PatternRewriter OpInfo).anchor then
    return ⟨state.ctx, state.anchorIn root hanchor⟩
  else failure
