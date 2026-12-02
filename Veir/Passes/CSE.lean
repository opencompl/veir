module

public import Veir.Rewriter.OperationScope

public import Veir.Pass
import Veir.Rewriter.WfRewriter
import Veir.IR.Dominance

import Veir.Interfaces.RegionIsolationInterfaces
import Veir.Interfaces.SideEffectInterfaces

/-!
  # A simple common subexpression elimination pass:

  This pass implements a small, conservative CSE:
  * it reasons across basic blocks, using dominance;
  * it only considers memory-independent operations with no successors,
    regions, or extra attributes;
  * distinct UB flags are treated as distinct instructions;
  * it canonicalizes binary commutative operations and integer comparisons;
  * it does not use a worklist or iterate to fixpoint, so it may leave
    work undone when it finishes.
-/

namespace Veir
namespace CSE

/-- Here we package up an opcode with its UB flags; we don't want to
    mix up, e.g., "add" and "add nsw". -/
abbrev Kind := OpKind OpCode

/-- This is the basis for CSE: if two instructions have the same Key,
    then they compute the same ordered sequence of result values. If A
    and B have the same Key and A dominates B, then we can remove B and
    switch every result's uses to the corresponding result of A.
    Proving this will be the crux of the eventual correctness proof for
    this pass.

    `scope` is the nearest possibly isolated region enclosing the
    operation, including regions of unregistered operations. Rewiring
    B's uses to A's results could introduce an illegal capture across
    such a boundary, so the Key keeps their expressions separate. -/
structure Key where
  kind : Kind
  resultTypes : Array TypeAttr
  operands : Array ValuePtr
  scope : Option RegionPtr
deriving DecidableEq, BEq, Hashable

def makeKey
    (ctx : IRContext OpCode) (op : OperationPtr) (kind : Kind)
    (operands : Array ValuePtr) (hop : op.InBounds ctx := by grind)
    (hctx : ctx.FieldsInBounds := by grind) :
    Key :=
  {
    kind
    resultTypes := op.getResultTypes ctx
    operands
    scope := do
      let parent ← op.getParentRegion ctx hop hctx
      let region ← parent.val.nearestPossiblyIsolatedScope? ctx parent.property hctx
      return region.val
  }

/-- Because ValuePtr is a sum type where the numeric IDs assigned to
    an opResult and a blockArgument might overlap, we add a separate
    tag to discriminate them reliably for purposes of computing a
    total order -/
def valueSortKey (value : ValuePtr) : Nat × Nat × Nat :=
  match value with
  | .opResult result => (0, result.op.id, result.index)
  | .blockArgument arg => (1, arg.block.id, arg.index)

/-- Given two ValuePtrs (that are operands to a commutative binop),
    return them in a canonical order so that we can CSE the binop
    regardless of the order in which its operands happen to be
    specified -/
def binaryOperandsCanonicalOrder (lhs rhs : ValuePtr) : ValuePtr × ValuePtr :=
  let (lhsTag, lhsID, lhsIndex) := valueSortKey lhs
  let (rhsTag, rhsID, rhsIndex) := valueSortKey rhs
  if lhsTag < rhsTag ||
      (lhsTag = rhsTag && (lhsID < rhsID || (lhsID = rhsID && lhsIndex ≤ rhsIndex))) then
    (lhs, rhs)
  else
    (rhs, lhs)

def commutativeBinopKey (ctx : IRContext OpCode) (op : OperationPtr)
    (kind : Kind) (hop : op.InBounds ctx := by grind)
    (hcount : 2 ≤ op.getNumOperands ctx hop := by grind)
    (hctx : ctx.FieldsInBounds := by grind) : Key :=
  let lhs := op.getOperand ctx 0
  let rhs := op.getOperand ctx 1
  let (lhs, rhs) := binaryOperandsCanonicalOrder lhs rhs
  makeKey ctx op kind #[lhs, rhs]

def ordinaryKey
    (ctx : IRContext OpCode) (op : OperationPtr) (kind : Kind)
    (hop : op.InBounds ctx := by grind) (hctx : ctx.FieldsInBounds := by grind) :
    Key :=
  makeKey ctx op kind (op.getOperands ctx)

/-- Compute the Key for an integer comparison (`llvm.icmp` or
    `arith.cmpi`), canonicalizing equivalent predicate/operand pairs.
    So, for example, `sgt x y` becomes `slt y x`. `mkKind` packages a
    predicate back up with the comparison's own opcode, so comparisons
    from different dialects never share a Key. -/
def icmpKey
    (ctx : IRContext OpCode) (op : OperationPtr)
    (mkKind : IcmpProperties → Kind) (props : IcmpProperties)
    (hop : op.InBounds ctx := by grind)
    (hcount : 2 ≤ op.getNumOperands ctx hop := by grind)
    (hctx : ctx.FieldsInBounds := by grind) : Key :=
  let kind : Kind := mkKind props
  let lhs := op.getOperand ctx 0
  let rhs := op.getOperand ctx 1
  let swappedKey (pred : Data.LLVM.IntPred) : Key :=
    makeKey ctx op (mkKind { props with predicate := pred }) #[rhs, lhs]
  match props.predicate with
  | .eq | .ne => commutativeBinopKey ctx op kind
  | .slt | .sle | .ult | .ule => ordinaryKey ctx op kind
  | .sgt => swappedKey .slt
  | .sge => swappedKey .sle
  | .ugt => swappedKey .ult
  | .uge => swappedKey .ule

/-- Return `op`'s key when it is eligible for CSE, otherwise return `none`. -/
def key? (ctx : IRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx := by grind) (hctx : ctx.FieldsInBounds := by grind) : Option Key := do
  guard (op.isMemoryIndependent ctx)
  guard (op.getNumSuccessors ctx = 0)
  guard ((op.getAttributes ctx).entries.size = 0)
  guard (op.getNumResults ctx > 0)
  let opType := op.getOpType ctx
  let properties := op.getProperties ctx opType
  let kind : Kind := ⟨opType, properties⟩
  match hcode : opType with
  | .llvm .icmp =>
      if hcount : 2 ≤ op.getNumOperands ctx hop then
        return icmpKey ctx op (fun props => ⟨.llvm .icmp, props⟩)
          (op.getProperties ctx (OpCode.llvm .icmp))
      else none
  | .arith .cmpi =>
      if hcount : 2 ≤ op.getNumOperands ctx hop then
        return icmpKey ctx op (fun props => ⟨.arith .cmpi, props⟩)
          (op.getProperties ctx (OpCode.arith .cmpi))
      else none
  | _ =>
      if hbinary : opType.isCommutative && op.getNumOperands ctx = 2 then
        return commutativeBinopKey ctx op kind
      else
        return ordinaryKey ctx op kind

/-- Perform CSE: walk operations in dominance-friendly order, building
    up a single map of available values. Each key may have multiple
    candidates because the first equivalent operation we encounter may
    not dominate later equivalent operations in a different CFG
    branch. For any operation whose value is already available *and
    dominates it*, replace it with the earlier one. Candidates never
    cross a potentially isolated boundary, because the Key records the
    enclosing possibly isolated scope. -/
def run (ctx : WfIRContext OpCode) (top : OperationPtr) (htop : top.InBounds ctx.raw) :
    Except String {ctx' : WfIRContext OpCode // top.InBounds ctx'.raw} := do
  let dfCtx := Veir.DominanceAnalysis (bounds := fun anchor => anchor.InBounds ctx.raw)
    top .empty ctx htop (fun _ hb => hb)
  let positions := (top.opsInDominanceOrder dfCtx ctx).zipIdx.foldl
    (fun (positions : Std.HashMap OperationPtr Nat) (op, index) => positions.insert op.val index) {}
  let scheduled := ctx.raw.operationPtrs.filterMap fun op =>
    positions[op.val]?.map fun index => (index, op)
  let ordered := (scheduled.qsort (fun a b => a.1 < b.1)).map (·.2)
  let (scope, _) ← OperationScope.traverse ctx (operations := ordered)
      (Std.HashMap.emptyWithCapacity : Std.HashMap Key (Array {op : OperationPtr // op.InBounds ctx.raw}))
      fun scope op hinitial hop available => do
    let some key := key? scope.ctx.raw op | return (scope, available)
    let candidates := available.getD key #[]
    let earlier := candidates.find? fun candidate =>
      if hnot : candidate.val ∉ scope.deleted then
        let hc := scope.survives candidate.val candidate.property hnot
        candidate.val != op && candidate.val.properlyDominates op dfCtx scope.ctx
          (hdom := hc) (hop := hop)
      else false
    match hearlier : earlier with
    | some candidate =>
      have hpred := Array.find?_some hearlier
      have hnot : candidate.val ∉ scope.deleted := by grind
      have hc := scope.survives candidate.val candidate.property hnot
      let next ← scope.replaceOp op candidate.val hop hc
      return (next, available)
    | none => return (scope, available.insert key (candidates.push ⟨op, hinitial⟩))
  scope.finish top htop

def CSEPass.impl (ctx : WfIRContext OpCode) (op : OperationPtr) (hop : op.InBounds ctx.raw) :
    ExceptT String IO {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := do
  match CSE.run ctx op hop with
  | .ok result => pure result
  | .error message => throw message

end CSE

public def CSEPass : Pass OpCode :=
  { name := "cse"
    description := "Eliminate common memory-independent SSA expressions."
    run := fun _ => CSE.CSEPass.impl }

end Veir
