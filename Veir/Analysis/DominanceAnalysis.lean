module

public import Veir.Analysis.DataFlowFramework
import Veir.Analysis.DominatorForest

public section

namespace Veir

open Std (HashMap HashSet)

variable {bounds : LatticeAnchor → Prop}

namespace BlockPtr

/-- Look up a cached dominator fact. -/
def getDominatorFact? [FactSpec .dominator] (block : BlockPtr) (dfCtx : DataFlowContext bounds) :
    Option DominatorFact := dfCtx.getFact? .dominator (.BlockPtr block)

def getIDom? [FactSpec .dominator] (block : BlockPtr) (dfCtx : DataFlowContext bounds) : Option BlockPtr :=
  block.getDominatorFact? dfCtx >>= (·.iDom)

def isReachable [FactSpec .dominator] (block : BlockPtr) (dfCtx : DataFlowContext bounds) : Bool :=
  (block.getIDom? dfCtx).isSome

end BlockPtr

namespace DominatorFact

def mkDefault : DominatorFact := { payload := {} }

def propagate {bounds : LatticeAnchor → Prop} (fact : DominatorFact) (anchor : LatticeAnchor)
    (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (_hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw) (_hanchor : bounds anchor)
    (hdeps : Fact.DependentsIn (fun point => bounds (.InsertPoint point)) fact) : DataFlowContext bounds :=
  { dfCtx with workList := fact.enqueueDependents dfCtx.workList hdeps }

instance : FactSpec .dominator where
  mkDefault := mkDefault
  propagate := propagate

end DominatorFact

namespace DominanceAnalysis

/-- Reachable blocks in CFG postorder, with certificates from the traversed links. -/
private def collectPostOrder (region : RegionPtr) (irCtx : WfIRContext OpCode)
    (hregion : region.InBounds irCtx.raw) :
    Array {block : BlockPtr // block.InBounds irCtx.raw} := Id.run do
  let mut postOrder := #[]
  rlet some entry := region.getFirstBlock irCtx.raw hregion | return postOrder
  have hentry : entry.InBounds irCtx.raw := by grind
  let mut stack : Array ({block : BlockPtr // block.InBounds irCtx.raw} × Bool) :=
    #[(⟨entry, hentry⟩, false)]
  let mut seen : HashSet BlockPtr := ∅
  while hstack : 0 < stack.size do
    let (block, visited) := stack[stack.size - 1]'(by omega)
    stack := stack.pop
    if visited then
      postOrder := postOrder.push block
    else if seen.contains block.val then
      continue
    else
      seen := seen.insert block.val
      stack := stack.push (block, true)
      match hlast : block.val.getLastOp irCtx.raw block.property with
      | none => pure ()
      | some terminator =>
        have ht : terminator.InBounds irCtx.raw := by grind
        for successor in (terminator.getSuccessors irCtx.raw ht).attach do
          if !seen.contains successor.val then
            have hs := OperationPtr.getSuccessors_inBounds irCtx.wellFormed.inBounds ht successor.property
            stack := stack.push (⟨successor.val, hs⟩, false)
  return postOrder

/-- Every predecessor cache entry is a proved dense index into reverse postorder. -/
private def collectPredecessors (irCtx : WfIRContext OpCode)
    (reversePostOrder : Array {block : BlockPtr // block.InBounds irCtx.raw}) :
    Vector (Array (Fin reversePostOrder.size)) reversePostOrder.size := Id.run do
  let mut blockIndex : HashMap BlockPtr (Fin reversePostOrder.size) := {}
  for hi : i in [0:reversePostOrder.size] do
    blockIndex := blockIndex.insert (reversePostOrder[i]).val ⟨i, hi.2.1⟩
  return Vector.ofFn fun i => Id.run do
    let block := reversePostOrder[i.val]
    let mut blockPreds := #[]
    let mut next : {ptr : Option BlockOperandPtr // ptr.maybe BlockOperandPtr.InBounds irCtx.raw} :=
      ⟨block.val.getFirstUse irCtx.raw block.property, by grind⟩
    while hn : next.val.isSome do
      let predUse := next.val.get hn
      have hp : predUse.InBounds irCtx.raw := by grind
      next := ⟨predUse.getNextUse irCtx.raw hp, by grind⟩
      let predOp := predUse.op
      have hpred : predOp.InBounds irCtx.raw := by grind
      let some predBlock := predOp.getParent irCtx.raw hpred | continue
      if let some index := blockIndex.get? predBlock then
        blockPreds := blockPreds.push index
    return blockPreds

/-- CHK fixpoint using an erased parent-closure invariant instead of unchecked indices. -/
private def fixpoint (n : Nat) (hn : 0 < n) (preds : Vector (Array (Fin n)) n) : DominatorForest n := Id.run do
  let mut forest := DominatorForest.start n hn
  let mut changed := true
  while changed do
    changed := false
    for hnode : blockIndex in [1:n] do
      let node : Fin n := ⟨blockIndex, hnode.2.1⟩
      let previous := forest
      let mut newIDom : Option previous.Known := none
      for pred in preds[node.val] do
        let some known := previous.initialized? pred | continue
        newIDom := match newIDom with
          | none => some known
          | some iDom => some (previous.intersect known iDom)
      let some parent := newIDom | continue
      if previous.parents[node.val] != parent.val.val then
        forest := previous.set node parent
        changed := true
  return forest

/-- Solve one region, publishing only initialized dense parent entries. -/
private def computeRegionDominance (region : RegionPtr) (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode) (hregion : region.InBounds irCtx.raw)
    (hblocks : ∀ block, block.InBounds irCtx.raw → bounds (.BlockPtr block)) :
    DataFlowContext bounds := Id.run do
  let reversePostOrder := (collectPostOrder region irCtx hregion).reverse
  if hn : 0 < reversePostOrder.size then
    let preds := collectPredecessors irCtx reversePostOrder
    let forest := fixpoint reversePostOrder.size hn preds
    let mut dfCtx := dfCtx
    for hi : index in [0:reversePostOrder.size] do
      let block := reversePostOrder[index]
      let parent := forest.parents[index]
      if hparent : parent < reversePostOrder.size then
        let iDom := reversePostOrder[parent]
        dfCtx := dfCtx.modifyFact .dominator (.BlockPtr block.val) (fun fact =>
          (fact.setIDom iDom.val).setNextInReversePostOrder ((reversePostOrder[index + 1]?).map (·.val)))
          (hblocks block.val block.property)
    return dfCtx
  else return dfCtx

end DominanceAnalysis

/-- Compute cached dominance for the original operation tree rooted at a certified operation. -/
def DominanceAnalysis (top : OperationPtr) (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (htop : top.InBounds irCtx.raw := by grind)
    (hblocks : ∀ block, block.InBounds irCtx.raw → bounds (.BlockPtr block) := by grind) :
    DataFlowContext bounds := Id.run do
  let mut dfCtx := dfCtx
  let mut worklist : Array {op : OperationPtr // op.InBounds irCtx.raw} := #[⟨top, htop⟩]
  for _ in [:irCtx.raw.operations.size] do
    let some op := worklist.back? | break
    worklist := worklist.pop
    for region in (op.val.getRegions irCtx.raw op.property).attach do
      have hr := OperationPtr.getRegions_inBounds irCtx.wellFormed.inBounds op.property region.property
      dfCtx := DominanceAnalysis.computeRegionDominance region.val dfCtx irCtx hr hblocks
      let mut nextBlock : {ptr : Option BlockPtr // ptr.maybe BlockPtr.InBounds irCtx.raw} :=
        ⟨region.val.getFirstBlock irCtx.raw hr, by grind⟩
      while hb : nextBlock.val.isSome do
        let block := nextBlock.val.get hb
        have hblock : block.InBounds irCtx.raw := by grind
        let mut nextOp : {ptr : Option OperationPtr // ptr.maybe OperationPtr.InBounds irCtx.raw} :=
          ⟨block.getFirstOp irCtx.raw hblock, by grind⟩
        while ho : nextOp.val.isSome do
          let nested := nextOp.val.get ho
          have hnested : nested.InBounds irCtx.raw := by grind
          worklist := worklist.push ⟨nested, hnested⟩
          nextOp := ⟨nested.getNextOp irCtx.raw hnested, by grind⟩
        nextBlock := ⟨block.getNextBlock irCtx.raw hblock, by grind⟩
  return dfCtx

end Veir
