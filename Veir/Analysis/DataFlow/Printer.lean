module

public import Veir.Analysis.DataFlow.SparseFact

public section

namespace Veir

namespace DataFlowPrinter

/-- Build a value printer for a sparse abstract domain. -/
def sparse (name : String) (kind : FactKind) [SparseFactSpec kind Domain]
    [Bot Domain] [ToString Domain]
    (shouldPrint : (value : ValuePtr) → (ctx : WfIRContext OpCode) → value.InBounds ctx.raw → Bool :=
      fun _ _ _ => true) : DataFlowPrinter :=
  { name
    format? := fun anchor dfCtx irCtx hin =>
      match hkind : anchor with
      | .ValuePtr value =>
        have hv : value.InBounds irCtx.raw := by simpa [hkind, LatticeAnchor.InBounds] using hin
        if shouldPrint value irCtx hv then
          some (toString (SparseFact.getElement kind value dfCtx))
        else none
      | _ => none }

end DataFlowPrinter

variable {bounds : LatticeAnchor → Prop}

private def printDataFlowAnchor (label : String) (anchor : LatticeAnchor)
    (analyses : Array DataFlowAnalysis) (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (hin : anchor.InBounds irCtx.raw) : IO Unit := do
  for analysis in analyses do
    let some printer := analysis.printer? | continue
    if let some value := printer.format? anchor dfCtx irCtx hin then
      IO.println s!"// dataflow.{printer.name} {label} = {value}"

/-- Print fact anchors in original IR order, retaining their traversal certificates. -/
partial def printDataFlowFacts (op : OperationPtr) (analyses : Array DataFlowAnalysis)
    (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (hop : op.InBounds irCtx.raw := by grind) : IO Unit := do
  let opName := String.fromUTF8! (IsOpCode.name (op.getOpType irCtx.raw hop))
  for (value, i) in (op.getResults irCtx.raw hop).attach.zipIdx do
    have hv := OperationPtr.getResults_mem_inBounds hop value.val value.property
    printDataFlowAnchor s!"{opName} result {i}" (.ValuePtr value.val) analyses dfCtx irCtx hv
  if (op.getParent irCtx.raw hop).isSome then
    for hi : i in [0:op.getNumSuccessors irCtx.raw hop] do
      printDataFlowAnchor s!"{opName} successor {i}" (.CFGEdge { terminator := op, successorIndex := i })
        analyses dfCtx irCtx ⟨hop, hi.2.1⟩
  for region in (op.getRegions irCtx.raw hop).attach do
    have hr := OperationPtr.getRegions_inBounds irCtx.wellFormed.inBounds hop region.property
    let mut nextBlock : {ptr : Option BlockPtr // ptr.maybe BlockPtr.InBounds irCtx.raw} :=
      ⟨region.val.getFirstBlock irCtx.raw hr, by grind⟩
    while hb : nextBlock.val.isSome do
      let block := nextBlock.val.get hb
      have hblock : block.InBounds irCtx.raw := by grind
      printDataFlowAnchor "block" (.BlockPtr block) analyses dfCtx irCtx hblock
      let entry := InsertPoint.atStart block irCtx.raw hblock
      printDataFlowAnchor "block entry" (.InsertPoint entry) analyses dfCtx irCtx (by grind)
      for (argument, i) in (block.argumentPtrs irCtx.raw hblock).zipIdx do
        printDataFlowAnchor s!"block argument {i}" (.ValuePtr argument.val)
          analyses dfCtx irCtx argument.property
      let mut nextOp : {ptr : Option OperationPtr // ptr.maybe OperationPtr.InBounds irCtx.raw} :=
        ⟨block.getFirstOp irCtx.raw hblock, by grind⟩
      while ho : nextOp.val.isSome do
        let nested := nextOp.val.get ho
        have hnested : nested.InBounds irCtx.raw := by grind
        printDataFlowFacts nested analyses dfCtx irCtx hnested
        nextOp := ⟨nested.getNextOp irCtx.raw hnested, by grind⟩
      nextBlock := ⟨block.getNextBlock irCtx.raw hblock, by grind⟩

end Veir
