import Veir.Analysis.DataFlow.DeadCodeAnalysis
import Veir.Analysis.DataFlow.SparseFact
import Veir.Analysis.DataFlow.SparseConstantPropagationAnalysis
import Veir.Input

open Std (HashMap)
open Veir
open Veir.Input

variable {bounds : LatticeAnchor → Prop}

/--
Human readable mismatches collected by a dataflow test.
-/
abbrev MismatchReport := Array String

/--
Render a mismatch report in the format expected by the `#guard_msgs` tests below.
-/
def renderReport (report : MismatchReport) : String :=
  if report.isEmpty then
    "ok"
  else
    "mismatches:\n" ++ String.intercalate "\n" report.toList

/--
Recover textual block labels such as `^bb0` from an MLIR snippet string.
-/
def blockLabelsFromMlir (mlir : String) : Array String := Id.run do
  let mut names := #[]
  for line in mlir.splitOn "\n" do
    let trimmed := (line.trimAsciiStart).toString
    if trimmed.startsWith "^" then
      let name := ((trimmed.drop 1).takeWhile fun c => c ≠ ':' && c ≠ '(').toString
      names := names.push name
  names

/--
Extract one textual SSA name from a definition fragment such as `%x : i32` or `%x`.
-/
def parseSsaName? (fragment : String) : Option String :=
  let trimmed := (fragment.trimAsciiStart).toString
  if trimmed.startsWith "%" then
    let name := ((trimmed.drop 1).takeWhile fun c => c ≠ ':' && c ≠ ' ' && c ≠ '\t').toString
    if name.isEmpty then none else some name
  else
    none

/--
Recover textual SSA names from block arguments and operation result definitions.
-/
def ssaNamesFromMlir (mlir : String) : Array String := Id.run do
  let mut names := #[]
  for line in mlir.splitOn "\n" do
    let trimmed := (line.trimAsciiStart).toString
    if trimmed.startsWith "^" then
      let args := (((trimmed.splitOn "(").drop 1 |>.headD "").takeWhile fun c => c ≠ ')').toString
      for arg in args.splitOn "," do
        if let some name := parseSsaName? arg then
          names := names.push name
    else if trimmed.startsWith "%" then
      let lhs := (trimmed.splitOn "=").headD ""
      for result in lhs.splitOn "," do
        if let some name := parseSsaName? result then
          names := names.push name
  names

/--
Collect all blocks reachable by recursively traversing nested regions in source order.
-/
partial def collectBlocksInSourceOrder
    (op : OperationPtr)
    (irCtx : WfIRContext OpCode)
    (acc : Array {block : BlockPtr // block.InBounds irCtx.raw} := #[])
    (hop : op.InBounds irCtx.raw := by grind) :
    Array {block : BlockPtr // block.InBounds irCtx.raw} := Id.run do
  let mut acc := acc
  for region in (op.getRegions irCtx.raw).attach do
    have hregion : region.val.InBounds irCtx.raw := by grind
    let mut currentBlock : {ptr : Option BlockPtr // ptr.maybe BlockPtr.InBounds irCtx.raw} :=
      ⟨region.val.getFirstBlock irCtx.raw hregion, by grind⟩
    while hc : currentBlock.val.isSome do
      let block := currentBlock.val.get hc
      have hb : block.InBounds irCtx.raw := by grind
      acc := acc.push ⟨block, hb⟩
      let mut currentOp : {ptr : Option OperationPtr // ptr.maybe OperationPtr.InBounds irCtx.raw} :=
        ⟨block.getFirstOp irCtx.raw hb, by grind⟩
      while ho : currentOp.val.isSome do
        let nestedOp := currentOp.val.get ho
        have hop : nestedOp.InBounds irCtx.raw := by grind
        acc := collectBlocksInSourceOrder nestedOp irCtx acc
        currentOp := ⟨nestedOp.getNextOp irCtx.raw hop, by grind⟩
      currentBlock := ⟨block.getNextBlock irCtx.raw hb, by grind⟩
  acc

/--
Collect all SSA values in source order.
This includes the operation's results, followed by block arguments and nested
operation results inside each region.
-/
partial def collectValuesInSourceOrder
    (top : OperationPtr)
    (irCtx : WfIRContext OpCode)
    (acc : Array ValuePtr := #[]) (htop : top.InBounds irCtx.raw := by grind) : Array ValuePtr := Id.run do
  let mut acc := acc
  for result in top.getResults irCtx.raw do
    acc := acc.push result
  for region in (top.getRegions irCtx.raw).attach do
    have hregion : region.val.InBounds irCtx.raw := by grind
    let mut currentBlock : {ptr : Option BlockPtr // ptr.maybe BlockPtr.InBounds irCtx.raw} :=
      ⟨region.val.getFirstBlock irCtx.raw hregion, by grind⟩
    while hc : currentBlock.val.isSome do
      let block := currentBlock.val.get hc
      have hb : block.InBounds irCtx.raw := by grind
      for arg in block.getArguments irCtx.raw hb do
        acc := acc.push arg
      let mut currentOp : {ptr : Option OperationPtr // ptr.maybe OperationPtr.InBounds irCtx.raw} :=
        ⟨block.getFirstOp irCtx.raw hb, by grind⟩
      while ho : currentOp.val.isSome do
        let nestedOp := currentOp.val.get ho
        have hop : nestedOp.InBounds irCtx.raw := by grind
        acc := collectValuesInSourceOrder nestedOp irCtx acc
        currentOp := ⟨nestedOp.getNextOp irCtx.raw hop, by grind⟩
      currentBlock := ⟨block.getNextBlock irCtx.raw hb, by grind⟩
  acc

/--
Recovered name maps built by pairing MLIR source names with IR nodes in source order.
-/
structure RecoveredNames (ctx : IRContext OpCode) where
  blocks : HashMap String {block : BlockPtr // block.InBounds ctx}
  values : HashMap String {value : ValuePtr // value.InBounds ctx}

/-- Certified source-order traversal for tests which subsequently mutate a named value. -/
partial def collectValuesInSourceOrderWithBounds (top : OperationPtr) (ctx : WfIRContext OpCode)
    (htop : top.InBounds ctx.raw := by grind) :
    Array {value : ValuePtr // value.InBounds ctx.raw} := Id.run do
  let mut values : Array {value : ValuePtr // value.InBounds ctx.raw} :=
    (top.getResults ctx.raw).attach.map fun value =>
      ⟨value.val, OperationPtr.getResults_mem_inBounds htop value.val value.property⟩
  for region in (top.getRegions ctx.raw).attach do
    have hregion : region.val.InBounds ctx.raw := by grind
    let mut block? : {ptr : Option BlockPtr // ptr.maybe BlockPtr.InBounds ctx.raw} :=
      ⟨region.val.getFirstBlock ctx.raw, by grind⟩
    while h : block?.val.isSome do
      let block := block?.val.get h
      have hblock : block.InBounds ctx.raw := by grind
      values := values ++ block.argumentPtrs ctx.raw hblock
      let mut inner? : {ptr : Option OperationPtr // ptr.maybe OperationPtr.InBounds ctx.raw} :=
        ⟨block.getFirstOp ctx.raw, by grind⟩
      while h : inner?.val.isSome do
        let inner := inner?.val.get h
        have hinner : inner.InBounds ctx.raw := by grind
        values := values ++ collectValuesInSourceOrderWithBounds inner ctx
        inner? := ⟨inner.getNextOp ctx.raw, by grind⟩
      block? := ⟨block.getNextBlock ctx.raw, by grind⟩
  return values

/--
Recover block and SSA value maps by pairing MLIR source names with IR traversal order.
-/
def recoverNames
    (top : OperationPtr)
    (irCtx : WfIRContext OpCode)
    (mlir : String) (htop : top.InBounds irCtx.raw := by grind) : Except String (RecoveredNames irCtx.raw) := do
  let blockLabels := blockLabelsFromMlir mlir
  let blocks := collectBlocksInSourceOrder top irCtx
  let valueNames := ssaNamesFromMlir mlir
  let values := collectValuesInSourceOrderWithBounds top irCtx htop
  if blockLabels.size ≠ blocks.size then
    throw s!"failed to recover block names: source has {blockLabels.size} labels but IR has {blocks.size} blocks"
  if valueNames.size ≠ values.size then
    throw s!"failed to recover value names: source has {valueNames.size} names but IR has {values.size} values"

  let mut blockMap : HashMap String {block : BlockPtr // block.InBounds irCtx.raw} := HashMap.emptyWithCapacity blockLabels.size
  for (blockLabel, block) in blockLabels.zip blocks do
    blockMap := blockMap.insert blockLabel block

  let mut valueMap : HashMap String {value : ValuePtr // value.InBounds irCtx.raw} := HashMap.emptyWithCapacity valueNames.size
  for (valueName, value) in valueNames.zip values do
    valueMap := valueMap.insert valueName value

  return { blocks := blockMap, values := valueMap }

def recoverValuesWithBounds (top : OperationPtr) (ctx : WfIRContext OpCode) (mlir : String)
    (htop : top.InBounds ctx.raw := by grind) :
    Except String (HashMap String {value : ValuePtr // value.InBounds ctx.raw}) := do
  let names := ssaNamesFromMlir mlir
  let values := collectValuesInSourceOrderWithBounds top ctx
  if names.size ≠ values.size then throw "failed to recover certified value names"
  let mut result : HashMap String {value : ValuePtr // value.InBounds ctx.raw} := {}
  for (name, value) in names.zip values do
    result := result.insert name value
  return result

/--
Parse an MLIR snippet string, run the requested dataflow analyses to a fixpoint, and
render any test mismatches produced by `check`.
-/
def runWithAnalyses
    (mlir : String)
    (analyses : Array DataFlowAnalysis)
    (check : {bounds : LatticeAnchor → Prop} →
      (top : OperationPtr) → DataFlowContext bounds →
      (ctx : WfIRContext OpCode) → top.InBounds ctx.raw → MismatchReport)
    (verifyAfterParse : Bool := true) :
    String := Id.run do
  match parseSourceStringWithBounds mlir.toUTF8 (verifyAfterParse := verifyAfterParse) with
  | .error err =>
      return s!"parse failed: {err}"
  | .ok parsed =>
      let some dfCtx := fixpointSolve parsed.op analyses parsed.ctx parsed.opIn
        | return "analysis did not converge"
      return renderReport (check parsed.op dfCtx parsed.ctx parsed.opIn)

/-!
## Dead-code liveness test helpers
-/

/--
Return whether `block` has a live block start fact.
A missing liveness fact is treated as dead.
-/
def isBlockLive (dfCtx : DataFlowContext bounds) (block : BlockPtr) (irCtx : WfIRContext OpCode)
    (hblock : block.InBounds irCtx.raw) : Bool :=
  match dfCtx.getFact? .liveness (.InsertPoint (InsertPoint.atStart block irCtx.raw)) with
  | some fact => fact.live
  | none => false

/--
Return whether any successor slot from `src` to `dst` has a live edge fact.
A missing liveness fact is treated as dead.
-/
def isEdgeLive (dfCtx : DataFlowContext bounds) (src dst : BlockPtr)
    (irCtx : WfIRContext OpCode) (hsrc : src.InBounds irCtx.raw) : Bool :=
  match hlast : src.getLastOp irCtx.raw hsrc with
  | none => false
  | some terminator =>
    (terminator.getSuccessors irCtx.raw).zipIdx.any fun (target, index) =>
      target == dst &&
        (dfCtx.getFact? .liveness
          (.CFGEdge { terminator, successorIndex := index })).any (·.live)

/--
Compare the observed liveness of named blocks with `expected`, reporting missing
block labels and mismatches. Blocks without a stored liveness fact are observed as dead.
-/
def checkNamedBlockLiveness
    (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode)
    (blockMap : HashMap String {block : BlockPtr // block.InBounds irCtx.raw})
    (expected : Array (String × Bool)) : MismatchReport := Id.run do
  let mut report := #[]
  for (name, live) in expected do
    match blockMap[name]? with
    | some ⟨block, hblock⟩ =>
      let observed := isBlockLive dfCtx block irCtx hblock
      if observed != live then
        report := report.push s!"block {name}: expected live={live}, observed live={observed}"
    | none =>
      report := report.push s!"block {name}: missing block label"
  report

/--
Compare the observed liveness of named control flow edges with `expected`, reporting
missing block labels and mismatches. Edges without a stored liveness fact are observed as dead.
-/
def checkNamedEdgeLiveness
    (dfCtx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode)
    (blockMap : HashMap String {block : BlockPtr // block.InBounds irCtx.raw})
    (expected : Array ((String × String) × Bool)) : MismatchReport := Id.run do
  let mut report := #[]
  for ((srcName, dstName), live) in expected do
    match blockMap[srcName]?, blockMap[dstName]? with
    | some ⟨src, hsrc⟩, some ⟨dst, hdst⟩ =>
      let observed := isEdgeLive dfCtx src dst irCtx hsrc
      if observed != live then
        report := report.push s!"edge {srcName} -> {dstName}: expected live={live}, observed live={observed}"
    | _, _ =>
      report := report.push s!"edge {srcName} -> {dstName}: missing block label(s)"
  report

def checkNamedConstants
    (dfCtx : DataFlowContext bounds)
    {ctx : IRContext OpCode}
    (valueDefs : HashMap String {value : ValuePtr // value.InBounds ctx})
    (expected : Array (String × SparsePayload AbstractConstant (Option OpCode))) :
    MismatchReport := Id.run do
  let mut report := #[]
  for (name, expectedValue) in expected do
    let some ⟨value, hvalue⟩ := valueDefs[name]? |
      report := report.push s!"constant {name}: missing value definition"
      continue
    let observedValue : SparsePayload AbstractConstant (Option OpCode) :=
      match dfCtx.getFact? .sparseConstant (.ValuePtr value) with
      | some state => state.payload
      | none => { latticeElement := ⊥, metadata := default }
    if observedValue.latticeElement != expectedValue.latticeElement ||
        observedValue.metadata != expectedValue.metadata then
      report := report.push <|
        s!"constant {name}: expected " ++
        s!"({expectedValue.latticeElement}, {repr expectedValue.metadata}), " ++
        s!"observed ({observedValue.latticeElement}, {repr observedValue.metadata})"
  report
