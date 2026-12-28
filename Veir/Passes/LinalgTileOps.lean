module

public import Veir.Pass
import Veir.Rewriter.WfRewriter.Basic
import Veir.Rewriter.InsertPoint

namespace Veir

public section

/-- Tile sizes in matmul iteration order (M, N, K). Zero keeps a dimension whole. -/
structure MatmulTileSizes where
  m : Nat := 32
  n : Nat := 32
  k : Nat := 0

private abbrev TileM := StateT (WfIRContext OpCode) (Except String)

private def emit {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpCode Dialect]
    (op : Dialect) (types : Array TypeAttr) (operands : Array ValuePtr)
    (props : propertiesOf op) (ip : InsertPoint) (regions : Array RegionPtr := #[]) :
    TileM OperationPtr := fun ctx => do
  let some (ctx, newOp) := WfRewriter.createOp! ctx op types operands #[] regions props (some ip)
    | throw "could not create a tiled operation"
  return (newOp, ctx)

private inductive TileOffset where
  | static (offset : Nat)
  | dynamic (offset : ValuePtr)
deriving Inhabited

private def sliceOperands (dims : Array Nat) (offsets : Array TileOffset) (shape : Array Nat)
    (base : Array ValuePtr) : Array ValuePtr × TensorSliceProperties := Id.run do
  let mut dynamicOffsets := #[]
  let mut staticOffsets := #[]
  for dim in dims do
    match offsets[dim]! with
    | .static offset => staticOffsets := staticOffsets.push (Int.ofNat offset)
    | .dynamic value =>
      staticOffsets := staticOffsets.push TensorSliceProperties.dynamicOffset
      dynamicOffsets := dynamicOffsets.push value
  let segments := Array.replicate base.size 1 ++ #[Int.ofNat dynamicOffsets.size, 0, 0]
  return (base ++ dynamicOffsets,
    ⟨⟨.signless 64, staticOffsets⟩, ⟨.signless 64, shape.map Int.ofNat⟩,
      ⟨.signless 64, Array.replicate shape.size 1⟩, ⟨.signless 32, segments⟩⟩)

private structure MatmulOperand where
  value : ValuePtr
  type : TensorType
  dims : Array Nat

private def extractTile (operand : MatmulOperand) (offsets : Array TileOffset)
    (sizes : Array Nat) (ip : InsertPoint) : TileM (ValuePtr × TypeAttr) := do
  let shape := operand.dims.map fun dim => sizes[dim]!
  let type := TypeAttr.of TensorType { operand.type with shape }
  if shape == operand.type.shape then
    return (operand.value, type)
  let (operands, props) := sliceOperands operand.dims offsets shape #[operand.value]
  let op ← emit Tensor.extract_slice #[type] operands props ip
  return (op.getResult 0, type)

private def indexType : TypeAttr :=
  TypeAttr.of IndexType ⟨⟩

private def emitIndex (value : Nat) (ip : InsertPoint) : TileM ValuePtr := do
  let attr := ArithConstantProperties.index ⟨BitVec.ofNat IndexType.bitwidth value⟩
  let op ← emit Arith.constant #[indexType] #[] attr ip
  return op.getResult 0

private structure TileIteration where
  offset : TileOffset
  size : Nat
  carried : ValuePtr
  insertionPoint : InsertPoint
  reuseOriginal : Bool

/-- Emit a loop for full tiles and a separate body for a partial tile, if needed. -/
private def tileDimension (extent step : Nat) (type : TypeAttr) (init : ValuePtr)
    (ip : InsertPoint) (reuseOriginal : Bool) (body : TileIteration → TileM ValuePtr) :
    TileM ValuePtr := do
  if step == extent then
    return ← body ⟨.static 0, extent, init, ip, reuseOriginal⟩

  /- To ensure we our tile stays within the range: clamp the dimension extent down to a multiple of the step size-/
  let fullEnd := extent - extent % step

  /- tile loop: for i = 0; i < fullEnd; i += step -/
  let lower ← emitIndex 0 ip
  let upper ← emitIndex fullEnd ip
  let stride ← emitIndex step ip

  /- Create the region inside the for loop and the block -/
  let (region, block) ← modifyGet fun ctx =>

    let (ctx, region) := WfRewriter.createRegion! ctx

    /- scf.for has a induction variable and loop accumulator -/
    let (ctx, block) := WfRewriter.createBlock! ctx #[indexType, type] (some (.atEnd region))

    ((region, block), ctx)

  /- Emits the scf.for tiling loop -/
  let loop ← emit SCF.«for» #[type] #[lower, upper, stride, init] () ip #[region]
  let bodyIP := InsertPoint.atEnd block

  /- loop induction variable and accumulator -/
  let iv := ValuePtr.blockArgument (block.getArgument 0)
  let iterArg := ValuePtr.blockArgument (block.getArgument 1)

  /- emit the loop body -/
  let next ← body ⟨.dynamic iv, step, iterArg, bodyIP, reuseOriginal⟩

  /- yield accumulator -/
  let _ ← emit SCF.yield #[] #[next] () bodyIP

  /- return the loop result as ssa value -/
  let result := loop.getResult 0

  if fullEnd == extent then
    return result

  /- Emit the tail if tile size does not divide extent cleanly -/
  body ⟨.static fullEnd, extent - fullEnd, result, ip, false⟩

private structure ScalarOp where
  original : OperationPtr
  code : OpCode
  types : Array TypeAttr
  operands : Array ValuePtr
  props : propertiesOf code
  attrs : DictionaryAttr

private structure MatmulBody where
  original : BlockPtr
  argTypes : Array TypeAttr
  ops : Array ScalarOp

-- Collect the body before creating any IR so the rewriter can own the context exclusively.
@[noinline]
private def readBody (original : BlockPtr) (source : IRContext OpCode) : Option MatmulBody := do
  let some terminator := original.getLastOp! source | none
  guard (terminator.getOpType! source == .linalg .yield)
  let mut ops := #[]
  let mut next := original.getFirstOp! source
  while let some child := next do
    let code := child.getOpType! source
    let props := child.getProperties! source code
    guard ((child.getRegions! source).isEmpty && (child.getSuccessors! source).isEmpty)
    if child != terminator then
      let effects := HasOpInfo.getEffects code props
      guard (!effects.reads && !effects.writes && !effects.allocates)
    ops := ops.push ⟨child, code, child.getResultTypes! source, child.getOperands! source,
      props, child.getAttributes! source⟩
    next := child.getNextOp! source
  return ⟨original, original.getArgumentTypes! source, ops⟩

private def copyBody (body : MatmulBody) : TileM RegionPtr := do
  let (region, block) ← modifyGet fun ctx =>
    let (ctx, region) := WfRewriter.createRegion! ctx
    let (ctx, block) := WfRewriter.createBlock! ctx body.argTypes (some (.atEnd region))
    ((region, block), ctx)
  let mut values : Std.HashMap ValuePtr ValuePtr := {}
  for i in [:body.argTypes.size] do
    values := values.insert (.blockArgument (body.original.getArgument i))
      (.blockArgument (block.getArgument i))
  for old in body.ops do
    let operands := old.operands.map fun value => values.getD value value
    let copy ← emit old.code old.types operands old.props (.atEnd block)
    modify fun ctx => WfRewriter.setAttributes! ctx copy old.attrs
    for i in [:old.types.size] do
      values := values.insert (old.original.getResult i) (copy.getResult i)
  return region

private def operandDims (map : AffineMap) (first second : Nat) : Option (Array Nat) := do
  guard (map.numDims == 3 && map.numSymbols == 0)
  if map.results == #[.dim first, .dim second] then return #[first, second]
  guard (map.results == #[.dim second, .dim first])
  return #[second, first]

private structure MatmulTiling where
  original : OperationPtr
  lhs : MatmulOperand
  rhs : MatmulOperand
  dest : MatmulOperand
  resultType : TypeAttr
  extents : MatmulTileSizes
  steps : MatmulTileSizes
  properties : MatmulProperties
  attributes : DictionaryAttr
  body : MatmulBody
  insertionPoint : InsertPoint
  operandSlots : Array OpOperandPtr
  originalUses : Array OpOperandPtr

-- Finish reading the old IR before handing the context to the rewrite.
@[noinline]
private def readMatmulTiling (tile : MatmulTileSizes) (op : OperationPtr)
    (raw : IRContext OpCode) : Option MatmulTiling := do

  let insertionPoint ← InsertPoint.after? op raw
  let #[lhs, rhs, dest] := op.getOperands! raw | none
  let #[resultType] := op.getResultTypes! raw | none
  let .tensorType lhsType := (lhs.getType! raw).val | none
  let .tensorType rhsType := (rhs.getType! raw).val | none
  let .tensorType destType := (dest.getType! raw).val | none
  guard (resultType.val == .tensorType destType)

  let properties := op.getProperties! raw Linalg.matmul
  let #[lhsMap, rhsMap, destMap] := properties.indexingMaps | none
  let lhsDims ← operandDims lhsMap 0 2
  let rhsDims ← operandDims rhsMap 2 1
  let destDims ← operandDims destMap 0 1
  guard (lhsType.shape.size == 2 && rhsType.shape.size == 2 && destType.shape.size == 2)
  let m := destType.shape[destDims.idxOf 0]!
  let n := destType.shape[destDims.idxOf 1]!
  let k := lhsType.shape[lhsDims.idxOf 2]!
  let extents := #[m, n, k]
  guard (lhsDims.map (fun dim => extents[dim]!) == lhsType.shape &&
    rhsDims.map (fun dim => extents[dim]!) == rhsType.shape)
  guard (m != 0 && n != 0 && k != 0)

  let stepM := if tile.m == 0 then m else min tile.m m
  let stepN := if tile.n == 0 then n else min tile.n n
  let stepK := if tile.k == 0 then k else min tile.k k
  guard (stepM != m || stepN != n || stepK != k)

  let #[region] := op.getRegions! raw | none
  let block ← region.getFirstBlock! raw
  guard (block.getNextBlock! raw).isNone
  let body ← readBody block raw

  -- Redirect these uses after moving the original matmul into the first emitted tile body.
  let mut originalUses := #[]
  let mut use := (op.getResult 0).getFirstUse! raw
  while let some operand := use do
    originalUses := originalUses.push operand
    use := operand.getNextUse! raw
  return {
    original := op
    lhs := ⟨lhs, lhsType, lhsDims⟩
    rhs := ⟨rhs, rhsType, rhsDims⟩
    dest := ⟨dest, destType, destDims⟩
    resultType
    extents := ⟨m, n, k⟩
    steps := ⟨stepM, stepN, stepK⟩
    properties
    attributes := op.getAttributes! raw
    body
    insertionPoint
    operandSlots := op.getOpOperands! raw
    originalUses
  }

/-- Accumulate one chunk of K into the current output tile. -/
private def emitMatmulTile (matmul : MatmulTiling) (row col : TileIteration)
    (outputType : TypeAttr) (reduction : TileIteration) : TileM ValuePtr := do
  let offsets := #[row.offset, col.offset, reduction.offset]
  let sizes := #[row.size, col.size, reduction.size]
  let ip := reduction.insertionPoint
  let (lhs, _) ← extractTile matmul.lhs offsets sizes ip
  let (rhs, _) ← extractTile matmul.rhs offsets sizes ip
  let operands := #[lhs, rhs, reduction.carried]
  if reduction.reuseOriginal then
    let originalResult := matmul.original.getResult 0
    for (slot, value) in matmul.operandSlots.zip operands do
      modify fun ctx => WfRewriter.replaceOperand! ctx slot value
    modify fun ctx => WfRewriter.setType! ctx originalResult outputType
    modify fun ctx =>
      WfRewriter.insertOp! (WfRewriter.detachOp! ctx matmul.original) matmul.original ip
    return originalResult

  let body ← copyBody matmul.body
  let tiled ← emit Linalg.matmul #[outputType] operands matmul.properties ip #[body]
  modify fun ctx => WfRewriter.setAttributes! ctx tiled matmul.attributes
  return tiled.getResult 0

/-- Complete one M-by-N output tile, then write it back to the carried destination. -/
private def tileOutput (matmul : MatmulTiling) (row col : TileIteration) : TileM ValuePtr := do
  let dest := { matmul.dest with value := col.carried }
  let offsets := #[row.offset, col.offset, .static 0]
  let sizes := #[row.size, col.size, matmul.extents.k]
  let ip := col.insertionPoint
  let (initial, outputType) ← extractTile dest offsets sizes ip
  let completed ← tileDimension matmul.extents.k matmul.steps.k outputType initial ip
    col.reuseOriginal (emitMatmulTile matmul row col outputType)

  let shape := dest.dims.map fun dim => sizes[dim]!
  if shape == dest.type.shape then
    return completed
  let (operands, props) := sliceOperands dest.dims offsets shape #[completed, dest.value]
  let inserted ← emit Tensor.insert_slice #[matmul.resultType] operands props ip
  return inserted.getResult 0

/-- Tile the columns of one row tile, carrying the full destination across columns. -/
private def tileRow (matmul : MatmulTiling) (row : TileIteration) : TileM ValuePtr :=
  tileDimension matmul.extents.n matmul.steps.n matmul.resultType row.carried
    row.insertionPoint row.reuseOriginal (tileOutput matmul row)

private def tileMatmul (tile : MatmulTileSizes) (op : OperationPtr) : TileM Unit := do
  let some matmul := readMatmulTiling tile op (← get).raw | return ()
  let result ← tileDimension matmul.extents.m matmul.steps.m matmul.resultType matmul.dest.value
    matmul.insertionPoint true (tileRow matmul)
  for use in matmul.originalUses do
    modify fun ctx => WfRewriter.replaceOperand! ctx use result

private partial def collectMatmuls (ctx : IRContext OpCode) (root : OperationPtr)
    (found : Array OperationPtr) : Array OperationPtr := Id.run do
  let mut found := found
  if root.getOpType! ctx == .linalg .matmul then
    found := found.push root
  for region in root.getRegions! ctx do
    let mut block := region.getFirstBlock! ctx
    while let some current := block do
      let mut op := current.getFirstOp! ctx
      while let some child := op do
        found := collectMatmuls ctx child found
        op := child.getNextOp! ctx
      block := current.getNextBlock! ctx
  return found

/-- Tile statically shaped tensor matmuls, preserving their scalar regions and reduction order. -/
def LinalgTileOpsPass (tile : MatmulTileSizes := {}) : Pass OpCode where
  name := "linalg-tile-ops"
  description := "Tile statically shaped tensor linalg.matmul operations."
  natOptions := .ofList [
    ("tile-m", ⟨"M tile size, or zero to keep M whole", tile.m⟩),
    ("tile-n", ⟨"N tile size, or zero to keep N whole", tile.n⟩),
    ("tile-k", ⟨"K tile size, or zero to keep K whole", tile.k⟩)]
  run := fun options ctx root _ => do
    let sizes : MatmulTileSizes :=
      ⟨options.nats.getD "tile-m" tile.m, options.nats.getD "tile-n" tile.n,
        options.nats.getD "tile-k" tile.k⟩
    let matmuls := collectMatmuls ctx.raw root #[]
    let action : TileM Unit := do
      for op in matmuls do
        tileMatmul sizes op
    match action.run ctx with
    | .ok (_, result) => pure result
    | .error message => throw message

end
end Veir
