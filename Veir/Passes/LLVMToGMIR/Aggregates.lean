module

public import Veir.Pass
import Veir.DataLayout.RISCV64
import Veir.IR.DenseElementsAttr

namespace Veir

/-!
  # Splitting aggregates

  The aggregate step of the `llvm-to-gmir` pass gives each aggregate value one value per element,
  as LLVM's `IRTranslator` does by giving it one virtual register per element
  (`getOrCreateVRegs`). Afterwards, function signatures and calls only carry scalars, so call
  lowering treats each element as an argument of its own, at its own position; this is what
  `CallLowering::splitToValueTypes` does in LLVM.

  This is a start, which handles only what clang's coercion of small structs passed by value
  produces (`[2 x i64]` on RV64):
  - aggregates are arrays of integers or pointers;
  - they are function arguments, or come from `llvm.mlir.poison`, a dense `llvm.mlir.constant`,
    `llvm.insertvalue` or `llvm.load`;
  - they are used by `llvm.extractvalue`, `llvm.insertvalue` (as the aggregate), `llvm.store`
    (as the stored value), or as call arguments.

  If the module has any other array of integers or pointers in a function, the step leaves the
  module unchanged, since splitting a function's arguments changes the calls in other functions.
-/

/-- The element type and count of an array of integers or pointers, the aggregates split here.
    LLVM's `computeValueLLTs` gives the same elements. -/
@[single_eq]
def splitArrayType? (t : Attribute) : Option (TypeAttr × Nat) :=
  match t with
  | .llvmArrayType { size, type := .integerType i } =>
    some ((Attribute.integerType i).asType, size)
  | .llvmArrayType { size, type := .llvmPointerType p } =>
    some ((Attribute.llvmPointerType p).asType, size)
  | _ => none

private def isSplit (ctx : IRContext OpCode) (v : ValuePtr) : Bool :=
  (splitArrayType? (v.getType! ctx).val).isSome

/-- Whether `op` is directly inside an `llvm.func`, rather than, e.g., a global initializer. -/
private def inLLVMFunc (ctx : IRContext OpCode) (op : OperationPtr) : Bool :=
  match op.getParentOp! ctx with
  | some f => f.getOpType! ctx == .llvm .func
  | none => false

/-- The single position of an `llvm.extractvalue` or `llvm.insertvalue` into an array. -/
private def position? (ctx : IRContext OpCode) (op : OperationPtr) : Option Nat :=
  let props : LLVMPositionProperties :=
    if op.getOpType! ctx == .llvm .extractvalue then op.getProperties! ctx Llvm.extractvalue
    else op.getProperties! ctx Llvm.insertvalue
  match props.position.values with
  | #[i] => i.toNat?
  | _ => none

/-- Whether the array value produced by `op` is one the step can split. -/
private def isSplitProducer (ctx : IRContext OpCode) (op : OperationPtr) : Bool :=
  match op.getOpType! ctx, splitArrayType? (op.getResultTypes! ctx)[0]!.val with
  | .llvm .mlir__poison, some _ | .llvm .load, some _ => true
  | .llvm .mlir__constant, some _ =>
    ((op.getProperties! ctx Llvm.mlir__constant).value matches .dense _)
  | .llvm .insertvalue, some (_, count) => match position? ctx op with
    | some i => i < count
    | none => false
  | _, _ => false

/-- Whether operand `i` of `op`, an array the step splits, is used in a way it can split. -/
private def isSplitUse (ctx : IRContext OpCode) (op : OperationPtr) (i : Nat) : Bool :=
  match op.getOpType! ctx with
  | .llvm .extractvalue =>
    match position? ctx op, splitArrayType? (op.getOperand! ctx 0 |>.getType! ctx).val with
    | some p, some (_, count) => i = 0 && p < count
    | _, _ => false
  | .llvm .insertvalue | .llvm .store => i = 0
  | .llvm .call =>
    let props := op.getProperties! ctx Llvm.call
    let numTargets := if props.callee.isSome then 0 else 1
    let args := Llvm.callInterface.getArgOperands props (op.getOperands! ctx)
    numTargets ≤ i && i < numTargets + args.size
  | _ => false

/-- Whether every array of integers or pointers in the functions of the module is one the step
    can split, so that it can split all of them. -/
private def canSplit (ctx : IRContext OpCode) : Bool :=
  let funcs := ctx.operations.keys.filter (·.getOpType! ctx == .llvm .func)
  let signatures := funcs.all fun f =>
    (f.getProperties! ctx Llvm.func).function_type.inputs.all fun t =>
      !(t matches .llvmArrayType _) || (splitArrayType? t).isSome
  let ops := ctx.operations.keys.filter (inLLVMFunc ctx)
  let values := ops.all fun op =>
    (List.range (op.getNumResults! ctx)).all (fun i => !isSplit ctx (op.getResult i) ||
      (op.getNumResults! ctx = 1 && isSplitProducer ctx op)) &&
    (op.getOperands! ctx).zipIdx.all fun (v, i) => !isSplit ctx v || isSplitUse ctx op i
  -- Arguments of blocks other than the entry block of a function.
  let blockArgs := ctx.blocks.keys.all fun block =>
    match block.getParent! ctx with
    | some region => region.getFirstBlock! ctx == some block ||
      (block.getArguments! ctx).all fun arg => !isSplit ctx arg
    | none => true
  signatures && values && blockArgs

/-- `attrs` with each entry `i` of its array attribute `key` repeated `counts[i]` times, as
    LLVM gives each element of a split argument the flags of the argument. -/
private def repeatEntries (attrs : DictionaryAttr) (key : String) (counts : Array Nat) :
    DictionaryAttr :=
  { entries := attrs.entries.map fun (k, v) =>
      match v with
      | .arrayAttr array =>
        if k == key.toUTF8 then
          (k, .arrayAttr { value := array.value.zipIdx.flatMap fun (a, i) =>
            Array.replicate counts[i]! a })
        else (k, v)
      | _ => (k, v) }

/-- How many arguments each argument of type `t` becomes. -/
private def splitCount (t : Attribute) : Nat :=
  ((splitArrayType? t).map (·.2)).getD 1

/-- The alignment of an access at `offset` from one aligned to `align`, a power of two: LLVM's
    `commonAlignment`, the largest power of two dividing both. `offset &&& (offset - 1)` is
    `offset` without its lowest set bit. -/
private def commonAlignment (align offset : Nat) : Nat :=
  if offset = 0 then align else Nat.min align (offset - (offset &&& (offset - 1)))

/-- Only arguments and materialized producers have cached elements. `insertvalue` chains are
    read from the IR, whose operands stay current when extracts or calls are replaced.
    Each function below reads what it needs first and then takes the context out of the state,
    so that the context is not shared while it is changed (see `WfRewriter`). -/
private structure SplitState where
  ctx : WfIRContext OpCode
  elements : Std.HashMap ValuePtr (Array ValuePtr) := {}

/-- The address and alignment of element `i`, of type `type`, of an array that is loaded or stored
    at `base` with `alignment`, as in LLVM's `translateLoad` and `translateStore`. The address is
    `materializeObjectPtrOffset`'s: an `inbounds nuw` offset within the accessed object, created
    at `ip`. -/
private def elementAccess (ctx : WfIRContext OpCode) (base : ValuePtr) (type : TypeAttr)
    (alignment : IntegerAttr) (i : Nat) (ip : Option InsertPoint) :
    Option (WfIRContext OpCode × ValuePtr × IntegerAttr) := do
  let info ← DataLayout.riscv64.query type.val
  let align := if alignment.value = 0 then info.abiAlignment else alignment.value.toNat
  let offset := i * info.allocSize
  let alignment := { alignment with value := commonAlignment align offset }
  if offset = 0 then return (ctx, base, alignment)
  let baseType := base.getType! ctx.raw
  let gepProps : GetelementptrProperties :=
    { rawConstantIndices := { elementType := .signless 32, values := #[offset] }
      elem_type := IntegerType.signless 8
      noWrapFlags := { value := 7, type := .signless 32 } }
  let (ctx, gep) ← WfRewriter.createOp! ctx Llvm.getelementptr #[baseType] #[base] #[] #[]
    gepProps ip
  return (ctx, gep.getResult 0, alignment)

/-- The scalar operations that compute the elements of the array value `v`, created in front of
    `op`, which produces it: one per element for `llvm.mlir.poison` and `llvm.mlir.constant`, and
    as LLVM's `translateLoad`, a load of each element, at its offset from the address. -/
private def createElements (ctx : WfIRContext OpCode) (op : OperationPtr) (type : TypeAttr)
    (count : Nat) : Option (WfIRContext OpCode × Array ValuePtr) := do
  let ip := some (InsertPoint.before op)
  let mut ctx := ctx
  let mut elements : Array ValuePtr := #[]
  match op.getOpType! ctx.raw with
  | .llvm .mlir__poison =>
    for _ in [:count] do
      let (ctx', poison) ← WfRewriter.createOp! ctx Llvm.mlir__poison #[type] #[] #[] #[] () ip
      ctx := ctx'
      elements := elements.push (poison.getResult 0)
  | .llvm .mlir__constant =>
    let .integerType intType := type.val | none
    let .dense attr := (op.getProperties! ctx.raw Llvm.mlir__constant).value | none
    for value in ← attr.parseIntegerArray? (op.getResultTypes! ctx.raw)[0]!.val do
      let (ctx', constant) ← WfRewriter.createOp! ctx Llvm.mlir__constant #[type] #[] #[] #[]
        (LLVMConstantProperties.mk (.integer (IntegerAttr.ofInt value intType))) ip
      ctx := ctx'
      elements := elements.push (constant.getResult 0)
  | .llvm .load =>
    let props := op.getProperties! ctx.raw Llvm.load
    let base := op.getOperand! ctx.raw 0
    for i in [:count] do
      let (ctx', address, alignment) ← elementAccess ctx base type props.alignment i ip
      let (ctx', load) ← WfRewriter.createOp! ctx' Llvm.load #[type] #[address] #[] #[]
        { props with alignment } ip
      ctx := ctx'
      elements := elements.push (load.getResult 0)
  | _ => none
  return (ctx, elements)

/-- Materialize each producer once, and resolve `insertvalue` chains from their current operands.
    Inserted scalars may be results of extracts or calls that the step replaces, so do not cache
    them. -/
private def splitValue (fuel : Nat) (s : SplitState) (v : ValuePtr) :
    Option (SplitState × Array ValuePtr) := do
  if let some elements := s.elements[v]? then return (s, elements)
  let fuel + 1 := fuel | none
  let .opResult result := v | none
  let op := result.op
  let (type, count) ← splitArrayType? (v.getType! s.ctx.raw).val
  if op.getOpType! s.ctx.raw = .llvm .insertvalue then
    let position ← position? s.ctx.raw op
    let inserted := op.getOperand! s.ctx.raw 1
    let (s, aggregate) ← splitValue fuel s (op.getOperand! s.ctx.raw 0)
    return (s, aggregate.set! position inserted)
  let { ctx, elements := map } := s
  let (ctx, elements) ← createElements ctx op type count
  return ({ ctx, elements := map.insert v elements }, elements)

/-- Split the array arguments of the `llvm.func` `op` in its signature and, if it has a body, in
    its entry block. The elements of an array argument are recorded for a placeholder that stands
    for it until its uses are split. -/
private def splitArguments (s : SplitState) (op : OperationPtr) : Option SplitState := do
  let props := op.getProperties! s.ctx.raw Llvm.func
  let inputs := props.function_type.inputs
  if !inputs.any (fun t => (splitArrayType? t).isSome) then return s
  let counts := inputs.map splitCount
  let newInputs := inputs.flatMap fun t => match splitArrayType? t with
    | some (type, count) => Array.replicate count type.val
    | none => #[t]
  let props := { props with
    function_type := { props.function_type with inputs := newInputs }
    extra := repeatEntries props.extra "arg_attrs" counts }
  let attrs := repeatEntries (op.getAttributes! s.ctx.raw) "arg_attrs" counts
  let { ctx, elements } := s
  let mut ctx := WfRewriter.setProperties! ctx op Llvm.func props
  ctx := WfRewriter.setAttributes! ctx op attrs
  let some region := (op.getRegions! ctx.raw)[0]? | return { ctx, elements }
  let some entry := region.getFirstBlock! ctx.raw | return { ctx, elements }
  let some first := entry.getFirstOp! ctx.raw | none
  -- Detach the arguments from their uses, which `setBlockArguments` requires.
  let mut placeholders := #[]
  let mut argTypes := #[]
  for arg in entry.getArguments! ctx.raw do
    let type := arg.getType! ctx.raw
    argTypes := argTypes ++ match splitArrayType? type.val with
      | some (element, count) => Array.replicate count element
      | none => #[type]
    let (ctx', placeholder) ← WfRewriter.createOp! ctx Builtin.unrealized_conversion_cast
      #[type] #[] #[] #[] default (some (.before first))
    ctx := WfRewriter.replaceValue! ctx' arg (placeholder.getResult 0)
    placeholders := placeholders.push placeholder
  ctx := WfRewriter.setBlockArguments! ctx entry argTypes
  let mut next := 0
  let mut elements := elements
  for (placeholder, i) in placeholders.zipIdx do
    let count := counts[i]!
    let args := (List.range count).toArray.map fun j =>
      ValuePtr.blockArgument (entry.getArgument (next + j))
    next := next + count
    if (splitArrayType? inputs[i]!).isSome then
      elements := elements.insert (placeholder.getResult 0) args
    else
      ctx := WfRewriter.replaceValue! ctx (placeholder.getResult 0) args[0]!
      ctx := WfRewriter.eraseOp! ctx placeholder
  return { ctx, elements }

/-- `extra` with the first operand segment of an `llvm.call` adjusted by `delta` operands.
    Splitting empty arrays removes operands, so the adjustment can be negative. -/
private def adjustFirstSegment (extra : DictionaryAttr) (delta : Int) : DictionaryAttr :=
  { entries := extra.entries.map fun (k, v) =>
      match v with
      | .denseArrayAttr sizes =>
        if k == "operandSegmentSizes".toUTF8 then
          (k, .denseArrayAttr { sizes with values := sizes.values.modify 0 (· + delta) })
        else (k, v)
      | _ => (k, v) }

/-- Replace the `llvm.call` `op` by one with each array argument replaced by its elements. -/
private def splitCall (fuel : Nat) (s : SplitState) (op : OperationPtr) : Option SplitState := do
  let operands := op.getOperands! s.ctx.raw
  if !operands.any (isSplit s.ctx.raw) then return s
  let props := op.getProperties! s.ctx.raw Llvm.call
  let numTargets := if props.callee.isSome then 0 else 1
  let resultTypes := op.getResultTypes! s.ctx.raw
  let attrs := op.getAttributes! s.ctx.raw
  let mut s := s
  let mut newOperands := #[]
  let mut counts := #[]
  for v in operands do
    let (s', elements) ← if isSplit s.ctx.raw v then splitValue fuel s v else pure (s, #[v])
    s := s'
    newOperands := newOperands ++ elements
    counts := counts.push elements.size
  let argCounts := counts.extract numTargets counts.size
  let extra := adjustFirstSegment
    (repeatEntries props.extra "arg_attrs" argCounts)
    ((newOperands.size : Int) - operands.size)
  let attrs := repeatEntries attrs "arg_attrs" argCounts
  let { ctx, elements } := s
  let (ctx, call) ← WfRewriter.createOp! ctx Llvm.call resultTypes newOperands #[] #[]
    { props with extra } (some (.before op))
  let ctx := WfRewriter.setAttributes! ctx call attrs
  return { ctx := WfRewriter.replaceOp! ctx op call, elements }

/-- Replace the `llvm.extractvalue` `op` of an array the step splits by the element it reads. -/
private def splitExtract (fuel : Nat) (s : SplitState) (op : OperationPtr) :
    Option SplitState := do
  let position ← position? s.ctx.raw op
  let (s, elements) ← splitValue fuel s (op.getOperand! s.ctx.raw 0)
  let element ← elements[position]?
  let { ctx, elements } := s
  let ctx := WfRewriter.replaceValue! ctx (op.getResult 0) element
  return { ctx := WfRewriter.eraseOp! ctx op, elements }

/-- Replace the `llvm.store` `op` of an array the step splits by a store of each element, as
    LLVM's `translateStore`. -/
private def splitStore (fuel : Nat) (s : SplitState) (op : OperationPtr) : Option SplitState := do
  let props := op.getProperties! s.ctx.raw Llvm.store
  let array := op.getOperand! s.ctx.raw 0
  let base := op.getOperand! s.ctx.raw 1
  let (type, _) ← splitArrayType? (array.getType! s.ctx.raw).val
  let (s, values) ← splitValue fuel s array
  let ip := some (InsertPoint.before op)
  let { ctx, elements } := s
  let mut ctx := ctx
  for (value, i) in values.zipIdx do
    let (ctx', address, alignment) ← elementAccess ctx base type props.alignment i ip
    let (ctx', _) ← WfRewriter.createOp! ctx' Llvm.store #[] #[value, address] #[] #[]
      { props with alignment } ip
    ctx := ctx'
  return { ctx := WfRewriter.eraseOp! ctx op, elements }

/-- Split the arrays of integers or pointers in the functions of the module, if `canSplit`
    holds, and leave the module unchanged otherwise. -/
public def splitAggregates (ctx : WfIRContext OpCode) : Except String (WfIRContext OpCode) := do
  if !canSplit ctx.raw then return ctx
  let funcs := ctx.raw.operations.keys.filter (·.getOpType! ctx.raw == .llvm .func)
  let some s := funcs.foldlM splitArguments { ctx } | throw "llvm-to-gmir: cannot split arguments"
  -- Computed from the new context: the compiler may sink a `let` to its first use, and one
  -- computed from `ctx` would then keep it alive, and shared, while it is changed.
  let fuel := s.ctx.raw.operations.size + 1
  let ops := s.ctx.raw.operations.keys.filter (inLLVMFunc s.ctx.raw)
  let producers := ops.filter fun op =>
    op.getNumResults! s.ctx.raw = 1 && isSplit s.ctx.raw (op.getResult 0)
  -- Materialize every leaf producer, including loads whose results have no uses.
  let some s := producers.foldlM (init := s) fun s op =>
      if op.getOpType! s.ctx.raw == .llvm .insertvalue then some s
      else (splitValue fuel s (op.getResult 0)).map (·.1)
    | throw "llvm-to-gmir: cannot split an aggregate"
  let some s := ops.foldlM (init := s) fun s op =>
      match op.getOpType! s.ctx.raw with
      | .llvm .call => splitCall fuel s op
      | .llvm .extractvalue =>
        if isSplit s.ctx.raw (op.getOperand! s.ctx.raw 0) then splitExtract fuel s op else some s
      | .llvm .store =>
        if isSplit s.ctx.raw (op.getOperand! s.ctx.raw 0) then splitStore fuel s op else some s
      | _ => some s
    | throw "llvm-to-gmir: cannot split the uses of an aggregate"
  -- Only insertvalues still use the arrays. Forward their results to their aggregate inputs
  -- to remove the chains in any order, then erase the original leaf producers and placeholders.
  let { ctx, .. } := s
  let (inserts, leaves) := producers.partition (·.getOpType! ctx.raw == .llvm .insertvalue)
  let ctx := inserts.foldl (fun ctx op =>
    let ctx := WfRewriter.replaceValue! ctx (op.getResult 0) (op.getOperand! ctx.raw 0)
    WfRewriter.eraseOp! ctx op) ctx
  return leaves.foldl (fun ctx op => WfRewriter.eraseOp! ctx op) ctx

end Veir
