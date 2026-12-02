module

public import Veir.IR.Basic
import all Veir.IR.Basic

/-!
Operations that deallocate, allocate, and set fields of elements contained in an `IRContext`.

Bounds certificates prevent invalid pointer access. These low-level operations do not necessarily
maintain the structural invariants of the `IRContext`; use the well-formed rewriter for that.
-/

public section

namespace Veir

variable {OpInfo : Type} [IsOpCode OpInfo]
variable {Dialect : Type} [IsOpCode Dialect] [HasDialect OpInfo Dialect]
variable {ctx ctx' : IRContext OpInfo}

attribute [local grind] OperationPtr.InBounds OpOperandPtr.InBounds BlockOperandPtr.InBounds
  OpResultPtr.InBounds BlockArgumentPtr.InBounds BlockOperandPtrPtr.InBounds

namespace OperationPtr

/-- Insert or update an object, keeping the allocator counter above all allocated IDs.
For an existing pointer the counter is unchanged; no allocation lookup is needed. -/
def set (ptr : OperationPtr) (ctx : IRContext OpInfo) (newOp : Operation OpInfo) : IRContext OpInfo :=
  {ctx with operations := ctx.operations.insert ptr newOp
            nextID := max ctx.nextID (ptr.id + 1)
            idsLt := by grind}

def setNextOp (op : OperationPtr) (ctx : IRContext OpInfo) (newNext : Option OperationPtr)
    (inBounds : op.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOp := op.get ctx
  op.set ctx { oldOp with next := newNext}

def setPrevOp (op : OperationPtr) (ctx : IRContext OpInfo) (newPrev : Option OperationPtr)
    (inBounds : op.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOp := op.get ctx (by grind)
  op.set ctx { oldOp with prev := newPrev}

def setParent (op : OperationPtr) (ctx : IRContext OpInfo) (newParent : Option BlockPtr)
    (inBounds : op.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOp := op.get ctx (by grind)
  op.set ctx { oldOp with parent := newParent}

def setRegions (op : OperationPtr) (ctx : IRContext OpInfo) (newRegions : Array RegionPtr)
    (inBounds : op.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOp := op.get ctx (by grind)
  op.set ctx { oldOp with regions := newRegions}

def pushRegion (op : OperationPtr) (ctx : IRContext OpInfo) (reg : RegionPtr)
    (inBounds : op.InBounds ctx := by grind) : IRContext OpInfo :=
  op.setRegions ctx ((op.get ctx).regions.push reg)

def setResults (op : OperationPtr) (ctx : IRContext OpInfo) (newResults : Array OpResult)
    (inBounds : op.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOp := op.get ctx (by grind)
  op.set ctx { oldOp with results := newResults}

def pushResult (op : OperationPtr) (ctx : IRContext OpInfo) (resultS : OpResult)
      (hop : op.InBounds ctx := by grind) :=
    op.setResults ctx ((op.get ctx).results.push resultS)

def setBlockOperands (op : OperationPtr) (ctx : IRContext OpInfo) (newOperands : Array BlockOperand)
    (inBounds : op.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOp := op.get ctx (by grind)
  op.set ctx {oldOp with blockOperands := newOperands}

def pushBlockOperand (op : OperationPtr) (ctx : IRContext OpInfo) (operands : BlockOperand)
      (hop : op.InBounds ctx := by grind) :=
    op.setBlockOperands ctx ((op.get ctx).blockOperands.push operands)

def setOperands (op : OperationPtr) (ctx : IRContext OpInfo) (newOperands : Array OpOperand)
    (inBounds : op.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOp := op.get ctx (by grind)
  op.set ctx { oldOp with operands := newOperands}

def pushOperand (op : OperationPtr) (ctx : IRContext OpInfo) (operandS : OpOperand)
      (hop : op.InBounds ctx := by grind) :=
    op.setOperands ctx ((op.get ctx).operands.push operandS)

def setAttributes (op : OperationPtr) (ctx : IRContext OpInfo) (newAttrs : DictionaryAttr)
    (inBounds : op.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOp := op.get ctx
  op.set ctx { oldOp with attrs := newAttrs}

/-- Set global or dialect-specific properties of a certified operation. -/
def setProperties (op : OperationPtr) (ctx : IRContext OpInfo) (opCode : Dialect)
    (newProperties : propertiesOf opCode)
    (inBounds : op.InBounds ctx := by grind)
    (hprop : op.getOpType! ctx = opCode := by grind) : IRContext OpInfo :=
  have h : (op.get ctx inBounds).opType = opCode := by
    simpa only [getOpType] using (getOpType!_eq_getOpType inBounds).symm.trans hprop
  let oldOp := op.get ctx (by grind)
  let newPropertiesGlobal := HasDialect.ofDialectProperties OpInfo opCode newProperties
  op.set ctx { oldOp with properties := h ▸ newPropertiesGlobal }

def allocEmpty {Dialect : Type} [IsOpCode Dialect] [HasDialect OpInfo Dialect]
    (ctx : IRContext OpInfo) (opType : Dialect)
    (properties : propertiesOf opType) :
    Option (IRContext OpInfo × OperationPtr) :=
  let newOpPtr : OperationPtr := ⟨ctx.nextID⟩
  let globalProperties := HasDialect.ofDialectProperties OpInfo opType properties
  let operation := Operation.empty (opType : OpInfo) globalProperties
  let ctx := { ctx with nextID := ctx.nextID + 1, idsLt := by grind }
  let ctx := newOpPtr.set ctx operation
  (ctx, newOpPtr)

-- Hash-map erasure itself does not require the certificate.
set_option linter.unusedVariables false in
def dealloc (op : OperationPtr) (ctx : IRContext OpInfo)
    (inBounds : op.InBounds ctx := by grind) : IRContext OpInfo :=
  { ctx with operations := ctx.operations.erase op, idsLt := by grind }

end OperationPtr

namespace OpOperandPtr

def set (operand : OpOperandPtr) (ctx : IRContext OpInfo) (newOperand : OpOperand)
    (operandIn : operand.InBounds ctx := by grind) : IRContext OpInfo :=
  let op := operand.op.get ctx
  { ctx with
    nextID := max ctx.nextID (operand.op.id + 1)
    operations := ctx.operations.insert operand.op
      { op with
        operands := op.operands.set operand.index newOperand (by grind)}
    idsLt := by grind }

def setNextUse (operand : OpOperandPtr) (ctx : IRContext OpInfo) (newNextUse : Option OpOperandPtr)
    (operandIn : operand.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOperand := operand.get ctx
  operand.set ctx { oldOperand with nextUse := newNextUse }

def setBack (operand : OpOperandPtr) (ctx : IRContext OpInfo) (newBack : OpOperandPtrPtr)
    (operandIn : operand.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOperand := operand.get ctx
  operand.set ctx { oldOperand with back := newBack }

def setOwner (operand : OpOperandPtr) (ctx : IRContext OpInfo) (newOwner : OperationPtr)
    (operandIn : operand.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOperand := operand.get ctx
  operand.set ctx { oldOperand with owner := newOwner }

def setValue (operand : OpOperandPtr) (ctx : IRContext OpInfo) (newValue : ValuePtr)
    (operandIn : operand.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOperand := operand.get ctx
  operand.set ctx { oldOperand with value := newValue }

end OpOperandPtr

namespace BlockOperandPtr

def set (operand : BlockOperandPtr) (ctx : IRContext OpInfo) (newOperand : BlockOperand) (operandIn : operand.InBounds ctx := by grind) : IRContext OpInfo :=
  let op := operand.op.get ctx
  { ctx with
    nextID := max ctx.nextID (operand.op.id + 1)
    operations := ctx.operations.insert operand.op
      { op with
        blockOperands := op.blockOperands.set operand.index newOperand (by grind)}
    idsLt := by grind }

def setNextUse (operand : BlockOperandPtr) (ctx : IRContext OpInfo) (newNextUse : Option BlockOperandPtr)
    (operandIn : operand.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOperand := operand.get ctx
  operand.set ctx { oldOperand with nextUse := newNextUse }

def setBack (operand : BlockOperandPtr) (ctx : IRContext OpInfo) (newBack : BlockOperandPtrPtr)
    (operandIn : operand.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOperand := operand.get ctx
  operand.set ctx { oldOperand with back := newBack }

def setOwner (operand : BlockOperandPtr) (ctx : IRContext OpInfo) (newOwner : OperationPtr)
    (operandIn : operand.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOperand := operand.get ctx
  operand.set ctx { oldOperand with owner := newOwner }

def setValue (operand : BlockOperandPtr) (ctx : IRContext OpInfo) (newValue : BlockPtr)
    (operandIn : operand.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldOperand := operand.get ctx
  operand.set ctx { oldOperand with value := newValue }

end BlockOperandPtr

namespace OpResultPtr

def set (result : OpResultPtr) (ctx : IRContext OpInfo) (newresult : OpResult) (resultIn : result.InBounds ctx := by grind) : IRContext OpInfo :=
  let op := result.op.get ctx
  { ctx with
    nextID := max ctx.nextID (result.op.id + 1)
    operations := ctx.operations.insert result.op
      { op with results := op.results.set result.index newresult (by grind)}
    idsLt := by grind }

def setType (result : OpResultPtr) (ctx : IRContext OpInfo) (newType : TypeAttr)
    (resultIn : result.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldResult := result.get ctx
  result.set ctx { oldResult with type := newType }

def setFirstUse (result : OpResultPtr) (ctx : IRContext OpInfo) (newFirstUse : Option OpOperandPtr)
    (resultIn : result.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldResult := result.get ctx
  result.set ctx { oldResult with firstUse := newFirstUse }

def setOwner (result : OpResultPtr) (ctx : IRContext OpInfo) (newOwner : OperationPtr)
    (resultIn : result.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldResult := result.get ctx
  result.set ctx { oldResult with owner := newOwner }

end OpResultPtr

namespace BlockPtr

def set (ptr : BlockPtr) (ctx : IRContext OpInfo) (newBlock : Block) : IRContext OpInfo :=
  {ctx with blocks := ctx.blocks.insert ptr newBlock
            nextID := max ctx.nextID (ptr.id + 1)
            idsLt := by grind}

def setParent (block : BlockPtr) (ctx : IRContext OpInfo) (newParent : Option RegionPtr)
    (inBounds : block.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldBlock := block.get ctx
  block.set ctx { oldBlock with parent := newParent}

def setFirstUse (block : BlockPtr) (ctx : IRContext OpInfo) (newFirstUse : Option BlockOperandPtr)
    (inBounds : block.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldBlock := block.get ctx
  block.set ctx { oldBlock with firstUse := newFirstUse}

def setFirstOp (block : BlockPtr) (ctx : IRContext OpInfo) (newFirstOp : Option OperationPtr)
    (inBounds : block.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldBlock := block.get ctx
  block.set ctx { oldBlock with firstOp := newFirstOp}

def setLastOp (block : BlockPtr) (ctx : IRContext OpInfo) (newLastOp : Option OperationPtr)
    (inBounds : block.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldBlock := block.get ctx
  block.set ctx { oldBlock with lastOp := newLastOp}

def setNextBlock (block : BlockPtr) (ctx : IRContext OpInfo) (newNext : Option BlockPtr)
    (inBounds : block.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldBlock := block.get ctx
  block.set ctx { oldBlock with next := newNext}

def setPrevBlock (block : BlockPtr) (ctx : IRContext OpInfo) (newPrev : Option BlockPtr)
    (inBounds : block.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldBlock := block.get ctx
  block.set ctx { oldBlock with prev := newPrev}

def allocEmpty (ctx : IRContext OpInfo) : Option (IRContext OpInfo × BlockPtr) :=
  let newBlockPtr : BlockPtr := ⟨ctx.nextID⟩
  let ctx : IRContext OpInfo := { ctx with nextID := ctx.nextID + 1, idsLt := by grind }
  let ctx := newBlockPtr.set ctx Block.empty
  some (ctx, newBlockPtr)

theorem allocEmpty_def (heq : allocEmpty ctx = some (ctx', ptr')) :
    ctx' = set ⟨ctx.nextID⟩ {ctx with nextID := ctx.nextID + 1, idsLt := by grind } Block.empty := by
  grind [allocEmpty]

set_option linter.unusedVariables false in
def dealloc (block : BlockPtr) (ctx : IRContext OpInfo)
    (inBounds : block.InBounds ctx := by grind) : IRContext OpInfo :=
  { ctx with blocks := ctx.blocks.erase block, idsLt := by grind }

def setArguments (block : BlockPtr) (ctx : IRContext OpInfo)
    (newArguments : Array BlockArgument) (inBounds : block.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldBlock := block.get ctx (by grind)
  block.set ctx { oldBlock with arguments := newArguments }

def pushArgument (block : BlockPtr) (ctx : IRContext OpInfo) (result : BlockArgument)
      (inBounds : block.InBounds ctx := by grind) :=
    block.setArguments ctx ((block.get ctx).arguments.push result)

end BlockPtr

namespace BlockArgumentPtr

def set (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) (newresult : BlockArgument) (argIn : arg.InBounds ctx := by grind) : IRContext OpInfo :=
  let block := arg.block.get ctx
  { ctx with
    nextID := max ctx.nextID (arg.block.id + 1)
    blocks := ctx.blocks.insert arg.block
      { block with arguments := block.arguments.set arg.index newresult (by grind)}
    idsLt := by grind }

def setType (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) (newType : TypeAttr) (argIn : arg.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldResult := arg.get ctx
  arg.set ctx { oldResult with type := newType }

def setFirstUse (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) (newFirstUse : Option OpOperandPtr) (argIn : arg.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldResult := arg.get ctx
  arg.set ctx { oldResult with firstUse := newFirstUse }

def setIndex (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) (newIndex : Nat) (argIn : arg.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldResult := arg.get ctx
  arg.set ctx { oldResult with index := newIndex }

def setLoc (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) (newLoc : Location) (argIn : arg.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldResult := arg.get ctx
  arg.set ctx { oldResult with loc := newLoc }

def setOwner (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) (newOwner : BlockPtr) (argIn : arg.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldResult := arg.get ctx
  arg.set ctx { oldResult with owner := newOwner }

end BlockArgumentPtr

namespace ValuePtr

def setType (arg : ValuePtr) (ctx : IRContext OpInfo) (newType : TypeAttr) (argIn : arg.InBounds ctx := by grind) : IRContext OpInfo :=
  match arg with
  | opResult ptr => ptr.setType ctx newType
  | blockArgument ptr => ptr.setType ctx newType

def setFirstUse (arg : ValuePtr) (ctx : IRContext OpInfo) (newFirstUse : Option OpOperandPtr) (argIn : arg.InBounds ctx := by grind) : IRContext OpInfo :=
  match arg with
  | opResult ptr => ptr.setFirstUse ctx newFirstUse
  | blockArgument ptr => ptr.setFirstUse ctx newFirstUse

@[simp, grind =]
theorem setFirstUse_OpResultPtr (ptr : OpResultPtr) (ctx : IRContext OpInfo)
    (ptrIn : (opResult ptr).InBounds ctx) (newFirstUse : Option OpOperandPtr) :
    (opResult ptr).setFirstUse ctx newFirstUse ptrIn = ptr.setFirstUse ctx newFirstUse := by
  unfold setFirstUse; grind

@[simp, grind =]
theorem setFirstUse_BlockArgumentPtr (ptr : BlockArgumentPtr) (ctx : IRContext OpInfo)
    (ptrIn : (blockArgument ptr).InBounds ctx) (newFirstUse : Option OpOperandPtr) :
    (blockArgument ptr).setFirstUse ctx newFirstUse ptrIn = ptr.setFirstUse ctx newFirstUse := by
  unfold setFirstUse; rfl

@[simp, grind =]
theorem setType_OpResultPtr (ptr : OpResultPtr) (ctx : IRContext OpInfo)
    (ptrIn : (opResult ptr).InBounds ctx) (newType : TypeAttr) :
    (opResult ptr).setType ctx newType ptrIn = ptr.setType ctx newType := by
  unfold setType; rfl

@[simp, grind =]
theorem setType_BlockArgumentPtr (ptr : BlockArgumentPtr) (ctx : IRContext OpInfo)
    (ptrIn : (blockArgument ptr).InBounds ctx) (newType : TypeAttr) :
    (blockArgument ptr).setType ctx newType ptrIn = ptr.setType ctx newType := by
  unfold setType; rfl

end ValuePtr

namespace OpOperandPtrPtr

def set (ptrPtr : OpOperandPtrPtr) (ctx : IRContext OpInfo) (newValue : Option OpOperandPtr) (ptrPtrIn : ptrPtr.InBounds ctx := by grind) : IRContext OpInfo :=
  match ptrPtr with
  | operandNextUse ptr =>
    ptr.setNextUse ctx newValue
  | valueFirstUse val =>
    val.setFirstUse ctx newValue

@[simp]
theorem set_operandNextUse (ptr : OpOperandPtr) (ctx : IRContext OpInfo) (newValue : Option OpOperandPtr) (ptrIn : (operandNextUse ptr).InBounds ctx) :
    (operandNextUse ptr).set ctx newValue ptrIn = ptr.setNextUse ctx newValue := by
  unfold set; rfl

@[simp]
theorem set_valueFirstUse (ptr : ValuePtr) (ctx : IRContext OpInfo) (ptrIn : (valueFirstUse ptr).InBounds ctx) (newValue : Option OpOperandPtr) :
    (valueFirstUse ptr).set ctx newValue ptrIn = ptr.setFirstUse ctx newValue := by
  unfold set; rfl

end OpOperandPtrPtr

namespace RegionPtr

def set (ptr : RegionPtr) (ctx : IRContext OpInfo) (newRegion : Region) : IRContext OpInfo :=
  {ctx with regions := ctx.regions.insert ptr newRegion
            nextID := max ctx.nextID (ptr.id + 1)
            idsLt := by grind}

def setParent (region : RegionPtr) (ctx : IRContext OpInfo) (newParent : Option OperationPtr)
    (inBounds : region.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldRegion := region.get ctx (by grind)
  region.set ctx { oldRegion with parent := newParent}

def setFirstBlock (region : RegionPtr) (ctx : IRContext OpInfo) (newFirstBlock : Option BlockPtr)
    (inBounds : region.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldRegion := region.get ctx (by grind)
  region.set ctx { oldRegion with firstBlock := newFirstBlock}

def setLastBlock (region : RegionPtr) (ctx : IRContext OpInfo) (newLastBlock : Option BlockPtr)
    (inBounds : region.InBounds ctx := by grind) : IRContext OpInfo :=
  let oldRegion := region.get ctx (by grind)
  region.set ctx { oldRegion with lastBlock := newLastBlock}

def allocEmpty (ctx : IRContext OpInfo) : Option (IRContext OpInfo × RegionPtr) :=
  let newRegionPtr : RegionPtr := ⟨ctx.nextID⟩
  let region := Region.empty
  let ctx := { ctx with nextID := ctx.nextID + 1, idsLt := by grind }
  let ctx := newRegionPtr.set ctx region
  (ctx, newRegionPtr)

set_option linter.unusedVariables false in
def dealloc (region : RegionPtr) (ctx : IRContext OpInfo)
    (inBounds : region.InBounds ctx := by grind) : IRContext OpInfo :=
  { ctx with regions := ctx.regions.erase region, idsLt := by grind }

end RegionPtr

namespace BlockOperandPtrPtr

def set (ptrPtr : BlockOperandPtrPtr) (ctx : IRContext OpInfo) (newValue : Option BlockOperandPtr) (ptrPtrIn : ptrPtr.InBounds ctx := by grind) : IRContext OpInfo :=
  match ptrPtr with
  | blockOperandNextUse ptr => ptr.setNextUse ctx newValue
  | blockFirstUse val => val.setFirstUse ctx newValue

@[simp, grind =]
theorem set_operandNextUse_eq {ptr : BlockOperandPtr} {ptrIn : ptr.InBounds ctx} {newValue : Option BlockOperandPtr} :
    (blockOperandNextUse ptr).set ctx newValue = ptr.setNextUse ctx newValue := by
  rfl

@[simp, grind =]
theorem set_blockFirstUse_eq {ptr : BlockPtr} {ptrIn : ptr.InBounds ctx} {newValue : Option BlockOperandPtr} :
    (blockFirstUse ptr).set ctx newValue = ptr.setFirstUse ctx newValue := by
  rfl

end BlockOperandPtrPtr

def IRContext.empty (OpInfo : Type) [IsOpCode OpInfo] (operationCapacity : Nat := 8) : IRContext OpInfo := {
    nextID := 0,
    operations := Std.HashMap.emptyWithCapacity operationCapacity,
    blocks := Std.HashMap.emptyWithCapacity,
    regions := Std.HashMap.emptyWithCapacity,
    idsLt := by simp
  }

/-- Make implementation details available to proofs inside `Veir/IR` only. -/
macro "setup_grind_with_get_set_definitions" : command => `(
  attribute [local grind] OperationPtr.get BlockPtr.get RegionPtr.get OpResultPtr.get
    BlockArgumentPtr.get OpOperandPtr.get BlockOperandPtr.get
  attribute [local grind cases] ValuePtr OpOperandPtr GenericPtr BlockOperandPtr OpResultPtr BlockArgumentPtr BlockOperandPtrPtr OpOperandPtrPtr
  attribute [local grind] IRContext.empty
  attribute [local grind] OpOperandPtr.setNextUse OpOperandPtr.setBack OpOperandPtr.setOwner OpOperandPtr.setValue OpOperandPtr.set
  attribute [local grind] OpOperandPtrPtr.set OpOperandPtrPtr.get!
  attribute [local grind] ValuePtr.getFirstUse! ValuePtr.getFirstUse ValuePtr.setFirstUse ValuePtr.setType ValuePtr.getType ValuePtr.getType!
  attribute [local grind] OpResultPtr.get! OpResultPtr.setFirstUse OpResultPtr.set OpResultPtr.setType
  attribute [local grind] BlockArgumentPtr.get! BlockArgumentPtr.setFirstUse BlockArgumentPtr.set BlockArgumentPtr.setType BlockArgumentPtr.setLoc
  attribute [local grind] OperationPtr.setOperands OperationPtr.setBlockOperands OperationPtr.setResults OperationPtr.pushResult OperationPtr.setRegions OperationPtr.pushRegion OperationPtr.setProperties OperationPtr.setAttributes OperationPtr.pushOperand OperationPtr.pushBlockOperand OperationPtr.allocEmpty OperationPtr.dealloc OperationPtr.setNextOp OperationPtr.setPrevOp OperationPtr.setParent OperationPtr.getNumResults! OperationPtr.getNumOperands! OperationPtr.getNumRegions! OperationPtr.getRegion! OperationPtr.getNumSuccessors! OperationPtr.getProperties! OperationPtr.set OperationPtr.getOperands! OperationPtr.getOpType!
  attribute [local grind] Operation.empty
  attribute [local grind] BlockPtr.get! BlockPtr.setParent BlockPtr.setFirstUse BlockPtr.setFirstOp BlockPtr.setLastOp BlockPtr.setNextBlock BlockPtr.setPrevBlock BlockPtr.allocEmpty BlockPtr.dealloc Block.empty BlockPtr.getNumArguments! BlockPtr.set BlockPtr.setArguments BlockPtr.pushArgument
  attribute [local grind =] Option.maybe_def
  attribute [local grind] OpOperandPtr.get! BlockOperandPtr.get! OpResultPtr.get! BlockArgumentPtr.get! OperationPtr.get!
  attribute [local grind] BlockOperandPtr.setBack BlockOperandPtr.setNextUse BlockOperandPtr.setOwner BlockOperandPtr.setValue BlockOperandPtr.set
  attribute [local grind] BlockOperandPtrPtr.get!
  attribute [local grind] RegionPtr.get! RegionPtr.setParent RegionPtr.setFirstBlock RegionPtr.setLastBlock RegionPtr.set RegionPtr.allocEmpty RegionPtr.dealloc
)

end Veir
