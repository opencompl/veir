module

public import Veir.Prelude
public import Veir.IR.OpCode
public import Veir.ForLean
public import Veir.IR.Simp

open Std (HashMap)

public section

namespace Veir

structure OperationPtr where
  id : Nat
deriving Inhabited, Repr, DecidableEq

instance : Hashable OperationPtr where
  hash opPtr := hash opPtr.id

structure BlockPtr where
  id : Nat
deriving Inhabited, Repr, DecidableEq

instance : Hashable BlockPtr where
  hash blockPtr := hash blockPtr.id

structure RegionPtr where
  id : Nat
deriving Inhabited, Repr, DecidableEq

instance : Hashable RegionPtr where
  hash regionPtr := hash regionPtr.id

abbrev Location := Unit

/--
A pointer to an operation result.
-/
structure OpResultPtr where
  op : OperationPtr
  index : Nat
deriving Inhabited, Repr, DecidableEq, Hashable

/--
A pointer to an operation operand.
-/
structure OpOperandPtr where
  op : OperationPtr
  index : Nat
deriving Inhabited, Repr, DecidableEq, Hashable

/--
A pointer to an operation block operand.
-/
structure BlockOperandPtr where
  op : OperationPtr
  index : Nat
deriving Inhabited, Repr, DecidableEq, Hashable

/--
A pointer to a block argument.
-/
structure BlockArgumentPtr where
  block : BlockPtr
  index : Nat
deriving Inhabited, Repr, DecidableEq, Hashable

/--
The base class for operation results and block arguments.
-/
structure ValueImpl where
  /-- `type` is used to distinguish between OpResult and BlockArgument -/
  type : TypeAttr
  firstUse : Option OpOperandPtr
deriving Inhabited, Repr, Hashable

/--
The definition of an operation result.
-/
structure OpResult extends ValueImpl where
  index : Nat
  /-- `owner` should be computed from index and the layout -/
  owner : OperationPtr
deriving Inhabited, Repr, Hashable

/--
The definition of a block argument.
-/
structure BlockArgument extends ValueImpl where
  index : Nat
  loc : Location
  owner : BlockPtr
deriving Inhabited, Repr, Hashable

/--
An MLIR SSA value.
A value is either an operation result, or a block argument.
-/
inductive ValuePtr where
  | opResult (ptr : OpResultPtr)
  | blockArgument (ptr : BlockArgumentPtr)
deriving Inhabited, Repr, DecidableEq, Hashable

-- As in MLIR, an OpResultPtr can be coerced to a ValuePtr
instance : Coe OpResultPtr ValuePtr where
  coe ptr := ValuePtr.opResult ptr

-- As in MLIR, a BlockArgumentPtr can be coerced to a ValuePtr
instance : Coe BlockArgumentPtr ValuePtr where
  coe ptr := ValuePtr.blockArgument ptr

/--
A pointer to an operation operand pointer.
This is used for the encoding of the use-def chain.
It is either pointing to the next use field of the previous operand,
or to the first use field of a value definition.
-/
inductive OpOperandPtrPtr where
  | operandNextUse (ptr : OpOperandPtr)
  | valueFirstUse (ptr : ValuePtr)
deriving Inhabited, Repr, DecidableEq, Hashable

/--
An operand definition.
It contains a pointer to the SSA value it uses, and links to the previous
and next use of that value.
-/
structure OpOperand where
  nextUse : Option OpOperandPtr
  -- I am not sure why, but some parts of MLIR consider this to be an optional.
  -- For example, the `IROperandBase ::removeFromCurrent` method checks for null.
  back : OpOperandPtrPtr
  owner : OperationPtr
  value : ValuePtr
deriving Inhabited, Repr, Hashable

/--
A pointer to an operation block operand pointer.
This is used for the encoding of the use-def chain for block operands.
It is either pointing to the next use field of the previous block operand,
or to the first use field of a block.
-/
inductive BlockOperandPtrPtr where
  | blockOperandNextUse (ptr : BlockOperandPtr)
  | blockFirstUse (ptr : BlockPtr)
deriving Inhabited, Repr, Hashable, DecidableEq

/--
A block operand definition.
It contains a pointer to the block it uses, and links to the previous
and next use of that block.
-/
structure BlockOperand where
  nextUse : Option BlockOperandPtr
  back : BlockOperandPtrPtr
  owner : OperationPtr
  value : BlockPtr
deriving Inhabited, Repr, Hashable

/--
An MLIR operation.
-/
structure Operation (OpInfo : Type) [IsOpCode OpInfo] where
  results : Array OpResult
  -- This is the operation pointer start
  prev : Option OperationPtr
  next : Option OperationPtr
  parent : Option BlockPtr
  -- We do not support those features yet :
  -- location : Location
  -- orderIndex : Nat
  opType : OpInfo
  attrs : DictionaryAttr
  -- This should be replaced with an arbitrary user object
  properties : propertiesOf opType
  blockOperands : Array BlockOperand
  regions : Array RegionPtr
  operands : Array OpOperand
deriving Inhabited, Repr, Hashable

variable {OpInfo : Type} [IsOpCode OpInfo]
variable {Dialect : Type} [IsOpCode Dialect] [HasDialect OpInfo Dialect]

namespace Operation

theorem default_operands_eq :
    (default : Operation OpInfo).operands = #[] := by
  rfl

theorem default_regions_eq :
    (default : Operation OpInfo).regions = #[] := by
  rfl

theorem default_blockOperands_eq :
    (default : Operation OpInfo).blockOperands = #[] := by
  rfl

theorem default_results_eq :
    (default : Operation OpInfo).results = #[] := by
  rfl

theorem default_parent_eq :
    (default : Operation OpInfo).parent = none := by
  rfl

end Operation

namespace OpOperand

theorem default_value_eq :
    (default : OpOperand).value = default := by
  rfl

theorem default_nextUse_eq :
    (default : OpOperand).nextUse = none := by
  rfl

theorem default_back_eq :
    (default : OpOperand).back = default := by
  rfl

theorem default_owner_eq :
    (default : OpOperand).owner = default := by
  rfl

@[ext]
theorem ext {op1 op2 : OpOperand}
    (h_nextUse : op1.nextUse = op2.nextUse)
    (h_back : op1.back = op2.back)
    (h_owner : op1.owner = op2.owner)
    (h_value : op1.value = op2.value) :
    op1 = op2 := by
  grind [cases OpOperand]

end OpOperand

namespace BlockOperand

@[ext]
theorem ext {op1 op2 : BlockOperand}
    (h_nextUse : op1.nextUse = op2.nextUse)
    (h_back : op1.back = op2.back)
    (h_owner : op1.owner = op2.owner)
    (h_value : op1.value = op2.value) :
    op1 = op2 := by
  grind [cases BlockOperand]

theorem default_nextUse_eq : (default : BlockOperand).nextUse = none := by rfl
theorem default_back_eq : (default : BlockOperand).back = default := by rfl
theorem default_owner_eq : (default : BlockOperand).owner = default := by rfl

theorem default_value_eq :
    (default : BlockOperand).value = default := by
  rfl

end BlockOperand

namespace OpResult

theorem default_index_eq : (default : OpResult).index = default := by rfl
theorem default_owner_eq : (default : OpResult).owner = default := by rfl
theorem default_type_eq : (default : OpResult).type = default := by rfl
theorem default_firstUse_eq : (default : OpResult).firstUse = none := by rfl

end OpResult

namespace BlockArgument

theorem default_index_eq : (default : BlockArgument).index = default := by rfl
theorem default_owner_eq : (default : BlockArgument).owner = default := by rfl
theorem default_type_eq : (default : BlockArgument).type = default := by rfl
theorem default_firstUse_eq : (default : BlockArgument).firstUse = none := by rfl

end BlockArgument

/--
An MLIR block.
-/
structure Block where
  firstUse : Option BlockOperandPtr
  prev : Option BlockPtr
  next : Option BlockPtr
  parent : Option RegionPtr
  -- validOpOrder : Bool      -- Unsupported yet
  firstOp : Option OperationPtr
  lastOp : Option OperationPtr
  arguments : Array BlockArgument
deriving Inhabited, Repr, Hashable

namespace Block

theorem default_firstUse_eq : (default : Block).firstUse = none := by rfl
theorem default_prev_eq : (default : Block).prev = none := by rfl
theorem default_next_eq : (default : Block).next = none := by rfl
theorem default_parent_eq : (default : Block).parent = none := by rfl
theorem default_firstOp_eq : (default : Block).firstOp = none := by rfl
theorem default_lastOp_eq : (default : Block).lastOp = none := by rfl
theorem default_arguments_eq : (default : Block).arguments = #[] := by rfl

end Block

/--
An MLIR region.
-/
structure Region where
  firstBlock : Option BlockPtr
  lastBlock : Option BlockPtr
  parent : Option OperationPtr
deriving Inhabited, Repr, Hashable

/--
The owning context of an MLIR module.
It contains a top-level Module operation, and a maps from pointers to
operations, blocks, and regions.
-/
structure IRContext (OpInfo : Type) [IsOpCode OpInfo] where
  operations : HashMap OperationPtr (Operation OpInfo)
  blocks : HashMap BlockPtr Block
  regions : HashMap RegionPtr Region
  nextID : Nat
  /-- Erased allocator invariant: the monotone counter is above every allocated identifier. -/
  idsLt : (∀ op ∈ operations, op.id < nextID) ∧
    (∀ block ∈ blocks, block.id < nextID) ∧
    (∀ region ∈ regions, region.id < nextID) := by grind
deriving Repr

instance : Inhabited (IRContext OpInfo) :=
  ⟨{ operations := ∅, blocks := ∅, regions := ∅, nextID := 0, idsLt := by simp }⟩

@[grind →]
theorem IRContext.operation_id_lt_nextID {ctx : IRContext OpInfo} {op : OperationPtr}
    (h : op ∈ ctx.operations) : op.id < ctx.nextID := ctx.idsLt.1 op h

@[grind →]
theorem IRContext.block_id_lt_nextID {ctx : IRContext OpInfo} {block : BlockPtr}
    (h : block ∈ ctx.blocks) : block.id < ctx.nextID := ctx.idsLt.2.1 block h

@[grind →]
theorem IRContext.region_id_lt_nextID {ctx : IRContext OpInfo} {region : RegionPtr}
    (h : region ∈ ctx.regions) : region.id < ctx.nextID := ctx.idsLt.2.2 region h

theorem IRContext.default_def : (default : IRContext OpInfo) = IRContext.mk ∅ ∅ ∅ 0 (by simp) := by rfl

variable {ctx ctx' : IRContext OpInfo}

/-! Empty objects. -/

@[expose]
def Operation.empty (opType : OpInfo) (prop : propertiesOf opType) : Operation OpInfo :=
  { results := #[]
    prev := none
    next := none
    parent := none
    opType := opType
    attrs := DictionaryAttr.empty
    properties := prop
    blockOperands := #[]
    regions := #[]
    operands := #[]
  }

@[expose]
def Region.empty : Region :=
  {
    parent := none
    firstBlock := none
    lastBlock := none
  }

@[expose]
def Block.empty : Block :=
  {
    arguments := #[]
    firstUse := none
    prev := none
    next := none
    parent := none
    firstOp := none
    lastOp := none
  }

/-!
OperationPtr accessors
-/

namespace OperationPtr

@[local grind]
def InBounds (op : OperationPtr) (ctx : IRContext OpInfo) : Prop :=
  op ∈ ctx.operations

theorem inBounds_def : InBounds op ctx ↔ op ∈ ctx.operations := by rfl

@[grind →]
theorem id_lt_nextID {op : OperationPtr} (h : op.InBounds ctx) : op.id < ctx.nextID :=
  ctx.idsLt.1 op h

private def get (ptr : OperationPtr) (ctx : IRContext OpInfo) (inBounds : ptr.InBounds ctx := by grind) : Operation OpInfo :=
  ctx.operations[ptr]'(by unfold InBounds at inBounds; grind)

def getOpType (op : OperationPtr) (ctx : IRContext OpInfo) (inBounds : op.InBounds ctx := by grind) : OpInfo :=
  (op.get ctx (by grind)).opType

private theorem getOpType_def {op : OperationPtr} (hop : op.InBounds ctx) :
    op.getOpType ctx hop = (op.get ctx hop).opType := by rfl

def getNumOperands (op : OperationPtr) (ctx : IRContext OpInfo) (inBounds : op.InBounds ctx := by grind) : Nat :=
  (op.get ctx (by grind)).operands.size

def getOpOperand (op : OperationPtr) (index : Nat) : OpOperandPtr :=
  { op := op, index := index }

theorem getOpOperand_def {op : OperationPtr} {index : Nat} :
    getOpOperand op index = { op := op, index := index } := by rfl

@[simp, grind =]
theorem getOpOperand_index {op : OperationPtr} {index : Nat} :
    (getOpOperand op index).index = index := by
  grind [getOpOperand]

@[simp, grind =]
theorem getOpOperand_op {op : OperationPtr} {index : Nat} :
    (getOpOperand op index).op = op := by
  grind [getOpOperand]

def getOperand (op : OperationPtr) (ctx : IRContext OpInfo) (index : Nat)
    (inBounds : op.InBounds ctx := by grind) (h : index < getNumOperands op ctx inBounds := by grind) : ValuePtr :=
  ((op.get ctx (by grind)).operands[index]'(by grind [getNumOperands])).value

def getOperands (op : OperationPtr) (ctx : IRContext OpInfo) (inBounds : op.InBounds ctx := by grind) : Array ValuePtr :=
  (op.get ctx (by grind)).operands.map (·.value)

@[simp, grind .]
theorem getOperands.mem_getOperand {op : OperationPtr} (hop : op.InBounds ctx)
    (hindex : index < op.getNumOperands ctx hop) :
    op.getOperand ctx index hop hindex ∈ op.getOperands ctx hop := by
  simp only [getOperands, getOperand]
  exact Array.mem_map.mpr ⟨_, Array.getElem_mem _, rfl⟩

@[simp, grind =]
theorem getOperands.mem_iff_exists_index {op : OperationPtr} {hop : op.InBounds ctx} :
    value ∈ op.getOperands ctx hop ↔
      ∃ index, ∃ hi : index < op.getNumOperands ctx hop,
        op.getOperand ctx index hop hi = value := by
  simp only [getOperands, Array.mem_map, getOperand, getNumOperands]
  constructor
  · rintro ⟨operand, hoperand, heq⟩
    obtain ⟨i, hi, hindex⟩ := Array.getElem_of_mem hoperand
    exact ⟨i, hi, by simpa [hindex] using heq⟩
  · rintro ⟨i, hi, heq⟩
    exact ⟨_, Array.getElem_mem hi, heq⟩

@[simp, grind =]
theorem getOperands.size_eq_getNumOperands {op : OperationPtr} {hop : op.InBounds ctx} :
    (op.getOperands ctx hop).size = op.getNumOperands ctx hop := by
  simp only [getOperands, getNumOperands, Array.size_map]

@[simp, grind =]
theorem getOperands.getElem_eq_getOperand {op : OperationPtr} {hop : op.InBounds ctx}
    {hi : index < (op.getOperands ctx hop).size} :
    (op.getOperands ctx hop)[index]'hi = op.getOperand ctx index hop (by grind) := by
  simp only [getOperands, getOperand, Array.getElem_map]

def getOpOperands (op : OperationPtr) (ctx : IRContext OpInfo)
    (inBounds : op.InBounds ctx := by grind) : Array OpOperandPtr :=
  Array.map op.getOpOperand (Array.range (op.getNumOperands ctx inBounds))

def getNumSuccessors (op : OperationPtr) (ctx : IRContext OpInfo) (inBounds : op.InBounds ctx := by grind) : Nat :=
  (op.get ctx (by grind)).blockOperands.size

def getBlockOperand (op : OperationPtr) (index : Nat) : BlockOperandPtr :=
  { op := op, index := index }

theorem getBlockOperand_def {op : OperationPtr} {index : Nat} :
    getBlockOperand op index = { op := op, index := index } := by rfl

@[simp, grind =]
theorem getBlockOperand_index {op : OperationPtr} {index : Nat} :
    (getBlockOperand op index).index = index := by
  grind [getBlockOperand]

@[simp, grind =]
theorem getBlockOperand_op {op : OperationPtr} {index : Nat} :
    (getBlockOperand op index).op = op := by
  grind [getBlockOperand]

def getSuccessor (op : OperationPtr) (ctx : IRContext OpInfo) (index : Nat)
    (inBounds : op.InBounds ctx := by grind) (h : index < getNumSuccessors op ctx inBounds := by grind) : BlockPtr :=
  ((op.get ctx (by grind)).blockOperands[index]'(by grind [getNumSuccessors])).value

private theorem getSuccessor_def (op : OperationPtr) (ctx : IRContext OpInfo)
    (index : Nat) (hop : op.InBounds ctx) (hi : index < op.getNumSuccessors ctx hop) :
    op.getSuccessor ctx index hop hi = ((op.get ctx hop).blockOperands[index]'(by simpa [getNumSuccessors] using hi)).value := rfl

def getSuccessors (op : OperationPtr) (ctx : IRContext OpInfo) (inBounds : op.InBounds ctx := by grind) : Array BlockPtr :=
  (op.get ctx (by grind)).blockOperands.map (·.value)

@[simp, grind .]
theorem getSuccessors.mem_getSuccessor {op : OperationPtr} (hop : op.InBounds ctx)
    (hindex : index < op.getNumSuccessors ctx hop) :
    op.getSuccessor ctx index hop hindex ∈ op.getSuccessors ctx hop := by
  simp only [getSuccessors, getSuccessor]
  exact Array.mem_map.mpr ⟨_, Array.getElem_mem _, rfl⟩

@[simp, grind =]
theorem getSuccessors.mem_iff_exists_index {op : OperationPtr} {hop : op.InBounds ctx} :
    value ∈ op.getSuccessors ctx hop ↔
      ∃ index, ∃ hi : index < op.getNumSuccessors ctx hop,
        op.getSuccessor ctx index hop hi = value := by
  simp only [getSuccessors, Array.mem_map, getSuccessor, getNumSuccessors]
  constructor
  · rintro ⟨operand, hoperand, heq⟩
    obtain ⟨i, hi, hindex⟩ := Array.getElem_of_mem hoperand
    exact ⟨i, hi, by simpa [hindex] using heq⟩
  · rintro ⟨i, hi, heq⟩
    exact ⟨_, Array.getElem_mem hi, heq⟩

@[simp, grind =]
theorem getSuccessors.size_eq_getNumSuccessors {op : OperationPtr} {hop : op.InBounds ctx} :
    (op.getSuccessors ctx hop).size = op.getNumSuccessors ctx hop := by
  simp only [getSuccessors, getNumSuccessors, Array.size_map]

@[simp, grind =]
theorem getSuccessors.getElem_eq_getSuccessor {op : OperationPtr} {hop : op.InBounds ctx}
    {hi : index < (op.getSuccessors ctx hop).size} :
    (op.getSuccessors ctx hop)[index]'hi = op.getSuccessor ctx index hop (by grind) := by
  simp only [getSuccessors, getSuccessor, Array.getElem_map]

/-- Certified indexed description of the successor array. -/
theorem getSuccessors_def {op : OperationPtr} {hCount_op : op.InBounds ctx} :
    op.getSuccessors ctx hCount_op =
      Array.ofFn (fun i : Fin (op.getNumSuccessors ctx hCount_op) =>
        op.getSuccessor ctx i.val hCount_op i.isLt) := by
  apply Array.ext
  · simp
  · intro i hi hi'
    simp only [getSuccessors.getElem_eq_getSuccessor, Array.getElem_ofFn]



def getNumResults (op : OperationPtr) (ctx : IRContext OpInfo) (inBounds : op.InBounds ctx := by grind) : Nat :=
  (op.get ctx (by grind)).results.size

def getResult (op : OperationPtr) (index : Nat) : OpResultPtr :=
  { op := op, index := index }

theorem getResult_def {op : OperationPtr} {index : Nat} :
    getResult op index = { op := op, index := index } := by rfl

@[simp, grind =]
theorem getResult_index {op : OperationPtr} {index : Nat} :
    (getResult op index).index = index := by
  grind [getResult]

@[simp, grind =]
theorem getResult_op {op : OperationPtr} {index : Nat} :
    (getResult op index).op = op := by
  grind [getResult]

theorem eq_getResult_of_OpResultPtr_op_eq {res : OpResultPtr} :
    res.op = op → res = op.getResult res.index := by
  grind [getResult, cases OpResultPtr]

def getOpResults (op : OperationPtr) (ctx : IRContext OpInfo)
  (inBounds : op.InBounds ctx := by grind) : Array OpResultPtr :=
  Array.map (fun i => op.getResult i) (Array.range (op.getNumResults ctx inBounds))

@[simp, grind =]
theorem getOpResults_size {op : OperationPtr} (hop : op.InBounds ctx) :
    (op.getOpResults ctx hop).size = op.getNumResults ctx hop := by
  simp [getOpResults]

def getResults (op : OperationPtr) (ctx : IRContext OpInfo)
  (inBounds : op.InBounds ctx := by grind) : Array ValuePtr :=
  Array.map (fun i => op.getResult i) (Array.range (op.getNumResults ctx inBounds))

@[simp, grind =]
theorem getResults.mem_iff_exists_index {op : OperationPtr} {hop : op.InBounds ctx} :
    value ∈ op.getResults ctx hop ↔
      ∃ index, index < op.getNumResults ctx hop ∧ value = op.getResult index := by
  simp only [getResults, Array.mem_map, Array.mem_range]
  grind

@[simp, grind =]
theorem getResults.size_eq_getNumResults {op : OperationPtr} {hop : op.InBounds ctx} :
    (op.getResults ctx hop).size = op.getNumResults ctx hop := by
  simp only [getResults, Array.size_map, Array.size_range]

@[simp, grind =]
theorem getResults.getElem_eq_getResult {op : OperationPtr} {hop : op.InBounds ctx}
    (hi : index < (op.getResults ctx hop).size) :
    (op.getResults ctx hop)[index] = (op.getResult index : ValuePtr) := by
  simp only [getResults, Array.getElem_map, Array.getElem_range]

@[simp, grind =]
theorem getResults.mem_getResult_iff {op : OperationPtr} {hop : op.InBounds ctx} :
    (op.getResult index : ValuePtr) ∈ op.getResults ctx hop ↔ index < op.getNumResults ctx hop := by
  grind [getResults, getResult, Array.mem_map, Array.mem_range]

theorem getResult_eq_of_idxOf_getResults {op : OperationPtr} {hCount_op : OperationPtr.InBounds op ctx} :
    value ∈ op.getResults ctx →
    (op.getResults ctx).idxOf value = index →
    op.getResult index = value := by
  grind [Array.getElem?_idxOf]

def getResultTypes (op : OperationPtr) (ctx : IRContext OpInfo)
    (inBounds : op.InBounds ctx := by grind) : Array TypeAttr :=
  (op.get ctx).results.map (·.type)

@[simp, grind =]
theorem getResultTypes.size_eq_getNumResults {op : OperationPtr} (hop : op.InBounds ctx) :
    (op.getResultTypes ctx hop).size = op.getNumResults ctx hop := by
  simp only [getResultTypes, getNumResults, Array.size_map]

def getNumRegions (op : OperationPtr) (ctx : IRContext OpInfo)
    (inBounds : op.InBounds ctx := by grind) : Nat :=
  (op.get ctx (by grind)).regions.size

def getRegion (op : OperationPtr) (ctx : IRContext OpInfo) (index : Nat)
  (inBounds : op.InBounds ctx := by grind) (iInBounds : index < op.getNumRegions ctx inBounds := by grind) : RegionPtr :=
  (op.get ctx (by grind)).regions[index]'(by grind [getNumRegions])

private theorem getRegion_def (op : OperationPtr) (ctx : IRContext OpInfo)
    (index : Nat) (hop : op.InBounds ctx) (hi : index < op.getNumRegions ctx hop) :
    op.getRegion ctx index hop hi = (op.get ctx hop).regions[index]'(by simpa [getNumRegions] using hi) := rfl

def getRegions (op : OperationPtr) (ctx : IRContext OpInfo)
    (inBounds : op.InBounds ctx := by grind) : Array RegionPtr :=
  (op.get ctx inBounds).regions

@[simp, grind =]
theorem getRegions.size_eq_getNumRegions {op : OperationPtr} {hop : op.InBounds ctx} :
    (op.getRegions ctx hop).size = op.getNumRegions ctx hop := by rfl

@[simp, grind =]
theorem getRegions.mem_iff_exists_index {op : OperationPtr} {hop : op.InBounds ctx} :
    region ∈ op.getRegions ctx hop ↔
      ∃ index, ∃ hi : index < op.getNumRegions ctx hop,
        op.getRegion ctx index hop hi = region := by
  simp only [getRegions, getNumRegions, getRegion]
  constructor
  · intro hregion
    obtain ⟨i, hi, heq⟩ := Array.getElem_of_mem hregion
    exact ⟨i, hi, heq⟩
  · rintro ⟨i, hi, rfl⟩
    exact Array.getElem_mem hi

@[simp, grind .]
theorem getRegions.mem_getRegion {op : OperationPtr} {hop : op.InBounds ctx}
    (hi : index < op.getNumRegions ctx hop) :
    op.getRegion ctx index hop hi ∈ op.getRegions ctx hop := by
  exact Array.getElem_mem hi

@[simp, grind =]
theorem getRegions.getElem_eq_getRegion {op : OperationPtr} {hop : op.InBounds ctx}
    (hi : index < (op.getRegions ctx hop).size) :
    (op.getRegions ctx hop)[index] = op.getRegion ctx index hop (by simpa using hi) := by rfl

/--
Get the properties of an operation of type `opCode`.
The passed `opCode` can either be of the global `OpInfo` type, or the dialect-specific `Dialect`
type, in order to get the dialect-specific properties which is often easier to use.
-/
@[inline]
def getProperties (op : OperationPtr) (ctx : IRContext OpInfo) (opCode : Dialect)
    (inBounds : op.InBounds ctx := by grind)
    (hprop : op.getOpType ctx inBounds = opCode := by grind) : propertiesOf opCode :=
  have h : (op.get ctx inBounds).opType = opCode := by grind [getOpType]
  let globalProperties := h ▸ (op.get ctx (by grind)).properties
  HasDialect.toDialectProperties opCode globalProperties

/--
Get the properties of an operation of type `opCode`.
The passed `opCode` can either be of the global `OpInfo` type, or the dialect-specific `Dialect`
type, in order to get the dialect-specific properties which is often easier to use.

This function returns the default properties if the operation is not in bounds, or if the
operation's type does not match the passed `opCode`.
-/
def nextOperand (op : OperationPtr) (ctx : IRContext OpInfo)
    (inBounds : op.InBounds ctx := by grind) : OpOperandPtr :=
  .mk op (op.getNumOperands ctx (by grind))

@[grind =]
theorem nextOperand_eq_getOpOperand {op : OperationPtr} (hin : op.InBounds ctx) :
    op.nextOperand ctx hin = op.getOpOperand (op.getNumOperands ctx hin) := by
  rfl

def nextBlockOperand (op : OperationPtr) (ctx : IRContext OpInfo)
    (inBounds : op.InBounds ctx := by grind) : BlockOperandPtr :=
  .mk op (op.getNumSuccessors ctx (by grind))

@[grind =]
theorem nextBlockOperand_eq_getBlockOperand {op : OperationPtr} (hin : op.InBounds ctx) :
    op.nextBlockOperand ctx hin = op.getBlockOperand (op.getNumSuccessors ctx hin) := by
  rfl

def nextResult (op : OperationPtr) (ctx : IRContext OpInfo)
    (inBounds : op.InBounds ctx := by grind) : OpResultPtr :=
  .mk op (op.getNumResults ctx (by grind))

@[grind =]
theorem nextResult_eq_getResult {op : OperationPtr} (hin : op.InBounds ctx) :
    op.nextResult ctx hin = op.getResult (op.getNumResults ctx hin) := by
  rfl

def getNextOp (op : OperationPtr) (ctx : IRContext OpInfo) (inBounds : op.InBounds ctx := by grind) : Option OperationPtr :=
  (op.get ctx (by grind)).next

private theorem getNextOp_def {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getNextOp ctx hin = (op.get ctx hin).next := by rfl

def getPrevOp (op : OperationPtr) (ctx : IRContext OpInfo) (inBounds : op.InBounds ctx := by grind) : Option OperationPtr :=
  (op.get ctx (by grind)).prev

private theorem getPrevOp_def {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getPrevOp ctx hin = (op.get ctx hin).prev := by rfl

def getParent (op : OperationPtr) (ctx : IRContext OpInfo) (inBounds : op.InBounds ctx := by grind) : Option BlockPtr :=
  (op.get ctx (by grind)).parent

private theorem getParent_def (ptr : OperationPtr) (ctx : IRContext OpInfo)
    (hin : ptr.InBounds ctx) :
    ptr.getParent ctx hin = (ptr.get ctx hin).parent := rfl

def getAttributes (op : OperationPtr) (ctx : IRContext OpInfo) (inBounds : op.InBounds ctx := by grind) : DictionaryAttr :=
  (op.get ctx (by grind)).attrs

end OperationPtr

/-!
 OpOperandPtr accessors
-/

namespace OpOperandPtr

@[local grind]
def InBounds (operand : OpOperandPtr) (ctx : IRContext OpInfo) : Prop :=
  ∃ h, operand.index < (operand.op.get ctx h).operands.size

theorem inBounds_def : InBounds opr ctx ↔ ∃ h, opr.index < opr.op.getNumOperands ctx h := by
  rfl

@[grind →]
theorem operation_inBounds {operand : OpOperandPtr} (h : operand.InBounds ctx) :
    operand.op.InBounds ctx := by
  obtain ⟨hop, _⟩ := inBounds_def.mp h
  exact hop

@[grind .]
theorem InBounds_iff (operand : OpOperandPtr) (ctx : IRContext OpInfo)
    (hop : operand.op.InBounds ctx) :
    operand.index < operand.op.getNumOperands ctx →
    operand.InBounds ctx :=
  by grind [inBounds_def]

private def get (operand : OpOperandPtr) (ctx : IRContext OpInfo) (operandIn : operand.InBounds ctx := by grind) : OpOperand :=
  (operand.op.get ctx (by grind [InBounds])).operands[operand.index]'(by grind [InBounds, OperationPtr.getNumOperands])

private theorem get_eq_of_OperationPtr_get_eq {opr : OpOperandPtr}
    {hin : opr.InBounds ctx} {hin' : opr.InBounds ctx'}
    (hEq : opr.op.get ctx = opr.op.get ctx') : opr.get ctx hin = opr.get ctx' hin' := by
  grind [get]

def getNextUse (operand : OpOperandPtr) (ctx : IRContext OpInfo) (inBounds : operand.InBounds ctx := by grind) : Option OpOperandPtr :=
  (operand.get ctx (by grind)).nextUse

private theorem getNextUse_def {operand : OpOperandPtr} (hin : operand.InBounds ctx) :
    operand.getNextUse ctx hin = (operand.get ctx hin).nextUse := by rfl

def getBack (operand : OpOperandPtr) (ctx : IRContext OpInfo) (inBounds : operand.InBounds ctx := by grind) : OpOperandPtrPtr :=
  (operand.get ctx (by grind)).back

private theorem getBack_def {operand : OpOperandPtr} (hin : operand.InBounds ctx) :
    operand.getBack ctx hin = (operand.get ctx hin).back := by rfl

def getOwner (operand : OpOperandPtr) (ctx : IRContext OpInfo) (inBounds : operand.InBounds ctx := by grind) : OperationPtr :=
  (operand.get ctx (by grind)).owner

private theorem getOwner_def {operand : OpOperandPtr} (hin : operand.InBounds ctx) :
    operand.getOwner ctx hin = (operand.get ctx hin).owner := by rfl

def getValue (operand : OpOperandPtr) (ctx : IRContext OpInfo) (inBounds : operand.InBounds ctx := by grind) : ValuePtr :=
  (operand.get ctx (by grind)).value

private theorem getValue_def {operand : OpOperandPtr} (hin : operand.InBounds ctx) :
    operand.getValue ctx hin = (operand.get ctx hin).value := by rfl

theorem getValue_eq_getOperand_of_fields_eq {opr : OpOperandPtr}
    (hin : opr.InBounds ctx)
    (hIndex : opr.index = oprIndex) (hOp : opr.op = oprOp) :
    opr.getValue ctx hin = oprOp.getOperand ctx oprIndex (by grind)
      (by grind [OperationPtr.getNumOperands]) := by
  grind [OperationPtr.getOperand, getValue, get]

grind_pattern getValue_eq_getOperand_of_fields_eq =>
  opr.index, opr.op, opr.getValue ctx, oprOp.getOperand ctx oprIndex where
  guard opr.index = oprIndex
  guard opr.op = oprOp

end OpOperandPtr

@[grind =]
theorem OperationPtr.getOperand_eq_OpOperandPtr_get :
    OperationPtr.getOperand op ctx index opInBounds indexInBounds =
    (OperationPtr.getOpOperand op index).getValue ctx (by grind [OperationPtr.getOpOperand, OpOperandPtr.InBounds, OperationPtr.getNumOperands]) := by
  grind [OpOperandPtr.getValue, OpOperandPtr.get, OperationPtr.getOperand, OperationPtr.get, OperationPtr.getOpOperand]

/-!
 BlockOperandPtr accessors
-/

namespace BlockOperandPtr

@[local grind]
def InBounds (operand : BlockOperandPtr) (ctx : IRContext OpInfo) : Prop :=
  ∃ h, operand.index < (operand.op.get ctx h).blockOperands.size

theorem inBounds_def :
    InBounds opr ctx ↔ ∃ h, opr.index < opr.op.getNumSuccessors ctx h := by
  rfl

@[grind →]
theorem operation_inBounds {operand : BlockOperandPtr} (h : operand.InBounds ctx) :
    operand.op.InBounds ctx := by
  obtain ⟨hop, _⟩ := inBounds_def.mp h
  exact hop

@[grind .]
theorem inBounds_of_OperationPtr_inBounds {operand : BlockOperandPtr} {ctx : IRContext OpInfo}
    (hop : operand.op.InBounds ctx) :
    operand.index < operand.op.getNumSuccessors ctx →
    operand.InBounds ctx :=
  by grind [inBounds_def]

private def get (operand : BlockOperandPtr) (ctx : IRContext OpInfo) (operandIn : operand.InBounds ctx := by grind) : BlockOperand :=
  (operand.op.get ctx (by grind [InBounds])).blockOperands[operand.index]'(by grind [InBounds])

private theorem get_eq_of_OperationPtr_get_eq {opr : BlockOperandPtr}
    {hin : opr.InBounds ctx} {hin' : opr.InBounds ctx'}
    (hEq : opr.op.get ctx = opr.op.get ctx') : opr.get ctx hin = opr.get ctx' hin' := by
  grind [get]

def getNextUse (operand : BlockOperandPtr) (ctx : IRContext OpInfo) (inBounds : operand.InBounds ctx := by grind) : Option BlockOperandPtr :=
  (operand.get ctx inBounds).nextUse

private theorem getNextUse_def {operand : BlockOperandPtr} (hin : operand.InBounds ctx) :
    operand.getNextUse ctx hin = (operand.get ctx hin).nextUse := by rfl

def getBack (operand : BlockOperandPtr) (ctx : IRContext OpInfo) (inBounds : operand.InBounds ctx := by grind) : BlockOperandPtrPtr :=
  (operand.get ctx (by grind)).back

private theorem getBack_def {operand : BlockOperandPtr} (hin : operand.InBounds ctx) :
    operand.getBack ctx hin = (operand.get ctx hin).back := by rfl

def getOwner (operand : BlockOperandPtr) (ctx : IRContext OpInfo) (inBounds : operand.InBounds ctx := by grind) : OperationPtr :=
  (operand.get ctx (by grind)).owner

private theorem getOwner_def {operand : BlockOperandPtr} (hin : operand.InBounds ctx) :
    operand.getOwner ctx hin = (operand.get ctx hin).owner := by rfl

def getValue (operand : BlockOperandPtr) (ctx : IRContext OpInfo) (inBounds : operand.InBounds ctx := by grind) : BlockPtr :=
  (operand.get ctx (by grind)).value

private theorem getValue_def {operand : BlockOperandPtr} (hin : operand.InBounds ctx) :
    operand.getValue ctx hin = (operand.get ctx hin).value := by rfl

end BlockOperandPtr

@[grind =]
theorem OperationPtr.getSuccessor_eq_BlockOperandPtr_getValue {op : OperationPtr}
    (hop : op.InBounds ctx) (hi : index < op.getNumSuccessors ctx hop) :
    op.getSuccessor ctx index hop hi =
      (BlockOperandPtr.mk op index).getValue ctx (by grind) := by
  grind [getSuccessor, BlockOperandPtr.getValue, BlockOperandPtr.get]

/-!
 OpResultPtr accessors
-/

namespace OpResultPtr

@[local grind]
def InBounds (result : OpResultPtr) (ctx : IRContext OpInfo) : Prop :=
  ∃ h, result.index < (result.op.get ctx h).results.size

theorem inBounds_def : InBounds res ctx ↔ ∃ h, res.index < res.op.getNumResults ctx h := by
  rfl

@[grind →]
theorem operation_inBounds {result : OpResultPtr} (h : result.InBounds ctx) :
    result.op.InBounds ctx := by
  obtain ⟨hop, _⟩ := inBounds_def.mp h
  exact hop

@[grind .]
theorem inBounds_OperationPtr_getNumResults (result : OpResultPtr) (ctx : IRContext OpInfo) (h : result.InBounds ctx) {hCount_result_op : OperationPtr.InBounds result.op ctx} :
    result.index < result.op.getNumResults ctx := by
  simp [OperationPtr.getNumResults]
  grind [OperationPtr.get]

@[grind .]
theorem inBounds_of {result : OpResultPtr} (hop : result.op.InBounds ctx) :
    result.index < result.op.getNumResults ctx →
    result.InBounds ctx :=
  by grind [InBounds, OperationPtr.getNumResults]

private def get (result : OpResultPtr) (ctx : IRContext OpInfo) (resultIn : result.InBounds ctx := by grind) : OpResult :=
  (result.op.get ctx (by grind [InBounds])).results[result.index]'(by grind [InBounds])

private theorem get_eq_of_OperationPtr_get_eq {res : OpResultPtr}
    {hin : res.InBounds ctx} {hin' : res.InBounds ctx'}
    (hEq : res.op.get ctx = res.op.get ctx') : res.get ctx hin = res.get ctx' hin' := by
  grind [get]

def getType (result : OpResultPtr) (ctx : IRContext OpInfo) (inBounds : result.InBounds ctx := by grind) : TypeAttr :=
  (result.get ctx (by grind)).type

private theorem getType_def {result : OpResultPtr} (hin : result.InBounds ctx) :
    result.getType ctx hin = (result.get ctx hin).type := by rfl

def getFirstUse (result : OpResultPtr) (ctx : IRContext OpInfo) (inBounds : result.InBounds ctx := by grind) : Option OpOperandPtr :=
  (result.get ctx (by grind)).firstUse

private theorem getFirstUse_def {result : OpResultPtr} (hin : result.InBounds ctx) :
    result.getFirstUse ctx hin = (result.get ctx hin).firstUse := by rfl

def getOwner (result : OpResultPtr) (ctx : IRContext OpInfo) (inBounds : result.InBounds ctx := by grind) : OperationPtr :=
  (result.get ctx (by grind)).owner

private theorem getOwner_def {result : OpResultPtr} (hin : result.InBounds ctx) :
    result.getOwner ctx hin = (result.get ctx hin).owner := by rfl

def getIndex (result : OpResultPtr) (ctx : IRContext OpInfo) (inBounds : result.InBounds ctx := by grind) : Nat :=
  (result.get ctx (by grind)).index

private theorem getIndex_def {result : OpResultPtr} (hin : result.InBounds ctx) :
    result.getIndex ctx hin = (result.get ctx hin).index := by rfl

end OpResultPtr

/-!
 BlockPtr accessors
-/

namespace BlockPtr

def InBounds (block : BlockPtr) (ctx : IRContext OpInfo) : Prop :=
  block ∈ ctx.blocks

theorem inBounds_def : InBounds block ctx ↔ block ∈ ctx.blocks := by rfl

@[grind →]
theorem id_lt_nextID {block : BlockPtr} (h : block.InBounds ctx) : block.id < ctx.nextID :=
  ctx.idsLt.2.1 block h

private def get (ptr : BlockPtr) (ctx : IRContext OpInfo) (inBounds : ptr.InBounds ctx := by grind) : Block :=
  ctx.blocks[ptr]'(by unfold InBounds at inBounds; grind)

def getNumArguments (block : BlockPtr) (ctx : IRContext OpInfo) (inBounds : block.InBounds ctx := by grind) : Nat :=
  (block.get ctx (by grind)).arguments.size

def getArgument (block : BlockPtr) (index : Nat) : BlockArgumentPtr :=
  { block := block, index := index }

theorem getArgument_def {block : BlockPtr} {index : Nat} :
    getArgument block index = ⟨block, index⟩ := by rfl

@[simp, grind =]
theorem getArgument_index {block : BlockPtr} {index : Nat} :
    (getArgument block index).index = index := by
  grind [getArgument]

@[simp, grind =]
theorem getArgument_block {block : BlockPtr} {index : Nat} :
    (getArgument block index).block = block := by
  grind [getArgument]

@[simp, grind =]
theorem getArgument_block_index {blockArg : BlockArgumentPtr} :
    (blockArg.block.getArgument blockArg.index) = blockArg := by
  cases blockArg; grind [getArgument]

def getArguments (block : BlockPtr) (ctx : IRContext OpInfo)
  (inBounds : block.InBounds ctx := by grind) : Array ValuePtr :=
  Array.map (fun i => block.getArgument i) (Array.range (block.getNumArguments ctx inBounds))

@[simp, grind =]
theorem getArguments.mem_iff_exists_index {block : BlockPtr} {hop : block.InBounds ctx} :
    value ∈ block.getArguments ctx hop ↔
      ∃ index, index < block.getNumArguments ctx hop ∧ value = block.getArgument index := by
  simp only [getArguments, Array.mem_map, Array.mem_range]
  grind

@[simp, grind =]
theorem getArguments.size_eq_getNumArguments {block : BlockPtr} {hop : block.InBounds ctx} :
    (block.getArguments ctx hop).size = block.getNumArguments ctx hop := by
  simp only [getArguments, Array.size_map, Array.size_range]

@[simp, grind =]
theorem getArguments.getElem_eq_getArgument {block : BlockPtr} {hop : block.InBounds ctx}
    (hi : index < (block.getArguments ctx hop).size) :
    (block.getArguments ctx hop)[index] = block.getArgument index := by
  simp only [getArguments, Array.getElem_map, Array.getElem_range]

@[simp, grind =]
theorem getArguments.mem_getArgument_iff {block : BlockPtr} {hop : block.InBounds ctx} :
    (block.getArgument index : ValuePtr) ∈ block.getArguments ctx hop ↔
      index < block.getNumArguments ctx hop := by
  grind [getArguments, getArgument, Array.mem_map, Array.mem_range]

def getArgumentTypes (block : BlockPtr) (ctx : IRContext OpInfo)
    (inBounds : block.InBounds ctx := by grind) : Array TypeAttr :=
  (block.get ctx).arguments.map (·.type)

@[simp, grind =]
theorem getArgumentTypes_size {block : BlockPtr} (hblock : block.InBounds ctx) :
    (block.getArgumentTypes ctx hblock).size = block.getNumArguments ctx hblock := by
  simp [getArgumentTypes, getNumArguments]

def nextArgument (block : BlockPtr) (ctx : IRContext OpInfo)
    (inBounds: block.InBounds ctx := by grind) : BlockArgumentPtr :=
  getArgument block (block.getNumArguments ctx (by grind))

@[grind =]
theorem nextArgument_eq_getArgument {block : BlockPtr} (hin : block.InBounds ctx) :
    block.nextArgument ctx hin = getArgument block (block.getNumArguments ctx hin) := by
  rfl

def getParent (block : BlockPtr) (ctx : IRContext OpInfo) (inBounds : block.InBounds ctx := by grind) : Option RegionPtr :=
  (block.get ctx (by grind)).parent

private theorem getParent_def (ptr : BlockPtr) (ctx : IRContext OpInfo)
    (hin : ptr.InBounds ctx) :
    ptr.getParent ctx hin = (ptr.get ctx hin).parent := rfl

def getFirstUse (block : BlockPtr) (ctx : IRContext OpInfo) (inBounds : block.InBounds ctx := by grind) : Option BlockOperandPtr :=
  (block.get ctx (by grind)).firstUse

private theorem getFirstUse_def {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getFirstUse ctx hin = (block.get ctx hin).firstUse := by rfl

/--
Returns true if some terminator branches to the block.
-/
def hasPredecessor (block : BlockPtr) (ctx : IRContext OpInfo)
    (blockIn : block.InBounds ctx := by grind) : Bool :=
  (block.getFirstUse ctx (by grind)).isSome

theorem hasPredecessor_def {block : BlockPtr} (blockIn : block.InBounds ctx) :
    block.hasPredecessor ctx = (block.getFirstUse ctx).isSome := by
  rfl

/--
Returns true if some terminator branches to the block.
-/
def getFirstOp (block : BlockPtr) (ctx : IRContext OpInfo) (inBounds : block.InBounds ctx := by grind) : Option OperationPtr :=
  (block.get ctx (by grind)).firstOp

private theorem getFirstOp_def {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getFirstOp ctx hin = (block.get ctx hin).firstOp := by rfl

def getLastOp (block : BlockPtr) (ctx : IRContext OpInfo) (inBounds : block.InBounds ctx := by grind) : Option OperationPtr :=
  (block.get ctx (by grind)).lastOp

private theorem getLastOp_def {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getLastOp ctx hin = (block.get ctx hin).lastOp := by rfl

def getNextBlock (block : BlockPtr) (ctx : IRContext OpInfo) (inBounds : block.InBounds ctx := by grind) : Option BlockPtr :=
  (block.get ctx (by grind)).next

private theorem getNextBlock_def {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getNextBlock ctx hin = (block.get ctx hin).next := by rfl

def getPrevBlock (block : BlockPtr) (ctx : IRContext OpInfo) (inBounds : block.InBounds ctx := by grind) : Option BlockPtr :=
  (block.get ctx (by grind)).prev

private theorem getPrevBlock_def {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getPrevBlock ctx hin = (block.get ctx hin).prev := by rfl

end BlockPtr

/-!
 BlockArgumentPtr accessors
-/

namespace BlockArgumentPtr

@[local grind]
def InBounds (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) : Prop :=
  ∃ h, arg.index < (arg.block.get ctx h).arguments.size

theorem inBounds_def : InBounds arg ctx ↔ ∃ h, arg.index < arg.block.getNumArguments ctx h := by
  rfl

@[grind .]
theorem InBounds_iff (arg : BlockArgumentPtr) (ctx : IRContext OpInfo)
    (hblock : arg.block.InBounds ctx) :
    arg.index < arg.block.getNumArguments ctx →
    arg.InBounds ctx :=
  by grind [inBounds_def]

private def get (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) (argIn : arg.InBounds ctx := by grind) : BlockArgument :=
  (arg.block.get ctx (by grind [InBounds])).arguments[arg.index]'(by grind [InBounds])

private theorem get_eq_of_BlockPtr_get_eq {arg : BlockArgumentPtr}
    {hin : arg.InBounds ctx} {hin' : arg.InBounds ctx'}
    (hEq : arg.block.get ctx = arg.block.get ctx') : arg.get ctx hin = arg.get ctx' hin' := by
  grind [get]

theorem exists_blockArgument_of_mem_getArguments {bl : BlockPtr} {hbl : bl.InBounds ctx} :
    value ∈ bl.getArguments ctx hbl →
    ∃ blockArg, value = .blockArgument blockArg := by
  grind [BlockPtr.getArguments]

theorem block_of_mem_getArguments {blockArg : BlockArgumentPtr} (blockArgIn : blockArg.InBounds ctx)
    (hbl : bl.InBounds ctx) :
    blockArg.block = bl ↔
    (ValuePtr.blockArgument blockArg) ∈ bl.getArguments ctx hbl := by
  simp only [BlockPtr.getArguments]
  simp only [Array.mem_map, Array.mem_range, ValuePtr.blockArgument.injEq]
  constructor
  · intro
    exists blockArg.index
    grind [BlockPtr.getNumArguments, BlockArgumentPtr.InBounds]
  · grind [BlockPtr.getArgument]

def getType (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) (inBounds : arg.InBounds ctx := by grind) : TypeAttr :=
  (arg.get ctx (by grind)).type

private theorem getType_def {arg : BlockArgumentPtr} (hin : arg.InBounds ctx) :
    arg.getType ctx hin = (arg.get ctx hin).type := by rfl

def getFirstUse (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) (inBounds : arg.InBounds ctx := by grind) : Option OpOperandPtr :=
  (arg.get ctx (by grind)).firstUse

private theorem getFirstUse_def {arg : BlockArgumentPtr} (hin : arg.InBounds ctx) :
    arg.getFirstUse ctx hin = (arg.get ctx hin).firstUse := by rfl

def getIndex (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) (inBounds : arg.InBounds ctx := by grind) : Nat :=
  (arg.get ctx (by grind)).index

private theorem getIndex_def {arg : BlockArgumentPtr} (hin : arg.InBounds ctx) :
    arg.getIndex ctx hin = (arg.get ctx hin).index := by rfl

def getLoc (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) (inBounds : arg.InBounds ctx := by grind) : Location :=
  (arg.get ctx (by grind)).loc

def getOwner (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) (inBounds : arg.InBounds ctx := by grind) : BlockPtr :=
  (arg.get ctx (by grind)).owner

private theorem getOwner_def {arg : BlockArgumentPtr} (hin : arg.InBounds ctx) :
    arg.getOwner ctx hin = (arg.get ctx hin).owner := by rfl

end BlockArgumentPtr

/-!
 ValuePtr accessors
-/

namespace ValuePtr

inductive InBounds : ValuePtr → IRContext OpInfo → Prop
| op_result ptr ctx : ptr.InBounds ctx → (opResult ptr).InBounds ctx
| block_argument ptr ctx : ptr.InBounds ctx → (blockArgument ptr).InBounds ctx

@[simp, grind=]
theorem inBounds_opResult (ptr : OpResultPtr) (ctx : IRContext OpInfo) :
    (opResult ptr).InBounds ctx ↔ ptr.InBounds ctx := by
  grind [InBounds]

@[simp, grind=]
theorem inBounds_blockArg (ptr : BlockArgumentPtr) (ctx : IRContext OpInfo) :
    (blockArgument ptr).InBounds ctx ↔ ptr.InBounds ctx := by
  grind [InBounds]

def getType (arg : ValuePtr) (ctx : IRContext OpInfo) (argIn : arg.InBounds ctx := by grind) : TypeAttr :=
  match arg with
  | opResult ptr => ptr.getType ctx (by grind)
  | blockArgument ptr => ptr.getType ctx (by grind)

@[simp, grind =]
theorem getType_opResult {ptr : OpResultPtr} {ctx : IRContext OpInfo} {h : (opResult ptr).InBounds ctx} :
    (opResult ptr).getType ctx = ptr.getType ctx (by grind) := by
  grind [getType]

@[simp, grind =]
theorem getType_blockArgument {ptr : BlockArgumentPtr} {ctx : IRContext OpInfo} {h : (blockArgument ptr).InBounds ctx} :
    (blockArgument ptr).getType ctx = ptr.getType ctx (by grind) := by
  grind [getType]

def getFirstUse (arg : ValuePtr) (ctx : IRContext OpInfo) (argIn : arg.InBounds ctx := by grind) : Option OpOperandPtr :=
  match arg with
  | opResult ptr => ptr.getFirstUse ctx
  | blockArgument ptr => ptr.getFirstUse ctx

@[simp, grind =]
theorem getFirstUse_opResult_eq {res : OpResultPtr} {ctx : IRContext OpInfo} {h : res.InBounds ctx} :
    (opResult res).getFirstUse ctx = res.getFirstUse ctx := by
  grind [getFirstUse]

@[simp, grind =]
theorem getFirstUse_blockArgument_eq {ba : BlockArgumentPtr} {ctx : IRContext OpInfo} {h : ba.InBounds ctx} :
    (blockArgument ba).getFirstUse ctx = ba.getFirstUse ctx := by
  grind [getFirstUse]

def definingOp? (value : ValuePtr) : Option OperationPtr :=
  match value with
  | opResult ptr => some ptr.op
  | blockArgument _ => none

@[simp, grind =]
theorem definingOp?_opResult :
    (opResult res).definingOp? = some res.op := by
  grind [definingOp?]

@[simp, grind =]
theorem definingOp?_blockArgument :
    (blockArgument ba).definingOp? = none := by
  grind [definingOp?]

@[grind =]
theorem definingOp?_eq_some_iff {value : ValuePtr} :
    value.definingOp? = some op ↔
    ∃ opRes, value = opResult opRes ∧ opRes.op = op := by
  grind [definingOp?, cases ValuePtr]

@[grind =]
theorem definingOp?_eq_none_iff {value : ValuePtr} :
    value.definingOp? = none ↔
    ∃ blockArg, value = blockArgument blockArg := by
  grind [definingOp?, cases ValuePtr]

/--
Returns true if the value has any uses.
-/
@[expose]
def hasUses (value : ValuePtr) (ctx : IRContext OpInfo) (valueIn : value.InBounds ctx := by grind) : Bool :=
  (value.getFirstUse ctx (by grind)).isSome

theorem hasUses_def {value : ValuePtr} (valueIn : value.InBounds ctx) :
    value.hasUses ctx valueIn = (value.getFirstUse ctx valueIn).isSome := by
  rfl

end ValuePtr

namespace OperationPtr

/-- Reading a certified result array preserves result validity. -/
@[grind →]
theorem getResults_mem_inBounds {op : OperationPtr} (hop : op.InBounds ctx)
    (value : ValuePtr) (hmem : value ∈ op.getResults ctx hop) : value.InBounds ctx := by
  grind [getResults, Array.mem_map, Array.mem_range, OpResultPtr.inBounds_def]

/-- A result-type read agrees with the type of the corresponding certified result. -/
@[grind =]
theorem getResultTypes.getElem_eq {op : OperationPtr} (hop : op.InBounds ctx)
    (hi : index < (op.getResultTypes ctx hop).size) :
    (op.getResultTypes ctx hop)[index] = (op.getResult index).getType ctx (by grind) := by
  grind [getResultTypes, getResult, OpResultPtr.getType, OpResultPtr.get]

end OperationPtr

/-!
  OpOperandPtrPtr accessors
-/

namespace OpOperandPtrPtr

inductive InBounds (ctx : IRContext OpInfo) : OpOperandPtrPtr → Prop
  | operandNextUseInBounds ptr : ptr.InBounds ctx → (operandNextUse ptr).InBounds ctx
  | valueFirstUseInBounds ptr : ptr.InBounds ctx → (valueFirstUse ptr).InBounds ctx

@[simp, grind=]
theorem inBounds_operandNextUse (ptr : OpOperandPtr) (ctx : IRContext OpInfo) :
    (operandNextUse ptr).InBounds ctx ↔ ptr.InBounds ctx := by
  grind [InBounds]

@[simp, grind=]
theorem inBounds_valueFirstUse (ptr : ValuePtr) (ctx : IRContext OpInfo) :
    (valueFirstUse ptr).InBounds ctx ↔ ptr.InBounds ctx := by
  grind [InBounds]

def get (ptrPtr : OpOperandPtrPtr) (ctx : IRContext OpInfo) (ptrPtrIn : ptrPtr.InBounds ctx := by grind) : Option OpOperandPtr :=
  match ptrPtr with
  | operandNextUse ptr => ptr.getNextUse ctx
  | valueFirstUse val => val.getFirstUse ctx (by grind)

@[simp, grind =]
theorem get_operandNextUse_eq {ptr : OpOperandPtr} {ctx : IRContext OpInfo} {ptrIn : ptr.InBounds ctx} :
    (operandNextUse ptr).get ctx (by grind) = ptr.getNextUse ctx := by
  grind [get]

@[simp, grind =]
theorem get_valueFirstUse_eq {ptr : ValuePtr} {ctx : IRContext OpInfo} {ptrIn : ptr.InBounds ctx} :
    (valueFirstUse ptr).get ctx (by grind) = ptr.getFirstUse ctx := by
  grind [get]

end OpOperandPtrPtr

/-!
  RegionPtr accessors
-/

namespace RegionPtr

def InBounds (region : RegionPtr) (ctx : IRContext OpInfo) : Prop :=
  region ∈ ctx.regions

theorem inBounds_def : region.InBounds ctx ↔ region ∈ ctx.regions := by rfl

@[grind →]
theorem id_lt_nextID {region : RegionPtr} (h : region.InBounds ctx) : region.id < ctx.nextID :=
  ctx.idsLt.2.2 region h

private def get (ptr : RegionPtr) (ctx : IRContext OpInfo) (inBounds : ptr.InBounds ctx := by grind) : Region :=
  ctx.regions[ptr]'(by unfold InBounds at inBounds; grind)

def getParent (region : RegionPtr) (ctx : IRContext OpInfo) (inBounds : region.InBounds ctx := by grind) : Option OperationPtr :=
  (region.get ctx (by grind)).parent

private theorem getParent_def (ptr : RegionPtr) (ctx : IRContext OpInfo)
    (hin : ptr.InBounds ctx) :
    ptr.getParent ctx hin = (ptr.get ctx hin).parent := rfl

def getFirstBlock (region : RegionPtr) (ctx : IRContext OpInfo) (inBounds : region.InBounds ctx := by grind) : Option BlockPtr :=
  (region.get ctx (by grind)).firstBlock

private theorem getFirstBlock_def {region : RegionPtr} (hin : region.InBounds ctx) :
    region.getFirstBlock ctx hin = (region.get ctx hin).firstBlock := by rfl

def getLastBlock (region : RegionPtr) (ctx : IRContext OpInfo) (inBounds : region.InBounds ctx := by grind) : Option BlockPtr :=
  (region.get ctx (by grind)).lastBlock

private theorem getLastBlock_def {region : RegionPtr} (hin : region.InBounds ctx) :
    region.getLastBlock ctx hin = (region.get ctx hin).lastBlock := by rfl

end RegionPtr

/-!
  BlockOperandPtrPtr accessors
-/

namespace BlockOperandPtrPtr

@[local grind]
inductive InBounds (ctx : IRContext OpInfo) : BlockOperandPtrPtr → Prop
  | blockOperandNextUseInBounds ptr : ptr.InBounds ctx → (blockOperandNextUse ptr).InBounds ctx
  | blockFirstUseInBounds ptr : ptr.InBounds ctx → (blockFirstUse ptr).InBounds ctx

@[simp, grind=]
theorem inBounds_operandNextUse (ptr : BlockOperandPtr) (ctx : IRContext OpInfo) :
    (blockOperandNextUse ptr).InBounds ctx ↔ ptr.InBounds ctx := by
  grind

@[simp, grind=]
theorem inBounds_valueFirstUse (ptr : BlockPtr) (ctx : IRContext OpInfo) :
    (blockFirstUse ptr).InBounds ctx ↔ ptr.InBounds ctx := by
  grind

def get (ptrPtr : BlockOperandPtrPtr) (ctx : IRContext OpInfo) (ptrPtrIn : ptrPtr.InBounds ctx := by grind) : Option BlockOperandPtr :=
  match ptrPtr with
  | blockOperandNextUse ptr => ptr.getNextUse ctx
  | blockFirstUse val => val.getFirstUse ctx (by grind)

end BlockOperandPtrPtr

namespace OperationPtr

/-- Logical parent-region relation. Its witnesses certify both reads; executable
queries use `getParentRegion`, which also certifies the returned region. -/
@[expose]
def ParentRegion (op : OperationPtr) (region : RegionPtr) (ctx : IRContext OpInfo) : Prop :=
  ∃ (hop : op.InBounds ctx) (block : BlockPtr) (hblock : block.InBounds ctx),
    op.getParent ctx hop = some block ∧ block.getParent ctx hblock = some region

@[grind =]
theorem parentRegion_iff_parent_links {op : OperationPtr} :
    op.ParentRegion region ctx ↔
      ∃ (hop : op.InBounds ctx) (block : BlockPtr) (hblock : block.InBounds ctx),
        op.getParent ctx hop = some block ∧ block.getParent ctx hblock = some region := by
  rfl

@[grind →]
theorem parentRegion_of_parent_links {op : OperationPtr}
    {hop : op.InBounds ctx} {hblock : block.InBounds ctx}
    (hp : op.getParent ctx hop = some block) (hr : block.getParent ctx hblock = some region) :
    op.ParentRegion region ctx :=
  ⟨hop, block, hblock, hp, hr⟩

@[grind →]
theorem ParentRegion.unique {op : OperationPtr}
    (first : op.ParentRegion region ctx) (second : op.ParentRegion region' ctx) :
    region = region' := by
  grind [parentRegion_iff_parent_links]

@[grind →]
theorem ParentRegion.inBounds {op : OperationPtr} (parent : op.ParentRegion region ctx) :
    op.InBounds ctx := by
  obtain ⟨hop, _⟩ := parent
  exact hop

def hasUses.loop (op : OperationPtr) (ctx : IRContext OpInfo) (index : Nat)
    (opIn : op.InBounds ctx := by grind)
    (hresult : index < op.getNumResults ctx := by grind) : Bool :=
  if ((op.getResult index).getFirstUse ctx).isSome then
    true
  else
    match index with
    | 0 => false
    | index' + 1 => hasUses.loop op ctx index'

def hasUses (op : OperationPtr) (ctx : IRContext OpInfo) (opIn : op.InBounds ctx := by grind) : Bool :=
  let numResults := op.getNumResults ctx
  if h : numResults = 0 then
    false
  else
    hasUses.loop op ctx (numResults - 1)

theorem hasUses.loop_eq_true_iff {op : OperationPtr} {index : Nat}
    (hop : op.InBounds ctx) (hi : index < op.getNumResults ctx hop) :
    hasUses.loop op ctx index hop hi = true ↔
    ∃ index', ∃ hle : index' ≤ index,
      (ValuePtr.opResult (op.getResult index')).hasUses ctx := by
  induction index <;> grind [hasUses.loop, ValuePtr.hasUses]

theorem hasUses_eq_true_iff_hasUses_getResult {op : OperationPtr} (hop : op.InBounds ctx) :
    op.hasUses ctx hop = true ↔
    ∃ index, ∃ hi : index < op.getNumResults ctx hop,
      (ValuePtr.opResult (op.getResult index)).hasUses ctx := by
  grind [hasUses, hasUses.loop_eq_true_iff]

theorem hasUses_eq_false_iff_hasUses_getResult_eq_false {op : OperationPtr} (hop : op.InBounds ctx) :
    op.hasUses ctx hop = false ↔
    ∀ index (hi : index < op.getNumResults ctx hop),
      (ValuePtr.opResult (op.getResult index)).hasUses ctx = false := by
  grind [hasUses_eq_true_iff_hasUses_getResult]

theorem hasUses_eq_false_iff_hasUses_opResult_eq_false {op : OperationPtr}
    (inBounds : op.InBounds ctx) :
    (op.hasUses ctx inBounds = false ↔
    ∀ (opResult : OpResultPtr) (hr : opResult.InBounds ctx),
      opResult.op = op → (opResult : ValuePtr).hasUses ctx = false) := by
  simp [hasUses_eq_false_iff_hasUses_getResult_eq_false]
  grind [OpResultPtr.inBounds_def, getResult, cases OpResultPtr]

end OperationPtr

/-- `ops` is a contiguous chain of operations in a block `parent` in context `ctx`: each operation's
`.next` field points to the following operation in the list, and each operation's `.parent` field
points to `parent`. -/
@[expose]
def BlockPtr.OpChainSlice (ctx : IRContext OpInfo) (parent : BlockPtr) : List OperationPtr → Prop
  | [] => True
  | a :: l =>
    ∃ ha : a.InBounds ctx,
    a.getParent ctx = some parent ∧
    (∀ b, l.head? = some b → a.getNextOp ctx ha = some b) ∧
    BlockPtr.OpChainSlice ctx parent l

namespace BlockPtr.OpChainSlice

/-- All operations in an operation chain slice are in bounds. -/
@[grind →]
theorem inBounds_of_mem {ctx : IRContext OpInfo} {parent : BlockPtr} {ops : List OperationPtr}
    (h : BlockPtr.OpChainSlice ctx parent ops) :
    ∀ op, op ∈ ops → op.InBounds ctx := by
  induction ops <;> simp [BlockPtr.OpChainSlice] at h <;> grind

/-- All operations in an operation chain slice have the expected parent. -/
@[grind →]
theorem parent_of_mem {ctx : IRContext OpInfo} {parent : BlockPtr} {ops : List OperationPtr}
    (h : BlockPtr.OpChainSlice ctx parent ops) :
    ∀ op (hmem : op ∈ ops), op.getParent ctx (inBounds_of_mem h op hmem) = some parent := by
  induction ops <;> simp [BlockPtr.OpChainSlice] at h <;> grind

/-- The empty list is always an operation chain slice. -/
@[simp, grind .]
theorem nil {ctx : IRContext OpInfo} {parent : BlockPtr} :
    BlockPtr.OpChainSlice ctx parent [] := by
  simp [BlockPtr.OpChainSlice]

/-- An `head :: tail` list is an operation chain slice iff the tail is an operation chain slice,
and the head is in bounds, has the same parent, and points to the tail. -/
theorem cons_iff {ctx : IRContext OpInfo} {parent : BlockPtr} {head : OperationPtr} {tail : List OperationPtr} :
    BlockPtr.OpChainSlice ctx parent (head :: tail) ↔
    (∃ hHead : head.InBounds ctx,
    head.getParent ctx = some parent ∧
    (∀ b, tail.head? = some b → head.getNextOp ctx hHead = some b) ∧
    BlockPtr.OpChainSlice ctx parent tail) := by
  simp [BlockPtr.OpChainSlice]

end BlockPtr.OpChainSlice

/-- A CFG edge, witnessed by an allocated source block and terminator operation. -/
@[expose]
def BlockPtr.IsSuccessor (block successor : BlockPtr) (ctx : IRContext OpInfo) : Prop :=
  ∃ hblock : block.InBounds ctx, ∃ term,
    block.getLastOp ctx hblock = some term ∧
    ∃ hterm : term.InBounds ctx, successor ∈ term.getSuccessors ctx hterm

/--
  Run a function on all operations in the context.
  In particular, the function provides a proof that the operation pointer is in bounds.
-/
def IRContext.forOpsDepM (ctx : IRContext OpInfo) {m : Type w → Type w'} [Monad m]
    (p : ∀ (op : OperationPtr), op.InBounds ctx → m PUnit) : m PUnit :=
  ctx.operations.forKeysDepM (fun opPtr h => p opPtr (by grind [OperationPtr.InBounds]))

/--
  Run a function on all blocks in the context, providing each callback with a
  proof that the block pointer is in bounds.
-/
def IRContext.forBlocksDepM (ctx : IRContext OpInfo) {m : Type w → Type w'} [Monad m]
    (p : ∀ (block : BlockPtr), block.InBounds ctx → m PUnit) : m PUnit :=
  ctx.blocks.forKeysDepM (fun blockPtr h => p blockPtr (by grind [BlockPtr.InBounds]))

/-- A `forOpsDepM` in `Except` that succeeds ran its body successfully on every operation. -/
theorem IRContext.forOpsDepM_except_ok {ctx : IRContext OpInfo} {ε : Type}
    {p : ∀ (op : OperationPtr), op.InBounds ctx → Except ε PUnit}
    (h : ctx.forOpsDepM p = .ok ⟨⟩) (op : OperationPtr) (opIn : op.InBounds ctx) :
    p op opIn = .ok ⟨⟩ :=
  Std.HashMap.forKeysDepM_except_ok (f := fun opPtr h => p opPtr (by grind [OperationPtr.InBounds]))
    h op (by grind [OperationPtr.InBounds])

/-- A `forBlocksDepM` in `Except` that succeeds ran its body successfully on every block. -/
theorem IRContext.forBlocksDepM_except_ok {ctx : IRContext OpInfo} {ε : Type}
    {p : ∀ (block : BlockPtr), block.InBounds ctx → Except ε PUnit}
    (h : ctx.forBlocksDepM p = .ok ⟨⟩) (block : BlockPtr) (blockIn : block.InBounds ctx) :
    p block blockIn = .ok ⟨⟩ :=
  Std.HashMap.forKeysDepM_except_ok (f := fun blockPtr h => p blockPtr (by grind [BlockPtr.InBounds]))
    h block (by grind [BlockPtr.InBounds])

/-! Generic pointers -/

inductive GenericPtr where
| block (ptr : BlockPtr)
| operation (ptr : OperationPtr)
| opResult (ptr : OpResultPtr)
| opOperand (ptr : OpOperandPtr)
| blockOperand (ptr : BlockOperandPtr)
| blockOperandPtr (ptr : BlockOperandPtrPtr)
| blockArgument (ptr : BlockArgumentPtr)
| region (ptr : RegionPtr)
| value (ptr : ValuePtr)
| opOperandPtr (ptr : OpOperandPtrPtr)

namespace GenericPtr

def InBounds (ptr : GenericPtr) (ctx : IRContext OpInfo) : Prop :=
  match ptr with
  | block ptr => ptr.InBounds ctx
  | operation ptr => ptr.InBounds ctx
  | opResult ptr => ptr.InBounds ctx
  | opOperand ptr => ptr.InBounds ctx
  | blockOperand ptr => ptr.InBounds ctx
  | blockOperandPtr ptr => ptr.InBounds ctx
  | blockArgument ptr => ptr.InBounds ctx
  | region ptr => ptr.InBounds ctx
  | value ptr => ptr.InBounds ctx
  | opOperandPtr ptr => ptr.InBounds ctx

section generic_ptr

variable {ctx : IRContext OpInfo}

@[simp, grind =, grind =_] theorem iff_block (ptr : BlockPtr) : (block ptr).InBounds ctx ↔ ptr.InBounds ctx := by
  grind [InBounds]
@[simp, grind =, grind =_] theorem iff_operation (ptr : OperationPtr) : (operation ptr).InBounds ctx ↔ ptr.InBounds ctx := by grind [InBounds]
@[simp, grind =, grind =_] theorem iff_result (ptr : OpResultPtr) : (opResult ptr).InBounds ctx ↔ ptr.InBounds ctx := by grind [InBounds]
@[simp, grind =, grind =_] theorem iff_opOperand (ptr : OpOperandPtr) : (opOperand ptr).InBounds ctx ↔ ptr.InBounds ctx := by grind [InBounds]
@[simp, grind =, grind =_] theorem iff_blockOperand (ptr : BlockOperandPtr) : (blockOperand ptr).InBounds ctx ↔ ptr.InBounds ctx := by grind [InBounds]
@[simp, grind =, grind =_] theorem iff_blockOperandPtr (ptr : BlockOperandPtrPtr) : (blockOperandPtr ptr).InBounds ctx ↔ ptr.InBounds ctx := by grind [InBounds]
@[simp, grind =, grind =_] theorem iff_blockArgument (ptr : BlockArgumentPtr) : (blockArgument ptr).InBounds ctx ↔ ptr.InBounds ctx := by grind [InBounds]
@[simp, grind =, grind =_] theorem iff_region (ptr : RegionPtr) : (region ptr).InBounds ctx ↔ ptr.InBounds ctx := by grind [InBounds]
@[simp, grind =, grind =_] theorem iff_value (ptr : ValuePtr) : (value ptr).InBounds ctx ↔ ptr.InBounds ctx := by grind [InBounds]
@[simp, grind =, grind =_] theorem iff_opOperandPtr (ptr : OpOperandPtrPtr) : (opOperandPtr ptr).InBounds ctx ↔ ptr.InBounds ctx := by grind [InBounds]

end generic_ptr
end GenericPtr

/-- Enumerate operations together with erased allocation certificates. -/
def IRContext.operationPtrs (ctx : IRContext OpInfo) : Array {op : OperationPtr // op.InBounds ctx} :=
  ctx.operations.keys.toArray.attach.map fun ⟨op, hop⟩ =>
    ⟨op, by grind [OperationPtr.InBounds]⟩

/-- Enumerate the operand slots of a known operation with erased bounds certificates. -/
def OperationPtr.operandPtrs (op : OperationPtr) (ctx : IRContext OpInfo) (hop : op.InBounds ctx) :
    Array {operand : OpOperandPtr // operand.InBounds ctx} :=
  (op.getOpOperands ctx hop).attach.map fun ⟨operand, hmem⟩ =>
    ⟨operand, by grind [OperationPtr.getOpOperands, Array.mem_map,
      Array.mem_range, OpOperandPtr.inBounds_def]⟩

/-- Enumerate the arguments of a known block with erased bounds certificates. -/
def BlockPtr.argumentPtrs (block : BlockPtr) (ctx : IRContext OpInfo) (hblock : block.InBounds ctx) :
    Array {value : ValuePtr // value.InBounds ctx} :=
  (block.getArguments ctx hblock).attach.map fun ⟨value, hmem⟩ =>
    ⟨value, by grind [BlockPtr.getArguments.mem_iff_exists_index, BlockArgumentPtr.inBounds_def]⟩

@[simp, grind =]
theorem BlockPtr.argumentPtrs_size (block : BlockPtr) (ctx : IRContext OpInfo)
    (hblock : block.InBounds ctx) :
    (block.argumentPtrs ctx hblock).size = block.getNumArguments ctx hblock := by
  simp only [argumentPtrs, Array.size_map, Array.size_attach]
  grind

@[grind →]
theorem OperationPtr.operandPtrs_member (op : OperationPtr) (ctx : IRContext OpInfo)
    (hop : op.InBounds ctx) {operand : {ptr : OpOperandPtr // ptr.InBounds ctx}}
    (hmem : operand ∈ op.operandPtrs ctx hop) :
    operand.val.op = op ∧ operand.val.index < op.getNumOperands ctx hop := by
  simp only [operandPtrs, Array.mem_map] at hmem
  obtain ⟨slot, _, rfl⟩ := hmem
  have hslot := slot.property
  grind [OperationPtr.getOpOperands, Array.mem_map, Array.mem_range]

/-- Enumerate blocks together with erased allocation certificates. -/
def IRContext.blockPtrs (ctx : IRContext OpInfo) : Array {block : BlockPtr // block.InBounds ctx} :=
  ctx.blocks.keys.toArray.attach.map fun ⟨block, hblock⟩ =>
    ⟨block, by grind [BlockPtr.InBounds]⟩

@[simp, grind .]
theorem IRContext.mem_blockPtrs (ctx : IRContext OpInfo) (block : BlockPtr)
    (hblock : block.InBounds ctx) :
    (⟨block, hblock⟩ : {block : BlockPtr // block.InBounds ctx}) ∈ ctx.blockPtrs := by
  simp only [IRContext.blockPtrs, Array.mem_map]
  have hmem : block ∈ ctx.blocks.keys.toArray := by grind [BlockPtr.InBounds]
  exact ⟨⟨block, hmem⟩, by simp; grind [BlockPtr.InBounds], rfl⟩

/-- Enumerate regions together with erased allocation certificates. -/
def IRContext.regionPtrs (ctx : IRContext OpInfo) : Array {region : RegionPtr // region.InBounds ctx} :=
  ctx.regions.keys.toArray.attach.map fun ⟨region, hregion⟩ =>
    ⟨region, by grind [RegionPtr.InBounds]⟩

@[simp, grind .]
theorem IRContext.mem_regionPtrs (ctx : IRContext OpInfo) (region : RegionPtr)
    (hregion : region.InBounds ctx) :
    (⟨region, hregion⟩ : {region : RegionPtr // region.InBounds ctx}) ∈ ctx.regionPtrs := by
  simp only [IRContext.regionPtrs, Array.mem_map]
  have hmem : region ∈ ctx.regions.keys.toArray := by grind [RegionPtr.InBounds]
  exact ⟨⟨region, hmem⟩, by simp; grind [RegionPtr.InBounds], rfl⟩

/-- Compute both read-only snapshots together, before any traversal starts mutating the context. -/
@[noinline]
def IRContext.pointerSnapshot (ctx : IRContext OpInfo) :
    Array {op : OperationPtr // op.InBounds ctx} × Array {block : BlockPtr // block.InBounds ctx} :=
  (ctx.operationPtrs, ctx.blockPtrs)

/-! Total getters and bridges for specifications and proofs, not executable IR reads. -/

namespace OperationPtr

attribute [local grind] InBounds

private def get! (ptr : OperationPtr) (ctx : IRContext OpInfo) : Operation OpInfo :=
  ctx.operations[ptr]!


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
private theorem get!_eq_get {ptr : OperationPtr} (hin : ptr.InBounds ctx) :
    ptr.get! ctx = (ptr.get ctx hin) := by
  classical
  grind [get, get!, InBounds]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

private theorem get!_of_not_inBounds {op : OperationPtr} (notInBounds : ¬ op.InBounds ctx) :
    op.get! ctx = default := by
  classical
  grind [get!, InBounds]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getOpType! (op : OperationPtr) (ctx : IRContext OpInfo) : OpInfo :=
  (op.get! ctx).opType


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getOpType!_eq_getOpType {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getOpType! ctx = op.getOpType ctx hin := by
  classical
  grind [getOpType, getOpType!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

private theorem getOpType!_def {op : OperationPtr} :
    op.getOpType! ctx = (op.get! ctx).opType := by rfl


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getNumOperands! (op : OperationPtr) (ctx : IRContext OpInfo) : Nat :=
  (op.get! ctx).operands.size


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getNumOperands!_eq_getNumOperands {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getNumOperands! ctx = op.getNumOperands ctx (by grind) := by
  classical
  grind [getNumOperands, getNumOperands!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

private theorem getNumOperands!_eq_of_OperationPtr_get!_eq {op : OperationPtr} :
    op.get! ctx = op.get! ctx' →
    op.getNumOperands! ctx = op.getNumOperands! ctx' := by
  classical
  grind [getNumOperands!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getOperand! (op : OperationPtr) (ctx : IRContext OpInfo) (index : Nat) : ValuePtr :=
  ((op.get! ctx).operands[index]!).value


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getOperand!_eq_getOperand {op : OperationPtr} {index : Nat}
    (opInBounds : op.InBounds ctx) (h : index < op.getNumOperands! ctx) :
    op.getOperand! ctx index = op.getOperand ctx index opInBounds (by grind) := by
  classical
  grind [getOperand, getOperand!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getOperands! (op : OperationPtr) (ctx : IRContext OpInfo) : Array ValuePtr :=
  (op.get! ctx).operands.map (·.value)


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getOperands!_eq_getOperands {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getOperands! ctx = op.getOperands ctx (by grind) := by
  classical
  grind [getOperands, getOperands!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getOperands!.mem_iff_exists_index {op : OperationPtr} :
    value ∈ op.getOperands! ctx ↔
    ∃ index, index < op.getNumOperands! ctx ∧ op.getOperand! ctx index = value := by
  classical
  simp only [getOperands!, Array.mem_map, getOperand!, getNumOperands!]
  constructor
  · rintro ⟨operand, ⟨hoperand, operandValue⟩⟩
    have ⟨i, hi, hoperand⟩ := Array.getElem_of_mem hoperand
    exists i
    grind
  · grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getOperands!.mem_getOperand {op : OperationPtr} :
    index < op.getNumOperands! ctx →
    (op.getOperand! ctx index) ∈ op.getOperands! ctx := by
  classical
  grind [getOperands!, getOperand!, getNumOperands!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getOperands!.size_eq_getNumOperands! {op : OperationPtr} :
    (op.getOperands! ctx).size = op.getNumOperands! ctx := by
  classical
  grind [getOperands!, getNumOperands!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getOperands!.getElem!_eq_getOperand! {op : OperationPtr} :
    (op.getOperands! ctx)[index]! = op.getOperand! ctx index := by
  classical
  simp only [getOperands!, getOperand!]
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  grind [OpOperand.default_value_eq]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getOperands!.getElem_eq_getOperand! {op : OperationPtr} {h} :
    (op.getOperands! ctx)[index]'h = op.getOperand! ctx index := by
  classical
  grind [getOperands!, getOperand!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getOpOperands! (op : OperationPtr) (ctx : IRContext OpInfo) : Array OpOperandPtr :=
  Array.map op.getOpOperand (Array.range (op.getNumOperands! ctx))


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getOpOperands!_eq_getOpOperands {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getOpOperands! ctx = op.getOpOperands ctx (by grind) := by
  classical
  grind [getOpOperands, getOpOperands!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getOpOperands!.mem_iff_exists_index {op : OperationPtr} :
    operand ∈ op.getOpOperands! ctx ↔
    ∃ index, index < op.getNumOperands! ctx ∧ op.getOpOperand index = operand := by
  classical
  simp only [getOpOperands!, Array.mem_map, getOpOperand, getNumOperands!]
  constructor
  · rintro ⟨opr, ⟨hopr, oprValue⟩⟩
    have ⟨i, hi, hopr⟩ := Array.getElem_of_mem hopr
    exists i
    grind
  · grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getOpOperands!.mem_getOpOperand {op : OperationPtr} :
    index < op.getNumOperands! ctx →
    op.getOpOperand index ∈ op.getOpOperands! ctx := by
  classical
  grind [getOpOperands!, getOpOperand, getNumOperands!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getOpOperands!.size_eq_getNumOperands! {op : OperationPtr} :
    (op.getOpOperands! ctx).size = op.getNumOperands! ctx := by
  classical
  grind [getOpOperands!, getNumOperands!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getOpOperands!.getElem!_eq_getOpOperand {op : OperationPtr} :
    index < op.getNumOperands! ctx →
    (op.getOpOperands! ctx)[index]! = op.getOpOperand index := by
  classical
  simp only [getOpOperands!]
  grind [getOpOperand]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getOpOperands!.getElem_eq_getOpOperand
    {op : OperationPtr} {h : index < (op.getOpOperands! ctx).size} :
    index < op.getNumOperands! ctx →
    (op.getOpOperands! ctx)[index]'h = op.getOpOperand index := by
  classical
  simp only [getOpOperands!]
  grind [getOpOperand]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getOperandTypes! (op : OperationPtr) (ctx : IRContext OpInfo) : Array TypeAttr :=
  (op.get! ctx).operands.map fun opr =>
    match opr.value with
    | .opResult ptr => (ptr.op.get! ctx).results[ptr.index]!|>.type
    | .blockArgument ptr => (ctx.blocks[ptr.block]!).arguments[ptr.index]!|>.type


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =]
theorem getOperandTypes!.size_eq_getNumOperands! {op : OperationPtr} :
    (op.getOperandTypes! ctx).size = op.getNumOperands! ctx := by
  classical
  grind [getOperandTypes!, getNumOperands!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getNumSuccessors! (op : OperationPtr) (ctx : IRContext OpInfo) : Nat :=
  (op.get! ctx).blockOperands.size


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getNumSuccessors!_eq_getNumSuccessors {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getNumSuccessors! ctx = op.getNumSuccessors ctx (by grind) := by
  classical
  grind [getNumSuccessors, getNumSuccessors!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

private theorem getNumSuccessors!_eq_of_OperationPtr_get!_eq {op : OperationPtr} :
    op.get! ctx = op.get! ctx' →
    op.getNumSuccessors! ctx = op.getNumSuccessors! ctx' := by
  classical
  grind [getNumSuccessors!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getSuccessor! (op : OperationPtr) (ctx : IRContext OpInfo) (index : Nat) : BlockPtr :=
  ((op.get! ctx).blockOperands[index]!).value


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getSuccessor!_eq_getSuccessor {op : OperationPtr} {index : Nat}
    {hin} (h : index < op.getNumSuccessors ctx hin) {hin'} :
    op.getSuccessor! ctx index = op.getSuccessor ctx index hin' h := by
  classical
  grind [getSuccessor, getSuccessor!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getSuccessors! (op : OperationPtr) (ctx : IRContext OpInfo) : Array BlockPtr :=
  (op.get! ctx).blockOperands.map (·.value)


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getSuccessors!_eq_getSuccessors {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getSuccessors! ctx = op.getSuccessors ctx (by grind) := by
  classical
  grind [getSuccessors, getSuccessors!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getSuccessors!.mem_iff_exists_index {op : OperationPtr} :
    value ∈ op.getSuccessors! ctx ↔
    ∃ index, index < op.getNumSuccessors! ctx ∧ op.getSuccessor! ctx index = value := by
  classical
  simp only [getSuccessors!, Array.mem_map, getSuccessor!, getNumSuccessors!]
  constructor
  · rintro ⟨operand, ⟨hoperand, operandValue⟩⟩
    have ⟨i, hi, hoperand⟩ := Array.getElem_of_mem hoperand
    exists i
    grind
  · grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getSuccessors!.mem_getSuccessor {op : OperationPtr} :
    index < op.getNumSuccessors! ctx →
    (op.getSuccessor! ctx index) ∈ op.getSuccessors! ctx := by
  classical
  grind [getSuccessors!, getSuccessor!, getNumSuccessors!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getSuccessors!.size_eq_getNumSuccessors! {op : OperationPtr} :
    (op.getSuccessors! ctx).size = op.getNumSuccessors! ctx := by
  classical
  grind [getSuccessors!, getNumSuccessors!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getSuccessors!.getElem!_eq_getSuccessor! {op : OperationPtr} :
    (op.getSuccessors! ctx)[index]! = op.getSuccessor! ctx index := by
  classical
  simp only [getSuccessors!, getSuccessor!]
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  grind [BlockOperand.default_value_eq]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getSuccessors!.getElem_eq_getSuccessor! {op : OperationPtr} {h} :
    (op.getSuccessors! ctx)[index]'h = op.getSuccessor! ctx index := by
  classical
  grind [getSuccessors!, getSuccessor!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getSuccessors!_def {op : OperationPtr} :
    op.getSuccessors! ctx =
    Array.map (fun i => op.getSuccessor! ctx i) (Array.range (op.getNumSuccessors! ctx)) := by
  classical
  grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getNumResults! (op : OperationPtr) (ctx : IRContext OpInfo) : Nat :=
  (op.get! ctx).results.size


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getNumResults!_eq_getNumResults {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getNumResults! ctx = op.getNumResults ctx (by grind) := by
  classical
  grind [getNumResults, getNumResults!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

private theorem getNumResults!_eq_of_OperationPtr_get!_eq {op : OperationPtr} :
    op.get! ctx = op.get! ctx' →
    op.getNumResults! ctx = op.getNumResults! ctx' := by
  classical
  grind [getNumResults!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getOpResults! (op : OperationPtr) (ctx : IRContext OpInfo) : Array OpResultPtr :=
  Array.map (fun i => op.getResult i) (Array.range (op.getNumResults! ctx))


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getOpResults!_eq_getOpResults {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getOpResults! ctx = op.getOpResults ctx (by grind) := by
  classical
  grind [getOpResults, getOpResults!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getOpResults!.mem_iff_exists_index {op : OperationPtr} :
    value ∈ op.getOpResults! ctx ↔
    ∃ index, index < op.getNumResults! ctx ∧ op.getResult index = value := by
  classical
  simp only [getOpResults!, Array.mem_map, getResult, getNumResults!]
  constructor
  · rintro ⟨result, ⟨hresult, resultValue⟩⟩
    have ⟨i, hi, hresult⟩ := Array.getElem_of_mem hresult
    exists i
    grind
  · grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getOpResults!.mem_getResult {op : OperationPtr} :
    index < op.getNumResults! ctx →
    op.getResult index ∈ op.getOpResults! ctx := by
  classical
  grind [getOpResults!, getResult, getNumResults!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getOpResults!.size_eq_getNumResults! {op : OperationPtr} :
    (op.getOpResults! ctx).size = op.getNumResults! ctx := by
  classical
  grind [getOpResults!, getNumResults!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getOpResults!.getElem!_eq_getResult {op : OperationPtr} :
    index < op.getNumResults! ctx →
    (op.getOpResults! ctx)[index]! = op.getResult index := by
  classical
  simp only [getOpResults!, getResult]
  grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getOpResults!.getElem_eq_getResult
    {op : OperationPtr} {h : index < (op.getOpResults! ctx).size} :
    index < op.getNumResults! ctx →
    (op.getOpResults! ctx)[index]'h = op.getResult index := by
  classical
  simp only [getOpResults!, getResult]
  grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getResults! (op : OperationPtr) (ctx : IRContext OpInfo) : Array ValuePtr :=
  Array.map (fun i => op.getResult i) (Array.range (op.getNumResults! ctx))


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getResults!_eq_getResults {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getResults! ctx = op.getResults ctx (by grind) := by
  classical
  grind [getResults, getResults!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getResults!.mem_iff_exists_index {op : OperationPtr} :
    value ∈ op.getResults! ctx ↔
    ∃ index, index < op.getNumResults! ctx ∧ op.getResult index = value := by
  classical
  simp only [getResults!, Array.mem_map, getResult, getNumResults!]
  constructor
  · rintro ⟨result, ⟨hresult, resultValue⟩⟩
    have ⟨i, hi, hresult⟩ := Array.getElem_of_mem hresult
    exists i
    grind
  · grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getResults!.mem_getResult {op : OperationPtr} :
    index < op.getNumResults! ctx →
    (op.getResult index : ValuePtr) ∈ op.getResults! ctx := by
  classical
  grind [getResults!, getResult, getNumResults!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getResults!.size_eq_getNumResults! {op : OperationPtr} :
    (op.getResults! ctx).size = op.getNumResults! ctx := by
  classical
  grind [getResults!, getNumResults!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getResults!.getElem!_eq_getResult {op : OperationPtr} :
    index < op.getNumResults! ctx →
    (op.getResults! ctx)[index]! = op.getResult index := by
  classical
  simp only [getResults!, getResult]
  grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getResults!.getElem_eq_getResult
    {op : OperationPtr} {h : index < (op.getResults! ctx).size} :
    index < op.getNumResults! ctx →
    (op.getResults! ctx)[index]'h = op.getResult index := by
  classical
  simp only [getResults!, getResult]
  grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getResult_eq_of_idxOf_getResults! {op : OperationPtr} :
    value ∈ op.getResults! ctx →
    (op.getResults! ctx).idxOf value = index →
    op.getResult index = value := by
  classical
  grind [Array.getElem?_idxOf]

grind_pattern getResult_eq_of_idxOf_getResults! =>
  value ∈ op.getResults! ctx, (op.getResults! ctx).idxOf value, op.getResult index


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getResultTypes! (op : OperationPtr) (ctx : IRContext OpInfo) : Array TypeAttr :=
  (op.get! ctx).results.map (·.type)


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getResultTypes!_eq_getResultTypes {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getResultTypes! ctx = op.getResultTypes ctx (by grind) := by
  classical
  grind [getResultTypes, getResultTypes!, get!_eq_get, getNumResults!_eq_getNumResults]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =]
theorem getResultTypes!.size_eq_getNumResults! {op : OperationPtr} :
    (op.getResultTypes! ctx).size = op.getNumResults! ctx := by
  classical
  grind [getResultTypes!, getNumResults!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getNumRegions! (op : OperationPtr) (ctx : IRContext OpInfo) : Nat :=
  (op.get! ctx).regions.size


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getNumRegions!_eq_getNumRegions {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getNumRegions! ctx = op.getNumRegions ctx (by grind) := by
  classical
  grind [getNumRegions, getNumRegions!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

private theorem getNumRegions!_eq_of_OperationPtr_get!_eq {op : OperationPtr} :
    op.get! ctx = op.get! ctx' →
    op.getNumRegions! ctx = op.getNumRegions! ctx' := by
  classical
  grind [getNumRegions!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind funCC]
def getRegion! (op : OperationPtr) (ctx : IRContext OpInfo) (index : Nat) : RegionPtr :=
  (op.get! ctx).regions[index]!


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getRegion!_eq_getRegion {op : OperationPtr} {index : Nat}
    {hin} (iInBounds : index < op.getNumRegions ctx hin) {hin'} :
    op.getRegion! ctx index = op.getRegion ctx index hin' iInBounds := by
  classical
  grind [getRegion, getRegion!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

private theorem getRegion!_eq_of_OperationPtr_get!_eq {op : OperationPtr} :
    op.get! ctx = op.get! ctx' →
    op.getRegion! ctx = op.getRegion! ctx' := by
  classical
  grind [get!, getRegion!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getRegions! (op : OperationPtr) (ctx : IRContext OpInfo) : Array RegionPtr :=
  (op.get! ctx).regions


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getRegions!_eq_getRegions {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getRegions! ctx = op.getRegions ctx (by grind) := by
  classical
  grind [getRegions, getRegions!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

private theorem getRegions!_def {op : OperationPtr} :
    op.getRegions! ctx = (op.get! ctx).regions := by rfl


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getRegions!.mem_iff_exists_index {op : OperationPtr} :
    region ∈ op.getRegions! ctx ↔
    ∃ index, index < op.getNumRegions! ctx ∧ op.getRegion! ctx index = region := by
  classical
  simp only [getRegions!, getRegion!, getNumRegions!]
  constructor
  · rintro hregion
    have ⟨i, hi, hregion⟩ := Array.getElem_of_mem hregion
    exists i
    grind
  · grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getRegions!.mem_getRegion! {op : OperationPtr} :
    index < op.getNumRegions! ctx →
    op.getRegion! ctx index ∈ op.getRegions! ctx := by
  classical
  grind [getRegions!, getRegion!, getNumRegions!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getRegions!.size_eq_getNumRegions! {op : OperationPtr} :
    (op.getRegions! ctx).size = op.getNumRegions! ctx := by
  classical
  grind [getRegions!, getNumRegions!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getRegions!.getElem!_eq_getRegion! {op : OperationPtr} :
    (op.getRegions! ctx)[index]! = op.getRegion! ctx index := by
  classical
  simp only [getRegions!, getRegion!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getRegions!.getElem_eq_getRegion!
    {op : OperationPtr} {h : index < (op.getRegions! ctx).size} :
    (op.getRegions! ctx)[index]'h = op.getRegion! ctx index := by
  classical
  simp only [getRegions!, getRegion!]
  grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[inline]
def getProperties! (op : OperationPtr) (ctx : IRContext OpInfo)
    (opCode : Dialect) : propertiesOf opCode :=
  if h : (op.get! ctx).opType = opCode then
    let globalProperties := h ▸ (op.get! ctx).properties
    HasDialect.toDialectProperties opCode globalProperties
  else
    default


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getProperties!_eq_getProperties {op : OperationPtr} (inBounds : op.InBounds ctx)
    {opCode : Dialect} (hprop : op.getOpType! ctx = opCode) :
    op.getProperties! ctx opCode = op.getProperties ctx opCode inBounds (by grind) := by
  classical
  grind [getProperties, getProperties!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

private theorem getProperties!_eq_of_OperationPtr_get!_eq {op : OperationPtr} {opCode : Dialect} :
    op.get! ctx = op.get! ctx' →
    op.getProperties! ctx opCode = op.getProperties! ctx' opCode := by
  classical
  grind [OperationPtr.get!, getProperties!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def nextOperand! (op : OperationPtr) (ctx : IRContext OpInfo) : OpOperandPtr :=
  .mk op (op.getNumOperands! ctx)


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem nextOperand!_eq_nextOperand {op : OperationPtr} (hin : op.InBounds ctx) :
    op.nextOperand! ctx = op.nextOperand ctx hin := by
  classical
  grind [nextOperand, nextOperand!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =]
theorem nextOperand!_eq_getOpOperand {op : OperationPtr} :
    op.nextOperand! ctx = op.getOpOperand (op.getNumOperands! ctx) := by
  classical
  rfl


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def nextBlockOperand! (op : OperationPtr) (ctx : IRContext OpInfo) : BlockOperandPtr :=
  .mk op (op.getNumSuccessors! ctx)


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem nextBlockOperand!_eq_nextBlockOperand {op : OperationPtr} (hin : op.InBounds ctx) :
    op.nextBlockOperand! ctx = op.nextBlockOperand ctx hin := by
  classical
  grind [nextBlockOperand, nextBlockOperand!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =]
theorem nextBlockOperand!_eq_getBlockOperand {op : OperationPtr} :
    op.nextBlockOperand! ctx = op.getBlockOperand (op.getNumSuccessors! ctx) := by
  classical
  rfl


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def nextResult! (op : OperationPtr) (ctx : IRContext OpInfo) : OpResultPtr :=
  .mk op (op.getNumResults! ctx)


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem nextResult!_eq_nextResult {op : OperationPtr} (hin : op.InBounds ctx) :
    op.nextResult! ctx = op.nextResult ctx hin := by
  classical
  grind [nextResult, nextResult!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =]
theorem nextResult!_eq_getResult {op : OperationPtr} :
    op.nextResult! ctx = op.getResult (op.getNumResults! ctx) := by
  classical
  rfl


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getNextOp! (op : OperationPtr) (ctx : IRContext OpInfo) : Option OperationPtr :=
  (op.get! ctx).next


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getNextOp!_eq_getNextOp {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getNextOp! ctx = op.getNextOp ctx hin := by
  classical
  grind [getNextOp, getNextOp!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

private theorem getNextOp!_def {op : OperationPtr} :
    op.getNextOp! ctx = (op.get! ctx).next := by rfl


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getPrevOp! (op : OperationPtr) (ctx : IRContext OpInfo) : Option OperationPtr :=
  (op.get! ctx).prev


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getPrevOp!_eq_getPrevOp {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getPrevOp! ctx = op.getPrevOp ctx hin := by
  classical
  grind [getPrevOp, getPrevOp!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

private theorem getPrevOp!_def {op : OperationPtr} :
    op.getPrevOp! ctx = (op.get! ctx).prev := by rfl


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getParent! (op : OperationPtr) (ctx : IRContext OpInfo) : Option BlockPtr :=
  (op.get! ctx).parent


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getParent!_eq_getParent {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getParent! ctx = op.getParent ctx hin := by
  classical
  grind [getParent, getParent!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

private theorem getParent!_def {op : OperationPtr} :
    op.getParent! ctx = (op.get! ctx).parent := by rfl


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def getAttributes! (op : OperationPtr) (ctx : IRContext OpInfo) : DictionaryAttr :=
  (op.get! ctx).attrs


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getAttributes!_eq_getAttributes {op : OperationPtr} (hin : op.InBounds ctx) :
    op.getAttributes! ctx = op.getAttributes ctx hin := by
  classical
  grind [getAttributes, getAttributes!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

private theorem getAttributes!_def {op : OperationPtr} :
    op.getAttributes! ctx = (op.get! ctx).attrs := by rfl


end OperationPtr

namespace OpOperandPtr

attribute [local grind] InBounds

private def get! (operand : OpOperandPtr) (ctx : IRContext OpInfo) : OpOperand :=
  (operand.op.get! ctx).operands[operand.index]!


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
private theorem get!_eq_get {ptr : OpOperandPtr} (hin : ptr.InBounds ctx) :
    ptr.get! ctx = ptr.get ctx hin := by
  classical
  grind [get, get!]


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

private theorem get!_of_not_inBounds {operand : OpOperandPtr} (notInBounds : ¬ operand.InBounds ctx) :
    operand.get! ctx = default := by
  classical
  cases opInBounds : decide (operand.op.InBounds ctx) <;>
    grind [get!, OperationPtr.get!_of_not_inBounds, Operation.default_operands_eq, InBounds]


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

private theorem get!_eq_of_OperationPtr_get!_eq {opr : OpOperandPtr} :
    opr.op.get! ctx = opr.op.get! ctx' →
    opr.get! ctx = opr.get! ctx' := by
  classical
  grind [OperationPtr.get!, get!]


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

def getNextUse! (operand : OpOperandPtr) (ctx : IRContext OpInfo) : Option OpOperandPtr :=
  (operand.get! ctx).nextUse


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getNextUse!_eq_getNextUse {operand : OpOperandPtr} (hin : operand.InBounds ctx) :
    operand.getNextUse! ctx = operand.getNextUse ctx hin := by
  classical
  grind [getNextUse, getNextUse!]


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

private theorem getNextUse!_def {operand : OpOperandPtr} :
    operand.getNextUse! ctx = (operand.get! ctx).nextUse := by rfl


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

def getBack! (operand : OpOperandPtr) (ctx : IRContext OpInfo) : OpOperandPtrPtr :=
  (operand.get! ctx).back


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getBack!_eq_getBack {operand : OpOperandPtr} (hin : operand.InBounds ctx) :
    operand.getBack! ctx = operand.getBack ctx hin := by
  classical
  grind [getBack, getBack!]


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

private theorem getBack!_def {operand : OpOperandPtr} :
    operand.getBack! ctx = (operand.get! ctx).back := by rfl


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

def getOwner! (operand : OpOperandPtr) (ctx : IRContext OpInfo) : OperationPtr :=
  (operand.get! ctx).owner


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getOwner!_eq_getOwner {operand : OpOperandPtr} (hin : operand.InBounds ctx) :
    operand.getOwner! ctx = operand.getOwner ctx hin := by
  classical
  grind [getOwner, getOwner!]


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

private theorem getOwner!_def {operand : OpOperandPtr} :
    operand.getOwner! ctx = (operand.get! ctx).owner := by rfl


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

def getValue! (operand : OpOperandPtr) (ctx : IRContext OpInfo) : ValuePtr :=
  (operand.get! ctx).value


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getValue!_eq_getValue {operand : OpOperandPtr} (hin : operand.InBounds ctx) :
    operand.getValue! ctx = operand.getValue ctx hin := by
  classical
  grind [getValue, getValue!]


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

private theorem getValue!_def {operand : OpOperandPtr} :
    operand.getValue! ctx = (operand.get! ctx).value := by rfl


end OpOperandPtr

namespace OpOperandPtr

attribute [local grind] InBounds

theorem get!_eq_getOperand!_of_fields_eq {opr : OpOperandPtr} :
    opr.index = oprIndex →
    opr.op = oprOp →
    opr.getValue! ctx = oprOp.getOperand! ctx oprIndex := by
  classical
  grind [OperationPtr.getOperand!, getValue!, get!]

grind_pattern get!_eq_getOperand!_of_fields_eq =>
  opr.index, opr.op, opr.getValue! ctx, oprOp.getOperand! ctx oprIndex


end OpOperandPtr

@[grind =]
theorem OperationPtr.getOperand!_eq_OpOperandPtr_get! :
    OperationPtr.getOperand! op ctx index =
    OpOperandPtr.getValue! (OperationPtr.getOpOperand op index) ctx := by
  classical
  grind [OperationPtr.getOperand!, OpOperandPtr.getValue!, OpOperandPtr.get!]


namespace BlockOperandPtr

attribute [local grind] InBounds

private def get! (operand : BlockOperandPtr) (ctx : IRContext OpInfo) : BlockOperand :=
  operand.op.get! ctx |>.blockOperands[operand.index]!

end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
private theorem get!_eq_get {ptr : BlockOperandPtr} (hin : ptr.InBounds ctx) :
    ptr.get! ctx = ptr.get ctx hin := by
  classical
  grind [get, get!, OperationPtr.get!]


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

private theorem get!_of_not_inBounds {operand : BlockOperandPtr} (notInBounds : ¬ operand.InBounds ctx) :
    operand.get! ctx = default := by
  classical
  cases opInBounds : decide (operand.op.InBounds ctx)
    <;> grind [get!, OperationPtr.get!_of_not_inBounds, Operation.default_blockOperands_eq, InBounds]


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

private theorem get!_eq_of_OperationPtr_get!_eq {opr : BlockOperandPtr} :
    opr.op.get! ctx = opr.op.get! ctx' →
    opr.get! ctx = opr.get! ctx' := by
  classical
  grind [OperationPtr.get!, get!]


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

def getNextUse! (operand : BlockOperandPtr) (ctx : IRContext OpInfo) : Option BlockOperandPtr :=
  (operand.get! ctx).nextUse


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getNextUse!_eq_getNextUse {operand : BlockOperandPtr} (hin : operand.InBounds ctx) :
    operand.getNextUse! ctx = operand.getNextUse ctx hin := by
  classical
  grind [getNextUse, getNextUse!]


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

private theorem getNextUse!_def {operand : BlockOperandPtr} :
    operand.getNextUse! ctx = (operand.get! ctx).nextUse := by rfl


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

def getBack! (operand : BlockOperandPtr) (ctx : IRContext OpInfo) : BlockOperandPtrPtr :=
  (operand.get! ctx).back


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getBack!_eq_getBack {operand : BlockOperandPtr} (hin : operand.InBounds ctx) :
    operand.getBack! ctx = operand.getBack ctx hin := by
  classical
  grind [getBack, getBack!]


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

private theorem getBack!_def {operand : BlockOperandPtr} :
    operand.getBack! ctx = (operand.get! ctx).back := by rfl


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

def getOwner! (operand : BlockOperandPtr) (ctx : IRContext OpInfo) : OperationPtr :=
  (operand.get! ctx).owner


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getOwner!_eq_getOwner {operand : BlockOperandPtr} (hin : operand.InBounds ctx) :
    operand.getOwner! ctx = operand.getOwner ctx hin := by
  classical
  grind [getOwner, getOwner!]


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

private theorem getOwner!_def {operand : BlockOperandPtr} :
    operand.getOwner! ctx = (operand.get! ctx).owner := by rfl


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

def getValue! (operand : BlockOperandPtr) (ctx : IRContext OpInfo) : BlockPtr :=
  (operand.get! ctx).value


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getValue!_eq_getValue {operand : BlockOperandPtr} (hin : operand.InBounds ctx) :
    operand.getValue! ctx = operand.getValue ctx hin := by
  classical
  grind [getValue, getValue!]


end BlockOperandPtr

namespace BlockOperandPtr

attribute [local grind] InBounds

private theorem getValue!_def {operand : BlockOperandPtr} :
    operand.getValue! ctx = (operand.get! ctx).value := by rfl


end BlockOperandPtr

theorem OperationPtr.getSuccessor!_def {op : OperationPtr} {index : Nat} :
    getSuccessor! op ctx index = (BlockOperandPtr.mk op index).getValue! ctx := by rfl

/-!
 OpResultPtr accessors
-/


namespace OpResultPtr

attribute [local grind] InBounds

@[grind .]
theorem inBounds_OperationPtr_getNumResults! (result : OpResultPtr) (ctx : IRContext OpInfo) (h : result.InBounds ctx) :
    result.index < result.op.getNumResults! ctx := by
  classical
  simp [OperationPtr.getNumResults!, OperationPtr.get!]
  grind [OperationPtr.get]


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

private def get! (result : OpResultPtr) (ctx : IRContext OpInfo) : OpResult :=
  (result.op.get! ctx).results[result.index]!


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
private theorem get!_eq_get {ptr : OpResultPtr} (hin : ptr.InBounds ctx) :
    ptr.get! ctx = ptr.get ctx hin := by
  classical
  grind [get, get!]


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

private theorem get!_of_not_inBounds {result : OpResultPtr} (notInBounds : ¬ result.InBounds ctx) :
    result.get! ctx = default := by
  classical
  cases opInBounds : decide (result.op.InBounds ctx)
    <;> grind [get!, OperationPtr.get!_of_not_inBounds, Operation.default_results_eq, InBounds]


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

private theorem get!_eq_of_OperationPtr_get!_eq {res : OpResultPtr} :
    res.op.get! ctx = res.op.get! ctx' →
    res.get! ctx = res.get! ctx' := by
  classical
  grind [OperationPtr.get!, get!]


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

def getType! (result : OpResultPtr) (ctx : IRContext OpInfo) : TypeAttr :=
  (result.get! ctx).type


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getType!_eq_getType {result : OpResultPtr} (hin : result.InBounds ctx) :
    result.getType! ctx = result.getType ctx hin := by
  classical
  grind [getType, getType!]


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

private theorem getType!_def {result : OpResultPtr} :
    result.getType! ctx = (result.get! ctx).type := by rfl


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

def getFirstUse! (result : OpResultPtr) (ctx : IRContext OpInfo) : Option OpOperandPtr :=
  (result.get! ctx).firstUse


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getFirstUse!_eq_getFirstUse {result : OpResultPtr} (hin : result.InBounds ctx) :
    result.getFirstUse! ctx = result.getFirstUse ctx hin := by
  classical
  grind [getFirstUse, getFirstUse!]


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

private theorem getFirstUse!_def {result : OpResultPtr} :
    result.getFirstUse! ctx = (result.get! ctx).firstUse := by rfl


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

def getOwner! (result : OpResultPtr) (ctx : IRContext OpInfo) : OperationPtr :=
  (result.get! ctx).owner


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getOwner!_eq_getOwner {result : OpResultPtr} (hin : result.InBounds ctx) :
    result.getOwner! ctx = result.getOwner ctx hin := by
  classical
  grind [getOwner, getOwner!]


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

private theorem getOwner!_def {result : OpResultPtr} :
    result.getOwner! ctx = (result.get! ctx).owner := by rfl


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

def getIndex! (result : OpResultPtr) (ctx : IRContext OpInfo) : Nat :=
  (result.get! ctx).index


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getIndex!_eq_getIndex {result : OpResultPtr} (hin : result.InBounds ctx) :
    result.getIndex! ctx = result.getIndex ctx hin := by
  classical
  grind [getIndex, getIndex!]


end OpResultPtr

namespace OpResultPtr

attribute [local grind] InBounds

private theorem getIndex!_def {result : OpResultPtr} :
    result.getIndex! ctx = (result.get! ctx).index := by rfl


end OpResultPtr

namespace BlockPtr

attribute [local grind] InBounds

private def get! (ptr : BlockPtr) (ctx : IRContext OpInfo) : Block := ctx.blocks[ptr]!


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
private theorem get!_eq_get {ptr : BlockPtr} (hin : ptr.InBounds ctx) :
    ptr.get! ctx = ptr.get ctx hin := by
  classical
  grind [get, get!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

private theorem get!_of_not_inBounds {ptr : BlockPtr} (notInBounds : ¬ ptr.InBounds ctx) :
    ptr.get! ctx = default := by
  classical
  grind [get!, InBounds]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

def getNumArguments! (block : BlockPtr) (ctx : IRContext OpInfo) : Nat :=
  (block.get! ctx).arguments.size


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getNumArguments!_eq_getNumArguments {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getNumArguments! ctx = block.getNumArguments ctx (by grind) := by
  classical
  grind [getNumArguments, getNumArguments!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

private theorem getNumArguments!_eq_of_BlockPtr_get!_eq {block : BlockPtr} :
    block.get! ctx = block.get! ctx' →
    block.getNumArguments! ctx = block.getNumArguments! ctx' := by
  classical
  grind [getNumArguments!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

def getArguments! (block : BlockPtr) (ctx : IRContext OpInfo) : Array ValuePtr :=
  Array.map (fun i => block.getArgument i) (Array.range (block.getNumArguments! ctx))


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getArguments!_eq_getArguments {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getArguments! ctx = block.getArguments ctx (by grind) := by
  classical
  grind [getArguments, getArguments!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

theorem getArguments!.mem_iff_exists_index {block : BlockPtr} :
    value ∈ block.getArguments! ctx ↔
    ∃ index, index < block.getNumArguments! ctx ∧ block.getArgument index = value := by
  classical
  simp only [getArguments!, Array.mem_map, getArgument, getNumArguments!]
  constructor
  · rintro ⟨result, ⟨hresult, resultValue⟩⟩
    have ⟨i, hi, hresult⟩ := Array.getElem_of_mem hresult
    exists i
    grind
  · grind


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind →]
theorem inBounds_of_mem_getArguments! {block : BlockPtr}
    (mem : value ∈ block.getArguments! ctx) : block.InBounds ctx := by
  classical
  grind [getArguments!.mem_iff_exists_index, getNumArguments!,
    get!_of_not_inBounds, Block.default_arguments_eq]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

theorem getArguments!.mem_getArgument_iff {op : BlockPtr} :
    (op.getArgument index : ValuePtr) ∈ op.getArguments! ctx ↔
    index < op.getNumArguments! ctx := by
  classical
  grind [getArguments!, getArgument, getNumArguments!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getArguments!.size_eq_getNumArguments! {op : BlockPtr} :
    (op.getArguments! ctx).size = op.getNumArguments! ctx := by
  classical
  grind [getArguments!, getNumArguments!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getArguments!.getElem!_eq_getArgument {op : BlockPtr} :
    index < op.getNumArguments! ctx →
    (op.getArguments! ctx)[index]! = op.getArgument index := by
  classical
  simp only [getArguments!, getArgument]
  grind


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getArguments!.getElem_eq_getArgument
    {op : BlockPtr} {h : index < (op.getArguments! ctx).size} :
    index < op.getNumArguments! ctx →
    (op.getArguments! ctx)[index]'h = op.getArgument index := by
  classical
  simp only [getArguments!, getArgument]
  grind


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

def getArgumentTypes! (block : BlockPtr) (ctx : IRContext OpInfo) : Array TypeAttr :=
  (block.get! ctx).arguments.map (·.type)


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getArgumentTypes!_eq_getArgumentTypes {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getArgumentTypes! ctx = block.getArgumentTypes ctx (by grind) := by
  classical
  grind [getArgumentTypes, getArgumentTypes!, get!_eq_get]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =]
theorem getArgumentTypes!.size_eq_getNumArguments! {block : BlockPtr} :
    (block.getArgumentTypes! ctx).size = block.getNumArguments! ctx := by
  classical
  grind [getArgumentTypes!, getNumArguments!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

def nextArgument! (block : BlockPtr) (ctx : IRContext OpInfo) : BlockArgumentPtr :=
  getArgument block (block.getNumArguments! ctx)


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem nextArgument!_eq_nextArgument {block : BlockPtr} (inBounds : block.InBounds ctx) :
    block.nextArgument! ctx = block.nextArgument ctx inBounds := by
  classical
  grind [nextArgument, nextArgument!, getArgument, getNumArguments, getNumArguments!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =]
theorem nextArgument!_eq_getArgument {block : BlockPtr} :
    block.nextArgument! ctx = getArgument block (block.getNumArguments! ctx) := by
  classical
  grind [nextArgument!, getArgument, getNumArguments!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

def getParent! (block : BlockPtr) (ctx : IRContext OpInfo) : Option RegionPtr :=
  (block.get! ctx).parent


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getParent!_eq_getParent {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getParent! ctx = block.getParent ctx hin := by
  classical
  grind [getParent, getParent!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

private theorem getParent!_def {block : BlockPtr} :
    block.getParent! ctx = (block.get! ctx).parent := by rfl


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

theorem getParent!_of_not_inBounds {block : BlockPtr} (notInBounds : ¬ block.InBounds ctx) :
    block.getParent! ctx = none := by
  classical
  grind [getParent!, get!_of_not_inBounds, Block.default_parent_eq]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

def getFirstUse! (block : BlockPtr) (ctx : IRContext OpInfo) : Option BlockOperandPtr :=
  (block.get! ctx).firstUse


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getFirstUse!_eq_getFirstUse {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getFirstUse! ctx = block.getFirstUse ctx hin := by
  classical
  grind [getFirstUse, getFirstUse!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

private theorem getFirstUse!_def {block : BlockPtr} :
    block.getFirstUse! ctx = (block.get! ctx).firstUse := by rfl


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

def hasPredecessor! (block : BlockPtr) (ctx : IRContext OpInfo) : Bool :=
  (block.getFirstUse! ctx).isSome


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem hasPredecessor!_eq_hasPredecessor {block : BlockPtr} (hin : block.InBounds ctx) :
    block.hasPredecessor! ctx = block.hasPredecessor ctx hin := by
  classical
  unfold hasPredecessor hasPredecessor!; grind


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

theorem hasPredecessor!_def {block : BlockPtr} :
    block.hasPredecessor! ctx = (block.getFirstUse! ctx).isSome := by
  classical
  grind [hasPredecessor!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

def getFirstOp! (block : BlockPtr) (ctx : IRContext OpInfo) : Option OperationPtr :=
  (block.get! ctx).firstOp


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getFirstOp!_eq_getFirstOp {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getFirstOp! ctx = block.getFirstOp ctx hin := by
  classical
  grind [getFirstOp, getFirstOp!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

private theorem getFirstOp!_def {block : BlockPtr} :
    block.getFirstOp! ctx = (block.get! ctx).firstOp := by rfl


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind →]
theorem inBounds_of_getFirstOp!_eq_some {block : BlockPtr} {firstOp : OperationPtr}
    (first : block.getFirstOp! ctx = some firstOp) : block.InBounds ctx := by
  classical
  grind [getFirstOp!, get!_of_not_inBounds, Block.default_firstOp_eq]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

def getLastOp! (block : BlockPtr) (ctx : IRContext OpInfo) : Option OperationPtr :=
  (block.get! ctx).lastOp


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getLastOp!_eq_getLastOp {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getLastOp! ctx = block.getLastOp ctx hin := by
  classical
  grind [getLastOp, getLastOp!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

private theorem getLastOp!_def {block : BlockPtr} :
    block.getLastOp! ctx = (block.get! ctx).lastOp := by rfl


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

def getNextBlock! (block : BlockPtr) (ctx : IRContext OpInfo) : Option BlockPtr :=
  (block.get! ctx).next


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getNextBlock!_eq_getNextBlock {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getNextBlock! ctx = block.getNextBlock ctx hin := by
  classical
  grind [getNextBlock, getNextBlock!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

private theorem getNextBlock!_def {block : BlockPtr} :
    block.getNextBlock! ctx = (block.get! ctx).next := by rfl


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

def getPrevBlock! (block : BlockPtr) (ctx : IRContext OpInfo) : Option BlockPtr :=
  (block.get! ctx).prev


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getPrevBlock!_eq_getPrevBlock {block : BlockPtr} (hin : block.InBounds ctx) :
    block.getPrevBlock! ctx = block.getPrevBlock ctx hin := by
  classical
  grind [getPrevBlock, getPrevBlock!]


end BlockPtr

namespace BlockPtr

attribute [local grind] InBounds

private theorem getPrevBlock!_def {block : BlockPtr} :
    block.getPrevBlock! ctx = (block.get! ctx).prev := by rfl


end BlockPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

private def get! (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) : BlockArgument :=
  (arg.block.get! ctx).arguments[arg.index]!


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
private theorem get!_eq_get {ptr : BlockArgumentPtr} (hin : ptr.InBounds ctx) :
    ptr.get! ctx = ptr.get ctx hin := by
  classical
  grind [get, get!]


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

private theorem get!_of_not_inBounds {arg : BlockArgumentPtr} (notInBounds : ¬ arg.InBounds ctx) :
    arg.get! ctx = default := by
  classical
  cases blockInBounds : decide (arg.block.InBounds ctx)
    <;> grind [get!, BlockPtr.get!_of_not_inBounds, Block.default_arguments_eq, InBounds]


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

private theorem get!_eq_of_BlockPtr_get!_eq {arg : BlockArgumentPtr} :
    arg.block.get! ctx = arg.block.get! ctx' →
    arg.get! ctx = arg.get! ctx' := by
  classical
  grind [BlockPtr.get!, get!]


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

theorem exists_blockArgument_of_mem_getArguments! {bl : BlockPtr} :
    value ∈ bl.getArguments! ctx →
    ∃ blockArg, value = .blockArgument blockArg := by
  classical
  grind [BlockPtr.getArguments!]


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

theorem block_of_mem_getArguments! {blockArg : BlockArgumentPtr} (blockArgIn : blockArg.InBounds ctx) :
    blockArg.block = bl ↔
    (ValuePtr.blockArgument blockArg) ∈ bl.getArguments! ctx := by
  classical
  simp only [BlockPtr.getArguments!]
  simp only [Array.mem_map, Array.mem_range, ValuePtr.blockArgument.injEq]
  constructor
  · intro
    exists blockArg.index
    grind [BlockPtr.getNumArguments!, BlockArgumentPtr.InBounds]
  · grind [BlockPtr.getArgument]


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

def getType! (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) : TypeAttr :=
  (arg.get! ctx).type


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getType!_eq_getType {arg : BlockArgumentPtr} (hin : arg.InBounds ctx) :
    arg.getType! ctx = arg.getType ctx hin := by
  classical
  grind [getType, getType!]


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

private theorem getType!_def {arg : BlockArgumentPtr} :
    arg.getType! ctx = (arg.get! ctx).type := by rfl


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

def getFirstUse! (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) : Option OpOperandPtr :=
  (arg.get! ctx).firstUse


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getFirstUse!_eq_getFirstUse {arg : BlockArgumentPtr} (hin : arg.InBounds ctx) :
    arg.getFirstUse! ctx = arg.getFirstUse ctx hin := by
  classical
  grind [getFirstUse, getFirstUse!]


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

private theorem getFirstUse!_def {arg : BlockArgumentPtr} :
    arg.getFirstUse! ctx = (arg.get! ctx).firstUse := by rfl


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

def getIndex! (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) : Nat :=
  (arg.get! ctx).index


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getIndex!_eq_getIndex {arg : BlockArgumentPtr} (hin : arg.InBounds ctx) :
    arg.getIndex! ctx = arg.getIndex ctx hin := by
  classical
  grind [getIndex, getIndex!]


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

private theorem getIndex!_def {arg : BlockArgumentPtr} :
    arg.getIndex! ctx = (arg.get! ctx).index := by rfl


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

def getLoc! (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) : Location :=
  (arg.get! ctx).loc


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getLoc!_eq_getLoc {arg : BlockArgumentPtr} (hin : arg.InBounds ctx) :
    arg.getLoc! ctx = arg.getLoc ctx hin := by
  classical
  grind [getLoc, getLoc!]


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

private theorem getLoc!_def {arg : BlockArgumentPtr} :
    arg.getLoc! ctx = (arg.get! ctx).loc := by rfl


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

def getOwner! (arg : BlockArgumentPtr) (ctx : IRContext OpInfo) : BlockPtr :=
  (arg.get! ctx).owner


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getOwner!_eq_getOwner {arg : BlockArgumentPtr} (hin : arg.InBounds ctx) :
    arg.getOwner! ctx = arg.getOwner ctx hin := by
  classical
  grind [getOwner, getOwner!]


end BlockArgumentPtr

namespace BlockArgumentPtr

attribute [local grind] InBounds

private theorem getOwner!_def {arg : BlockArgumentPtr} :
    arg.getOwner! ctx = (arg.get! ctx).owner := by rfl


end BlockArgumentPtr

@[simp, grind =]
theorem BlockPtr.getArgumentTypes!.getElem!_eq_getArgument {op : BlockPtr} :
    index < op.getNumArguments! ctx →
    (op.getArgumentTypes! ctx)[index]! = (op.getArgument index).getType! ctx := by
  classical
  grind [BlockPtr.getNumArguments!, getArgumentTypes!, getArgument, BlockArgumentPtr.getType!, BlockArgumentPtr.get!]


@[simp, grind =]
theorem BlockPtr.getArgumentTypes!.getElem_eq_getArgument
    {block : BlockPtr} {h : index < (block.getArgumentTypes! ctx).size} :
    index < block.getNumArguments! ctx →
    (block.getArgumentTypes! ctx)[index]'h = (block.getArgument index).getType! ctx := by
  classical
  grind [BlockPtr.getNumArguments!, getArgumentTypes!, getArgument, BlockArgumentPtr.getType!, BlockArgumentPtr.get!]

/-!
 ValuePtr accessors
-/


namespace ValuePtr

attribute [local grind] InBounds

def getType! (arg : ValuePtr) (ctx : IRContext OpInfo) : TypeAttr :=
  match arg with
  | opResult ptr => ptr.getType! ctx
  | blockArgument ptr => ptr.getType! ctx


end ValuePtr

namespace ValuePtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getType!_opResult {ptr : OpResultPtr} {ctx : IRContext OpInfo} :
    (opResult ptr).getType! ctx = ptr.getType! ctx := by
  classical
  grind [getType!]


end ValuePtr

namespace ValuePtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getType!_blockArgument {ptr : BlockArgumentPtr} {ctx : IRContext OpInfo} :
    (blockArgument ptr).getType! ctx = ptr.getType! ctx := by
  classical
  grind [getType!]


end ValuePtr

namespace ValuePtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getType!_eq_getType {ptr : ValuePtr} (hin : ptr.InBounds ctx) :
    ptr.getType! ctx = ptr.getType ctx hin := by
  classical
  unfold getType getType!; grind


end ValuePtr

namespace ValuePtr

attribute [local grind] InBounds

def getFirstUse! (arg : ValuePtr) (ctx : IRContext OpInfo) : Option OpOperandPtr :=
  match arg with
  | opResult ptr => ptr.getFirstUse! ctx
  | blockArgument ptr => ptr.getFirstUse! ctx


end ValuePtr

namespace ValuePtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getFirstUse!_eq_getFirstUse {ptr : ValuePtr} (hin : ptr.InBounds ctx) :
    ptr.getFirstUse! ctx = ptr.getFirstUse ctx hin := by
  classical
  unfold getFirstUse getFirstUse!; grind


end ValuePtr

namespace ValuePtr

attribute [local grind] InBounds

theorem getFirstUse!_of_not_inBounds {value : ValuePtr} (notInBounds : ¬ value.InBounds ctx) :
    value.getFirstUse! ctx = none := by
  classical
  cases value
  · grind [getFirstUse!, OpResultPtr.getFirstUse!, OpResultPtr.get!_of_not_inBounds, OpResult.default_firstUse_eq]
  · simp [inBounds_blockArg] at notInBounds
    simp [getFirstUse!, BlockArgumentPtr.getFirstUse!]
    simp [BlockArgumentPtr.get!_of_not_inBounds notInBounds, BlockArgument.default_firstUse_eq]


end ValuePtr

namespace ValuePtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getFirstUse!_opResult_eq {res : OpResultPtr} {ctx : IRContext OpInfo} :
    (opResult res).getFirstUse! ctx = res.getFirstUse! ctx := by
  classical
  grind [getFirstUse!]


end ValuePtr

namespace ValuePtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getFirstUse!_blockArgument_eq {ba : BlockArgumentPtr} {ctx : IRContext OpInfo} :
    (blockArgument ba).getFirstUse! ctx = ba.getFirstUse! ctx := by
  classical
  grind [getFirstUse!]


end ValuePtr

namespace ValuePtr

attribute [local grind] InBounds

def hasUses! (value : ValuePtr) (ctx : IRContext OpInfo) : Bool :=
  (value.getFirstUse! ctx).isSome


end ValuePtr

namespace ValuePtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem hasUses!_eq_hasUses {ptr : ValuePtr} (hin : ptr.InBounds ctx) :
    ptr.hasUses! ctx = ptr.hasUses ctx hin := by
  classical
  unfold hasUses hasUses!; grind


end ValuePtr

namespace ValuePtr

attribute [local grind] InBounds

theorem hasUses!_def {value : ValuePtr} :
    value.hasUses! ctx = (value.getFirstUse! ctx).isSome := by
  classical
  grind [hasUses!]


end ValuePtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind .]
theorem getResults!_mem_inBounds {op : OperationPtr} :
    ∀ v, v ∈ op.getResults! ctx →
    v.InBounds ctx := by
  classical
  grind [OperationPtr.getNumResults!, Operation.default_results_eq,
    OperationPtr.get!_of_not_inBounds, OperationPtr.getResults!.mem_iff_exists_index]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getResults!_not_mem_or_eq_getResult
    (ctx : IRContext OpInfo) (value : ValuePtr) (op : OperationPtr) :
    value ∉ op.getResults! ctx ∨ (∃ i, i < op.getNumResults! ctx ∧ value = op.getResult i) := by
  classical
  grind [OperationPtr.getResults!.mem_iff_exists_index]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getResultTypes!_def {op : OperationPtr} :
    op.getResultTypes! ctx =
    Array.map (fun v => v.getType! ctx) (op.getResults! ctx) := by
  classical
  simp only [ValuePtr.getType!, OpResultPtr.getType!]
  grind [getResultTypes!, getResult, OpResultPtr.get!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getResultTypes!.getElem!_eq {op : OperationPtr} :
    index < op.getNumResults! ctx →
    (op.getResultTypes! ctx)[index]! = (op.getResult index).getType! ctx := by
  classical
  grind [getResultTypes!, getNumResults!, getResult, OpResultPtr.getType!, OpResultPtr.get!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getResultTypes!.getElem_eq {op : OperationPtr}
    {h : index < (op.getResultTypes! ctx).size} :
    (op.getResultTypes! ctx)[index]'h = (op.getResult index).getType! ctx := by
  classical
  simp only [getResultTypes!, getResult, OpResultPtr.getType!, OpResultPtr.get!]
  grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getOperandTypes!_def {op : OperationPtr} :
    op.getOperandTypes! ctx =
    Array.map (fun v => v.getType! ctx) (op.getOperands! ctx) := by
  classical
  simp only [getOperandTypes!, getOperands!, Array.map_map]
  congr


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getOperandTypes!.getElem!_eq {op : OperationPtr} :
    index < op.getNumOperands! ctx →
    (op.getOperandTypes! ctx)[index]! = (op.getOperand! ctx index).getType! ctx := by
  classical
  grind [getOperandTypes!, getNumOperands!, getOperand!, ValuePtr.getType!,
    OpResultPtr.getType!, BlockArgumentPtr.getType!, OpResultPtr.get!, BlockArgumentPtr.get!, BlockPtr.get!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem getOperandTypes!.getElem_eq {op : OperationPtr}
    {h : index < (op.getOperandTypes! ctx).size} :
    (op.getOperandTypes! ctx)[index]'h = (op.getOperand! ctx index).getType! ctx := by
  classical
  grind [getOperandTypes!, getOperand!, ValuePtr.getType!, OpResultPtr.getType!, BlockArgumentPtr.getType!, OpResultPtr.get!,
    BlockArgumentPtr.get!, BlockPtr.get!]


end OperationPtr

namespace OpOperandPtrPtr

attribute [local grind] InBounds

def get! (ptrPtr : OpOperandPtrPtr) (ctx : IRContext OpInfo) : Option OpOperandPtr :=
  match ptrPtr with
  | operandNextUse ptr => ptr.getNextUse! ctx
  | valueFirstUse val => val.getFirstUse! ctx


end OpOperandPtrPtr

namespace OpOperandPtrPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem get!_eq_get {ptrPtr : OpOperandPtrPtr} (hin : ptrPtr.InBounds ctx) :
    ptrPtr.get! ctx = ptrPtr.get ctx hin := by
  classical
  unfold get get!; grind


end OpOperandPtrPtr

namespace OpOperandPtrPtr

attribute [local grind] InBounds

theorem get!_of_not_inBounds {ptrPtr : OpOperandPtrPtr} (notInBounds : ¬ ptrPtr.InBounds ctx) :
    ptrPtr.get! ctx = none := by
  classical
  grind [get!, OpOperandPtr.getNextUse!, ValuePtr.getFirstUse!, OpResultPtr.getFirstUse!, BlockArgumentPtr.getFirstUse!,
    OpOperand.default_nextUse_eq, OpOperandPtr.get!_of_not_inBounds,
    OpResult.default_firstUse_eq, OpResultPtr.get!_of_not_inBounds,
    BlockArgument.default_firstUse_eq, BlockArgumentPtr.get!_of_not_inBounds,
    cases ValuePtr, cases OpOperandPtrPtr]


end OpOperandPtrPtr

namespace OpOperandPtrPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem get!_operandNextUse_eq {ptr : OpOperandPtr} {ctx : IRContext OpInfo} :
    (operandNextUse ptr).get! ctx = ptr.getNextUse! ctx := by
  classical
  grind [get!]


end OpOperandPtrPtr

namespace OpOperandPtrPtr

attribute [local grind] InBounds

@[simp, grind =]
theorem get!_valueFirstUse_eq {ptr : ValuePtr} {ctx : IRContext OpInfo} :
    (valueFirstUse ptr).get! ctx = ptr.getFirstUse! ctx := by
  classical
  grind [get!]


end OpOperandPtrPtr

namespace RegionPtr

attribute [local grind] InBounds

private def get! (ptr : RegionPtr) (ctx : IRContext OpInfo) : Region := ctx.regions[ptr]!


end RegionPtr

namespace RegionPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
private theorem get!_eq_get {ptr : RegionPtr} (hin : ptr.InBounds ctx) :
    ptr.get! ctx = ptr.get ctx hin := by
  classical
  grind [get, get!]


end RegionPtr

namespace RegionPtr

attribute [local grind] InBounds

private theorem get!_of_not_inBounds {ptr : RegionPtr} (notInBounds : ¬ ptr.InBounds ctx) :
    ptr.get! ctx = default := by
  classical
  grind [get!, InBounds]


end RegionPtr

namespace RegionPtr

attribute [local grind] InBounds

def getParent! (region : RegionPtr) (ctx : IRContext OpInfo) : Option OperationPtr :=
  (region.get! ctx).parent


end RegionPtr

namespace RegionPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getParent!_eq_getParent {region : RegionPtr} (hin : region.InBounds ctx) :
    region.getParent! ctx = region.getParent ctx hin := by
  classical
  grind [getParent, getParent!]


end RegionPtr

namespace RegionPtr

attribute [local grind] InBounds

private theorem getParent!_def {region : RegionPtr} :
    region.getParent! ctx = (region.get! ctx).parent := by rfl


end RegionPtr

namespace RegionPtr

attribute [local grind] InBounds

def getFirstBlock! (region : RegionPtr) (ctx : IRContext OpInfo) : Option BlockPtr :=
  (region.get! ctx).firstBlock


end RegionPtr

namespace RegionPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getFirstBlock!_eq_getFirstBlock {region : RegionPtr} (hin : region.InBounds ctx) :
    region.getFirstBlock! ctx = region.getFirstBlock ctx hin := by
  classical
  grind [getFirstBlock, getFirstBlock!]


end RegionPtr

namespace RegionPtr

attribute [local grind] InBounds

private theorem getFirstBlock!_def {region : RegionPtr} :
    region.getFirstBlock! ctx = (region.get! ctx).firstBlock := by rfl


end RegionPtr

namespace RegionPtr

attribute [local grind] InBounds

def getLastBlock! (region : RegionPtr) (ctx : IRContext OpInfo) : Option BlockPtr :=
  (region.get! ctx).lastBlock


end RegionPtr

namespace RegionPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem getLastBlock!_eq_getLastBlock {region : RegionPtr} (hin : region.InBounds ctx) :
    region.getLastBlock! ctx = region.getLastBlock ctx hin := by
  classical
  grind [getLastBlock, getLastBlock!]


end RegionPtr

namespace RegionPtr

attribute [local grind] InBounds

private theorem getLastBlock!_def {region : RegionPtr} :
    region.getLastBlock! ctx = (region.get! ctx).lastBlock := by rfl


end RegionPtr

namespace BlockOperandPtrPtr

attribute [local grind] InBounds

def get! (ptrPtr : BlockOperandPtrPtr) (ctx : IRContext OpInfo) : Option BlockOperandPtr :=
  match ptrPtr with
  | blockOperandNextUse ptr => ptr.getNextUse! ctx
  | blockFirstUse val => val.getFirstUse! ctx


end BlockOperandPtrPtr

namespace BlockOperandPtrPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem get!_eq_get {ptrPtr : BlockOperandPtrPtr} (hin : ptrPtr.InBounds ctx) :
    ptrPtr.get! ctx = ptrPtr.get ctx hin := by
  classical
  unfold get get!; grind


end BlockOperandPtrPtr

namespace BlockOperandPtrPtr

attribute [local grind] InBounds

theorem get!_of_not_inBounds {ptrPtr : BlockOperandPtrPtr} (notInBounds : ¬ ptrPtr.InBounds ctx) :
    ptrPtr.get! ctx = none := by
  classical
  grind [get!, BlockOperandPtr.getNextUse!, BlockPtr.getFirstUse!, BlockOperandPtr.get!_of_not_inBounds, BlockOperand.default_nextUse_eq,
    BlockPtr.get!_of_not_inBounds, Block.default_firstUse_eq, cases BlockOperandPtrPtr]


end BlockOperandPtrPtr

namespace BlockOperandPtrPtr

attribute [local grind] InBounds

@[grind =]
theorem get!_nextUse_eq {bo : BlockOperandPtr} :
    (blockOperandNextUse bo).get! ctx = bo.getNextUse! ctx := by
  classical
  grind [get!]


end BlockOperandPtrPtr

namespace BlockOperandPtrPtr

attribute [local grind] InBounds

@[grind =]
theorem get!_firstUse_eq {bl : BlockPtr} :
    (blockFirstUse bl).get! ctx = bl.getFirstUse! ctx := by
  classical
  grind [get!]


end BlockOperandPtrPtr

namespace OperationPtr

attribute [local grind] InBounds

def getParentRegion! (op : OperationPtr) (ctx : IRContext OpInfo) : Option RegionPtr := do
  let block ← op.getParent! ctx
  block.getParent! ctx


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =]
theorem getParentRegion!_eq_some_iff {op : OperationPtr} :
    op.getParentRegion! ctx = some region ↔
      ∃ block,
        op.getParent! ctx = some block ∧
        block.getParent! ctx = some region := by
  classical
  simp only [OperationPtr.getParentRegion!, bind, Option.bind]
  grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getParentRegion!_eq_some_of_parent_of_parent {op : OperationPtr} :
    op.getParent! ctx = some block →
    block.getParent! ctx = some region →
    op.getParentRegion! ctx = some region := by
  classical
  grind [OperationPtr.getParentRegion!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[expose]
def getParentOp! (op : OperationPtr) (ctx : IRContext OpInfo) : Option OperationPtr := do
  let region ← op.getParentRegion! ctx
  region.getParent! ctx


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem getParentOp!_eq_some_iff {child parent : OperationPtr} {ctx : IRContext OpInfo} :
    child.getParentOp! ctx = some parent ↔
      ∃ block region,
        child.getParent! ctx = some block ∧
        block.getParent! ctx = some region ∧
        region.getParent! ctx = some parent := by
  classical
  simp only [OperationPtr.getParentOp!, bind, Option.bind]
  grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def hasUses!.loop (op : OperationPtr) (ctx : IRContext OpInfo) (index : Nat) : Bool :=
  if ((op.getResult index).getFirstUse! ctx).isSome then
    true
  else
    match index with
    | 0 => false
    | index' + 1 => hasUses!.loop op ctx index'


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

def hasUses! (op : OperationPtr) (ctx : IRContext OpInfo) : Bool :=
  let numResults := op.getNumResults! ctx
  if numResults = 0 then
    false
  else
    hasUses!.loop op ctx (numResults - 1)


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem hasUses!.loop_eq_hasUses_loop {op : OperationPtr} (ctx : IRContext OpInfo) (index : Nat)
    (opIn : op.InBounds ctx)
    (hresult : index < op.getNumResults ctx := by grind) :
    hasUses!.loop op ctx index = hasUses.loop op ctx index opIn hresult := by
  classical
  induction index
  · grind [hasUses!.loop, hasUses.loop]
  · simp only [hasUses!.loop, hasUses.loop]
    grind


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

@[grind =_, eq_bang ←]
theorem hasUses!_eq_hasUses {op : OperationPtr} (hin : op.InBounds ctx) :
    op.hasUses! ctx = op.hasUses ctx hin := by
  classical
  grind [hasUses!.loop_eq_hasUses_loop, hasUses!, hasUses]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem hasUses!.loop_eq_true_iff {op : OperationPtr} {index : Nat} :
    hasUses!.loop op ctx index = true ↔
    ∃ index' ≤ index, (ValuePtr.opResult (op.getResult index')).hasUses! ctx := by
  classical
  induction index <;> grind [hasUses!.loop, ValuePtr.hasUses!]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem hasUses!_eq_true_iff_hasUses!_getResult {op : OperationPtr} :
    op.hasUses! ctx = true ↔
    ∃ index < op.getNumResults! ctx, (ValuePtr.opResult (op.getResult index)).hasUses! ctx := by
  classical
  grind [hasUses!, hasUses!.loop_eq_true_iff]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem hasUses!_eq_false_iff_hasUses!_getResult_eq_false {op : OperationPtr} :
    op.hasUses! ctx = false ↔
    ∀ index < op.getNumResults! ctx, (ValuePtr.opResult (op.getResult index)).hasUses! ctx = false := by
  classical
  grind [hasUses!_eq_true_iff_hasUses!_getResult]


end OperationPtr

namespace OperationPtr

attribute [local grind] InBounds

theorem hasUses!_eq_false_iff_hasUses!_opResult_eq_false {op : OperationPtr}
    (inBounds : op.InBounds ctx) :
    (op.hasUses! ctx = false ↔
    ∀ (opResult : OpResultPtr), opResult.InBounds ctx → opResult.op = op → (opResult : ValuePtr).hasUses! ctx = false) := by
  classical
  simp [hasUses!_eq_false_iff_hasUses!_getResult_eq_false]
  grind [OpResultPtr.inBounds_def, getResult, cases OpResultPtr]


end OperationPtr

def ValuePtr.getParentRegion! (value : ValuePtr) (ctx : IRContext OpInfo) : Option RegionPtr :=
  match value with
  | .opResult result => result.op.getParentRegion! ctx
  | .blockArgument argument => argument.block.getParent! ctx


def BlockPtr.getSuccessors! (block : BlockPtr) (ctx : IRContext OpInfo) : Array BlockPtr :=
  let term := block.getLastOp! ctx
  match term with
  | none => #[]
  | some term => term.getSuccessors! ctx



