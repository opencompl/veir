module

public import Veir.Pass
import Veir.Passes.RegisterAllocation.Helper
import Veir.Rewriter.WfRewriter
import Std.Data.HashSet

namespace Veir

namespace RegisterSpilling

/-!
  Pass that ensure that all blocks can be allocated in `availableRegisters` by inserting spills and reloads.

  High-level algorithm for each basic block:
  1. Do backwards walk on block and record for every op which SSA values are last used ("die" at that op)
  2. Move block arguments that are not precoloured into `state.loadedValues`.
     `state.loadedValues` holds SSA values that are currently in a register, ordered by when they were loaded (oldest first)
  3. Do forward walk on block.
     `state.slots`: Map from SSA value that was spilled to the new SSA value that is returned by the spill op that was used to put the original value on the stack
     For every op:
     3.1 Check if (loadedValues union srcOperands) are larger than number of available registers
         If so, evict the loadedValues that were loaded first (FIFO) to memory.
         Values that are used as operands in that operation are not evicted.
     3.2 Check if all operands are in loadedValues.
         If not, insert reload operations (throw error if there is no slot that holds the value)
     3.3 Check which SSA values are last used at an op. Remove them from loadedValues
     3.4 Check if (loadedValues union opResults) are larger than number of available registers
         If so, evict the loadedValues that were loaded first (FIFO) to memory

  Precoloured values (preallocated to a physical register such as `x0` or `x10`) are ignored. They do not enter `state.loadedValues` and are never spilled/reloaded.
-/

/--
check if value is preallocated to a physical register
-/
def isPrecoloured (ctx : WfIRContext OpCode) (value : ValuePtr) : Bool :=
  (physicalRegister? ctx value).isSome

/--
The number of registers that the values of `block` that are not precoloured can use:
the size of the pool of `renameToPhysicalRegisters` (see `availableRegisters`).
-/
def numAvailableRegisters (ctx : WfIRContext OpCode) (block : BlockPtr) : Nat := Id.run do
  let mut values : Array ValuePtr := (Array.range (block.getNumArguments! ctx.raw)).map
    fun i => ValuePtr.blockArgument { block, index := i }
  let mut op? := block.getFirstOp! ctx.raw
  while let some op := op? do
    op? := op.getNextOp! ctx.raw
    values := values ++ op.getResults! ctx.raw
  return (availableRegisters ctx values.toList).length

/-- The spiller's state while walking a block forward. -/
structure SpillState where
  /--  Values currently assumed to be in a register, in the order they were loaded,
  meaning the value at `loadedValues[0]` has been in the register file the longest.   -/
  loadedValues : Array ValuePtr := #[]
  /-- The stack slot (spill result) of every value spilled so far. -/
  slots : Std.HashMap ValuePtr ValuePtr := ∅
  /-- For a reloaded value, the `reload` result that currently holds it. -/
  current : Std.HashMap ValuePtr ValuePtr := ∅

/--
  Spill `value` to riscv.stack with spill. insert that operation before op
-/
def insertSpill (ctx : WfIRContext OpCode) (op : OperationPtr) (value: ValuePtr):
    Except String (WfIRContext OpCode × ValuePtr) := do
  let some (ctx, spill) := WfRewriter.createOp! ctx Riscv_RegAlloc.spill
      #[(RegisterType.mk .stack none : TypeAttr)] #[value] #[] #[]
      ()
      (some (.before op))
    | throw "register spilling could not create a spill instruction"
  let slot : ValuePtr := spill.getResult 0
  return (ctx, slot)

/--
Evict `value` from the registers before `op`: store it to a fresh slot unless it already has
one, in which case the slot still holds it and no store is needed.
-/
def evictValue (ctx : WfIRContext OpCode) (state : SpillState) (op : OperationPtr)
    (value : ValuePtr) : Except String (WfIRContext OpCode × SpillState) := do
  let state := { state with loadedValues := state.loadedValues.erase value }
  if state.slots.contains value then return (ctx, state)
  let (ctx, slot) ← insertSpill ctx op value
  return (ctx, { state with slots := state.slots.insert value slot })

/--
Evict loaded values until all values `needed` by `op` fit in the registers.
FIFO is used for evicting from the `loadedValues`.
 Values in `needed` are never evicted.
-/
def evict (ctx : WfIRContext OpCode) (state : SpillState) (op : OperationPtr)
    (needed : Std.HashSet ValuePtr) (numRegisters : Nat) :
    Except String (WfIRContext OpCode × SpillState) := do
  let evictable := state.loadedValues.filter (!needed.contains ·)
  -- check if the number of currently loaded + for the next op needed registers is larger than the number of available registers
  let numberToEvict := (needed.insertMany state.loadedValues).size - numRegisters
  if evictable.size < numberToEvict then
    throw s!"register spilling: operation needs more than {numRegisters} registers"
  -- Future work: choose better eviction heuristic than FIFO
  let mut ctx := ctx
  let mut state := state
  for value in evictable.take numberToEvict do
    (ctx, state) ← evictValue ctx state op value
  return (ctx, state)

/--
Reload the value stored in `slot` before `op`. The operands of `op` are left as they are;
the slot map records where the value lives.
-/
def insertReload (ctx : WfIRContext OpCode) (op : OperationPtr) (slot : ValuePtr) :
    Except String (WfIRContext OpCode × ValuePtr) := do
  let some (ctx, reload) := WfRewriter.createOp! ctx Riscv_RegAlloc.reload
      #[RegisterType.mk] #[slot] #[] #[]
      ()
      (some (.before op))
    | throw "register spilling could not create a reload"
  return (ctx, (reload.getResult 0))

/--
Spill around one operation, as described in the module docstring: evict to make room for
the operands that must be reloaded, reload them, free the operands that die here, and make
room for the results.
-/
def spillOp (ctx : WfIRContext OpCode) (state : SpillState)
    (lastUses : Std.HashMap OperationPtr (Std.HashSet ValuePtr)) (numRegisters : Nat)
    (op : OperationPtr) : Except String (WfIRContext OpCode × SpillState) := do
  let mut ctx := ctx
  let mut state := state

  let operands := (op.getOperands! ctx.raw).filter (!isPrecoloured ctx ·)

  -- evict enough values that all operands fit into registers
  (ctx, state) <- evict ctx state op (Std.HashSet.ofArray operands) numRegisters

  -- Reload operands, if needed
  for value in operands do
    if state.loadedValues.contains value then continue
    let some slot := state.slots[value]?
      | throw "register spilling found an operand that is neither in a register nor spilled"
    let (ctx', reloaded) ← insertReload ctx op slot
    ctx := ctx'
    state := { state with
              loadedValues := state.loadedValues.push value
              current := state.current.insert value reloaded }

  -- Point the operands of `op` at their reloaded copies.
  for i in [0:op.getNumOperands! ctx.raw] do
    let value := op.getOperand! ctx.raw i
    if let some reloaded := state.current[value]? then
      ctx := WfRewriter.replaceOperand! ctx (op.getOpOperand i) reloaded

  -- Operands used for the last time free their registers.
  for value in lastUses.getD op ∅ do
    state := { state with loadedValues := state.loadedValues.erase value }

  let results := (op.getResults! ctx.raw).filter (!isPrecoloured ctx ·)
  (ctx, state) <- evict ctx state op (Std.HashSet.ofArray results) numRegisters

  -- add results to loadedValues (if they have uses, otherwise they can just be discarded)
  for result in results do
    if result.hasUses! ctx.raw then
      state := { state with loadedValues := state.loadedValues.push result }

  return (ctx, state)

/--
Spill around `op` and every operation after it in its block, walking forward.

`fuel` bounds the number of operations visited. It is only there so that the function
terminates, which the proofs about this pass need: `spillBlock` passes a bound that is never
reached.
-/
def spillOps (ctx : WfIRContext OpCode) (state : SpillState)
    (lastUses : Std.HashMap OperationPtr (Std.HashSet ValuePtr)) (numRegisters : Nat) :
    Nat → Option OperationPtr → Except String (WfIRContext OpCode × SpillState)
  | _, none => return (ctx, state)
  | 0, some _ => throw "register spilling ran out of fuel while walking a block"
  | fuel + 1, some op => do
    let (ctx, state) ← spillOp ctx state lastUses numRegisters op
    spillOps ctx state lastUses numRegisters fuel (op.getNextOp! ctx.raw)

/--
Backwards walk to record last time any value is used
-/
partial def lastUsesFrom (ctx : WfIRContext OpCode) (op : Option OperationPtr)
    (seenValues : Std.HashSet ValuePtr) (lastUses : Std.HashMap OperationPtr (Std.HashSet ValuePtr)) :
    Std.HashMap OperationPtr (Std.HashSet ValuePtr) :=
  match op with
  | none => lastUses
  | some op =>
    let operands := op.getOperands! ctx.raw
    let dyingOperands := Std.HashSet.ofArray (operands.filter (!seenValues.contains ·))
    lastUsesFrom ctx (op.getPrevOp! ctx.raw) (seenValues.insertMany operands) (lastUses.insert op dyingOperands)

/--
Spiller supports integer registers that are unallocated or allocated to a physical register.
Spiller rejects blocks that contain:
- `riscv.stack` type registers
- virtual registers (such as `riscv.reg<j0>`)
-/
def checkSpillable (ctx : WfIRContext OpCode) (block : BlockPtr) : Except String Unit := do
  let checkValue (value : ValuePtr) : Except String Unit := do
    let .registerType reg := (value.getType! ctx.raw).val | return
    match reg.cls with
    | .stack => throw s!"register spilling does not support stack registers, got {reg}"
    | .int =>
      if reg.index.any (· < 0) then
        throw s!"register spilling does not support virtual registers, got {reg}"
  for i in [0:block.getNumArguments! ctx.raw] do
    checkValue (.blockArgument { block, index := i })
  let mut op? := block.getFirstOp! ctx.raw
  while let some op := op? do
    op? := op.getNextOp! ctx.raw
    for result in op.getResults! ctx.raw do
      checkValue result

/--
Spill the values of `block` so that at most `numRegisters` are in registers at any point.
Return the context with the spill code inserted and, for every spilled value, its slot.
-/
def spillBlock (ctx : WfIRContext OpCode) (block : BlockPtr)
    (numRegisters : Nat) :
    Except String (WfIRContext OpCode × Std.HashMap ValuePtr ValuePtr) := do

  -- Walk the operations in reverse and store for every operation the values that die there.
  let lastUses := lastUsesFrom ctx (block.getLastOp! ctx.raw) ∅ ∅

  -- At the start of the pass, loadedValues contains the block arguments
  -- Arguments that are precoloured or not used are ignored (and not put in loadedValues)
  let mut loadedValues := #[]
  for i in [0:block.getNumArguments! ctx.raw] do
    let argument : ValuePtr := .blockArgument { block, index := i }
    if !isPrecoloured ctx argument && argument.hasUses! ctx.raw then
      loadedValues := loadedValues.push argument

  -- The walk visits each operation of the block once, so the number of operations in the
  -- context is enough fuel.
  let (ctx, state) ← spillOps ctx { loadedValues } lastUses numRegisters
    ctx.raw.operations.size (block.getFirstOp! ctx.raw)
  return (ctx, state.slots)

end RegisterSpilling

def RegisterSpillingPass.impl (ctx : WfIRContext OpCode) (op : OperationPtr)
  (_ : op.InBounds ctx.raw) : ExceptT String IO (WfIRContext OpCode) := do
  let funcs ← allocatableFunctions ctx op
  for (_, entry) in funcs do
    RegisterSpilling.checkSpillable ctx entry
  let mut ctx := ctx
  for (_, entry) in funcs do
      let numRegisters := RegisterSpilling.numAvailableRegisters ctx entry
      (ctx, _) ← RegisterSpilling.spillBlock ctx entry numRegisters
  return ctx

public def RegisterSpillingPass : Pass OpCode :=
  { name := "register-spilling-riscv64"
    description := "Spill values to the stack to ensure the number of live values never exceeds the number of registers."
    run := fun _ => RegisterSpillingPass.impl }

end Veir
