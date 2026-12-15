module

public import Veir.Passes.RegisterAllocation.RegisterStack
public import Veir.Rewriter.WfRewriter
public import Veir.GlobalOpInfo

namespace Veir

public section
/--
Assign a virtual register to an unassigned register-typed SSA value, updating its type in the context.
Each register class is allocated from its own stack, either from `intStack` for integer register or from `slotStack` for stack slot.
Preserve existing assignments and reject values with non-register types.
-/
def allocateRegister (ctx : WfIRContext OpCode) (value : ValuePtr)
    (intStack : RegisterStack .int) (slotStack : RegisterStack .stack) :
    Except String (WfIRContext OpCode × RegisterStack .int × RegisterStack .stack × RegisterType) := do
  let .registerType reg := (value.getType! ctx.raw).val
    | throw "expected a register-typed value"
  if reg.index.isSome then return (ctx, intStack, slotStack, reg)
  match reg.cls with
  | .int =>
    let (reg, intStack) := intStack.pop
    return (WfRewriter.setType! ctx value reg, intStack, slotStack, reg)
  | .stack =>
    let (reg, slotStack) := slotStack.pop
    return (WfRewriter.setType! ctx value reg, intStack, slotStack, reg)
  | .float => throw "register allocation does not support float registers"

/--
Allocate virtual registers for an operation and all preceding operations by traversing backward.
For each operation, allocate registers for all unallocated results before releasing reusable virtual registers.
Each register class is allocated from its own stack, either from `intStack` for integer register or from `slotStack` for stack slot.
With `collectValues`, collect results in forward order for the subsequent physical renaming round.
Termination is guaranteed by the finite number of operations in the block.
-/
partial def allocateOps (ctx: WfIRContext OpCode) (op: Option OperationPtr)
    (intStack : RegisterStack .int) (slotStack : RegisterStack .stack) (collectValues : Bool)
    (values : List ValuePtr := []) :
    Except String (WfIRContext OpCode × RegisterStack .int × RegisterStack .stack × List ValuePtr) := do
    let some op := op | return (ctx, intStack, slotStack, values)
    let results := op.getResults! ctx.raw
    let values := if collectValues then results.toList ++ values else values
    let mut ctx := ctx
    let mut intStack := intStack
    let mut slotStack := slotStack
    let mut resultRegs : Array RegisterType := #[]

    for result in results do
        let (newCtx, newIntStack, newSlotStack, reg) ← allocateRegister ctx result intStack slotStack
        ctx := newCtx
        intStack := newIntStack
        slotStack := newSlotStack
        resultRegs := resultRegs.push reg

    for reg in resultRegs do
        if let some index := reg.index.filter (· < 0) then
            match reg.cls with
            | .int => intStack := intStack.push index
            | .stack => slotStack := slotStack.push index
            -- Float registers are never allocated, so none is released.
            | .float => pure ()

    for operand in op.getOperands! ctx.raw do
        let (newCtx, newIntStack, newSlotStack, _) ← allocateRegister ctx operand intStack slotStack
        ctx := newCtx
        intStack := newIntStack
        slotStack := newSlotStack

    allocateOps ctx (op.getPrevOp! ctx.raw) intStack slotStack collectValues values

/--
Allocate virtual registers for all operations in a block, traversing backwards with empty register stacks.
With `collectValues`, returns all block arguments and operation results of every register class (integer registers and stack slots)
in forward order.
-/
def allocateBlock (ctx : WfIRContext OpCode) (block : BlockPtr) (collectValues : Bool := false) :
    Except String (WfIRContext OpCode × List ValuePtr) := do
  let (ctx, _, _, values) ← allocateOps ctx (block.getLastOp! ctx.raw) default default collectValues
  let values := if collectValues then
      (List.range (block.getNumArguments! ctx.raw)).map
        (fun i => ValuePtr.blockArgument { block, index := i }) ++ values
    else values
  return (ctx, values)
end
end Veir
