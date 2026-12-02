module

public import Veir.Pass
import Veir.Passes.RegisterAllocation.Helper
import Veir.Rewriter.ContextExtension
import Std.Data.HashSet

namespace Veir
namespace RegisterSpilling

/-- A metadata query, not an allocation test. -/
def isPrecoloured (ctx : WfIRContext OpCode) (value : ValuePtr)
    (hv : value.InBounds ctx.raw := by grind) : Bool :=
  (physicalRegister? ctx value hv).isSome

def numAvailableRegisters (ctx : WfIRContext OpCode) (block : BlockPtr)
    (_hblock : block.InBounds ctx.raw) : Nat := Id.run do
  let mut values := block.argumentPtrs ctx.raw _hblock
  let mut current : {next : Option OperationPtr // next.maybe OperationPtr.InBounds ctx.raw} :=
    ⟨block.getFirstOp ctx.raw _hblock, by grind⟩
  while hc : current.val.isSome do
    let op := current.val.get hc
    have hop : op.InBounds ctx.raw := by grind
    current := ⟨op.getNextOp ctx.raw hop, by grind⟩
    values := values ++ (op.getResults ctx.raw hop).attach.map fun value =>
      ⟨value.val, OperationPtr.getResults_mem_inBounds hop value.val value.property⟩
  return (availableRegisters ctx (values.toList.map (·.val)) (by
    intro value hv
    obtain ⟨certified, _, rfl⟩ := List.mem_map.mp hv
    exact certified.property)).length

/-- Original logical values stay tied to the input snapshot; spill/reload results belong to `ctx`. -/
structure SpillStateOf (oldValues currentValues : ValuePtr → Prop) where
  loadedValues : Array ValuePtr := #[]
  slots : Std.HashMap ValuePtr ValuePtr := ∅
  current : Std.HashMap ValuePtr ValuePtr := ∅
  loadedIn : ∀ v ∈ loadedValues, oldValues v := by grind
  slotsIn : ∀ (key v : ValuePtr), slots[key]? = some v → currentValues v := by grind
  currentIn : ∀ (key v : ValuePtr), current[key]? = some v → currentValues v := by grind

abbrev SpillState (initial ctx : WfIRContext OpCode) :=
  SpillStateOf (fun v => v.InBounds initial.raw) (fun v => v.InBounds ctx.raw)

@[inline]
private def SpillState.transport {initial ctx : WfIRContext OpCode}
    (state : SpillState initial ctx) (extension : ContextExtension ctx) : SpillState initial extension.ctx := {
  loadedValues := state.loadedValues
  slots := state.slots
  current := state.current
  loadedIn := state.loadedIn
  slotsIn := by intro key v hv; exact extension.value_inBounds (state.slotsIn key v hv)
  currentIn := by intro key v hv; exact extension.value_inBounds (state.currentIn key v hv) }

namespace SpillStateOf
export SpillState (transport)
end SpillStateOf

structure SpillExecutionOf (oldBounds : GenericPtr → Prop) (oldValues : ValuePtr → Prop) where
  extension : ContextExtensionOf (OpInfo := OpCode) oldBounds
  state : SpillStateOf oldValues (fun v => v.InBounds extension.ctx.raw)

abbrev SpillExecution (initial : WfIRContext OpCode) :=
  SpillExecutionOf (fun ptr => ptr.InBounds initial.raw) (fun v => v.InBounds initial.raw)

@[inline]
private def insertSpill (ctx : WfIRContext OpCode) (op : OperationPtr) (value : ValuePtr)
    (hop : op.InBounds ctx.raw) (hv : value.InBounds ctx.raw) :
    Except String (ContextExtension.CreatedValue ctx) := do
  let some result := (ContextExtension.refl ctx).createValue (OpCode.riscv_regalloc .spill)
    (RegisterType.mk .stack none) #[value] () (some (.before op))
    | throw "register spilling could not create a spill instruction"
  return result

@[inline]
private def insertReload (ctx : WfIRContext OpCode) (op : OperationPtr) (slot : ValuePtr)
    (hop : op.InBounds ctx.raw) (hslot : slot.InBounds ctx.raw) :
    Except String (ContextExtension.CreatedValue ctx) := do
  let some result := (ContextExtension.refl ctx).createValue (OpCode.riscv_regalloc .reload)
    RegisterType.mk #[slot] () (some (.before op))
    | throw "register spilling could not create a reload"
  return result

@[inline]
private def evictValue {initial : WfIRContext OpCode} (execution : SpillExecution initial)
    (op : OperationPtr) (value : ValuePtr) (hop : op.InBounds initial.raw) (hv : value.InBounds initial.raw) :
    Except String (SpillExecution initial) := do
  let state : SpillState initial execution.extension.ctx := {
    execution.state with
    loadedValues := execution.state.loadedValues.erase value
    loadedIn := by
      intro v hv
      exact execution.state.loadedIn v (Array.mem_of_mem_erase hv) }
  if state.slots.contains value then return { execution with state }
  let created ← insertSpill execution.extension.ctx op value
    (execution.extension.operation_inBounds hop) (execution.extension.value_inBounds hv)
  let state := state.transport created.extension
  let hslots := state.slotsIn
  return {
    extension := execution.extension.trans created.extension
    state := { state with
      slots := state.slots.insert value created.value
      slotsIn := by
        intro key v h
        change v.InBounds created.extension.ctx.raw
        have hnew := created.valueIn
        grind } }

@[inline]
private def evict {initial : WfIRContext OpCode} (execution : SpillExecution initial)
    (op : OperationPtr) (hop : op.InBounds initial.raw)
    (needed : Std.HashSet ValuePtr) (numRegisters : Nat) : Except String (SpillExecution initial) := do
  let evictable := execution.state.loadedValues.filter (!needed.contains ·)
  let numberToEvict := (needed.insertMany execution.state.loadedValues).size - numRegisters
  if evictable.size < numberToEvict then
    throw s!"register spilling: operation needs more than {numRegisters} registers"
  have hvalues : ∀ v ∈ evictable.take numberToEvict, v.InBounds initial.raw := by
    intro v hv
    apply execution.state.loadedIn
    grind
  let mut execution := execution
  for value in (evictable.take numberToEvict).attach do
    execution ← evictValue execution op value.val hop (hvalues value.val value.property)
  return execution

/-- Read-only snapshot: no input context is retained while the spiller mutates its successor. -/
structure SpillOperationOf (oldOps : OperationPtr → Prop) (oldValues : ValuePtr → Prop)
    (oldUses : OpOperandPtr → Prop) where
  op : OperationPtr
  operands : Array ValuePtr
  results : Array ValuePtr
  uses : Array {operand : OpOperandPtr // oldUses operand}
  opIn : oldOps op
  operandsIn : ∀ v ∈ operands, oldValues v
  resultsIn : ∀ v ∈ results, oldValues v

abbrev SpillOperation (initial : WfIRContext OpCode) :=
  SpillOperationOf (fun op => op.InBounds initial.raw) (fun v => v.InBounds initial.raw)
    (fun operand => operand.InBounds initial.raw)

private def snapshotBlock (ctx : WfIRContext OpCode) (block : BlockPtr)
    (hblock : block.InBounds ctx.raw) : Array (SpillOperation ctx) := Id.run do
  let mut result := #[]
  let mut next : {ptr : Option OperationPtr // ptr.maybe OperationPtr.InBounds ctx.raw} :=
    ⟨block.getFirstOp ctx.raw, by grind⟩
  while h : next.val.isSome do
    let op := next.val.get h
    have hop : op.InBounds ctx.raw := by grind
    next := ⟨op.getNextOp ctx.raw, by grind⟩
    let operands := (op.getOperands ctx.raw hop).attach.filter fun value =>
      !isPrecoloured ctx value.val (OperationPtr.getOperands_inBounds (by grind) hop value.property)
    let results := (op.getResults ctx.raw hop).attach.filter fun value =>
      !isPrecoloured ctx value.val (OperationPtr.getResults_mem_inBounds hop value.val value.property)
    result := result.push {
      op, operands := operands.map (·.val), results := results.map (·.val)
      uses := op.operandPtrs ctx.raw hop, opIn := hop
      operandsIn := by
        intro v hv
        obtain ⟨value, _, rfl⟩ := Array.mem_map.mp hv
        exact OperationPtr.getOperands_inBounds (by grind) hop value.property
      resultsIn := by
        intro v hv
        obtain ⟨value, _, rfl⟩ := Array.mem_map.mp hv
        exact OperationPtr.getResults_mem_inBounds hop value.val value.property }
  return result

/-- Spill around an original operation; inserted spill/reload operations are not revisited. -/
@[inline]
def spillOp {initial : WfIRContext OpCode} (execution : SpillExecution initial)
    (lastUses : Std.HashMap OperationPtr (Std.HashSet ValuePtr)) (numRegisters : Nat)
    (snapshot : SpillOperation initial) : Except String (SpillExecution initial) := do
  let op := snapshot.op
  have hop := snapshot.opIn
  let operands := snapshot.operands
  have hoper := snapshot.operandsIn
  let mut execution ← evict execution op hop (Std.HashSet.ofArray operands) numRegisters
  for value in operands.attach do
    if execution.state.loadedValues.contains value.val then continue
    rlet some slot := execution.state.slots[value.val]?
      | throw "register spilling found an operand that is neither in a register nor spilled"
    have hslot : slot.InBounds execution.extension.ctx.raw := by
      have h := execution.state.slotsIn value.val slot
      grind
    let created ← insertReload execution.extension.ctx op slot
      (execution.extension.operation_inBounds hop) hslot
    let state := execution.state.transport created.extension
    let hcurrent := state.currentIn
    execution := {
      extension := execution.extension.trans created.extension
      state := { state with
        loadedValues := state.loadedValues.push value.val
        current := state.current.insert value.val created.value
        loadedIn := by
          intro v hv
          simp only [Array.mem_push] at hv
          rcases hv with hv | rfl
          · exact state.loadedIn v hv
          · exact hoper value.val value.property
        currentIn := by
          intro key v h
          change v.InBounds created.extension.ctx.raw
          have hnew := created.valueIn
          grind } }
  for operand in snapshot.uses do
    have hoperand := execution.extension.operand_inBounds operand.property
    let value := operand.val.getValue execution.extension.ctx.raw
    match hlookup : execution.state.current[value]? with
    | none => pure ()
    | some reloaded =>
      have hreloaded := execution.state.currentIn value reloaded hlookup
      let delta := (ContextExtension.refl execution.extension.ctx).replaceOperand operand.val reloaded
        (by simpa using hoperand) (by simpa using hreloaded)
      execution := ⟨execution.extension.trans delta, execution.state.transport delta⟩
  for value in lastUses.getD op ∅ do
    let state := execution.state
    execution := { execution with state := { state with
      loadedValues := state.loadedValues.erase value
      loadedIn := by intro v hv; exact state.loadedIn v (Array.mem_of_mem_erase hv) } }
  let results := snapshot.results
  have hresults := snapshot.resultsIn
  execution ← evict execution op hop (Std.HashSet.ofArray results) numRegisters
  for result in results.attach do
    if result.val.hasUses execution.extension.ctx.raw then
      let state := execution.state
      execution := { execution with state := { state with
        loadedValues := state.loadedValues.push result.val
        loadedIn := by
          intro v hv
          simp only [Array.mem_push] at hv
          rcases hv with hv | rfl
          · exact state.loadedIn v hv
          · exact hresults result.val result.property } }
  return execution

/-- Walk a snapshot of the original next links. -/
@[inline]
def spillOps {initial : WfIRContext OpCode} (execution : SpillExecution initial)
    (lastUses : Std.HashMap OperationPtr (Std.HashSet ValuePtr)) (numRegisters : Nat)
    (operations : Array (SpillOperation initial)) : Except String (SpillExecution initial) := do
  let mut execution := execution
  for snapshot in operations do
    execution ← spillOp execution lastUses numRegisters snapshot
  return execution

partial def lastUsesFrom (ctx : WfIRContext OpCode) (op : Option OperationPtr)
    (seenValues : Std.HashSet ValuePtr) (lastUses : Std.HashMap OperationPtr (Std.HashSet ValuePtr))
    (hop : op.maybe OperationPtr.InBounds ctx.raw := by grind) :
    Std.HashMap OperationPtr (Std.HashSet ValuePtr) :=
  match hcurrent : op with
  | none => lastUses
  | some current =>
    have hcurrentIn : current.InBounds ctx.raw := by grind
    let operands := current.getOperands ctx.raw hcurrentIn
    let dyingOperands := Std.HashSet.ofArray (operands.filter (!seenValues.contains ·))
    lastUsesFrom ctx (current.getPrevOp ctx.raw hcurrentIn) (seenValues.insertMany operands)
      (lastUses.insert current dyingOperands) (by grind)

def checkSpillable (ctx : WfIRContext OpCode) (block : BlockPtr)
    (hblock : block.InBounds ctx.raw := by grind) : Except String Unit := do
  let checkValue (value : ValuePtr) (hv : value.InBounds ctx.raw) : Except String Unit := do
    let .registerType reg := (value.getType ctx.raw hv).val | return
    match reg.cls with
    | .stack => throw s!"register spilling does not support stack registers, got {reg}"
    | .int =>
      if reg.index.any (· < 0) then
        throw s!"register spilling does not support virtual registers, got {reg}"
  for argument in block.argumentPtrs ctx.raw hblock do
    checkValue argument.val argument.property
  let mut current : {next : Option OperationPtr // next.maybe OperationPtr.InBounds ctx.raw} :=
    ⟨block.getFirstOp ctx.raw hblock, by grind⟩
  while hc : current.val.isSome do
    let op := current.val.get hc
    have hop : op.InBounds ctx.raw := by grind
    current := ⟨op.getNextOp ctx.raw hop, by grind⟩
    for result in (op.getResults ctx.raw hop).attach do
      checkValue result.val (OperationPtr.getResults_mem_inBounds hop result.val result.property)

def spillBlock (ctx : WfIRContext OpCode) (block : BlockPtr) (numRegisters : Nat)
    (hblock : block.InBounds ctx.raw) : Except String (SpillExecution ctx) := do
  let lastUses := lastUsesFrom ctx (block.getLastOp ctx.raw) ∅ ∅
  let operations := snapshotBlock ctx block hblock
  let loaded := (block.argumentPtrs ctx.raw hblock).filter fun v =>
    !isPrecoloured ctx v.val v.property && v.val.hasUses ctx.raw v.property
  let loadedValues : Array ValuePtr := loaded.map (·.val)
  have hloaded : ∀ (v : ValuePtr), v ∈ loadedValues → v.InBounds ctx.raw := by
    intro v hv
    obtain ⟨value, _, rfl⟩ := Array.mem_map.mp hv
    exact value.property
  let execution : SpillExecution ctx :=
    ⟨ContextExtension.refl ctx, { loadedValues, loadedIn := hloaded }⟩
  spillOps execution lastUses numRegisters operations

end RegisterSpilling

def RegisterSpillingPass.impl (ctx : WfIRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx.raw) : ExceptT String IO {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := do
  let funcs ← allocatableFunctions ctx op hop
  for (_, entry) in funcs do
    RegisterSpilling.checkSpillable ctx entry.val
  let mut extension := ContextExtension.refl ctx
  for (_, entry) in funcs do
    have hentry := extension.block_inBounds entry.property
    let numRegisters := RegisterSpilling.numAvailableRegisters extension.ctx entry.val hentry
    let result ← RegisterSpilling.spillBlock extension.ctx entry.val numRegisters hentry
    extension := extension.trans result.extension
  return ⟨extension.ctx, extension.operation_inBounds hop⟩

public def RegisterSpillingPass : Pass OpCode :=
  { name := "register-spilling-riscv64"
    description := "Spill values to the stack to ensure the number of live values never exceeds the number of registers."
    run := fun _ => RegisterSpillingPass.impl }

end Veir
