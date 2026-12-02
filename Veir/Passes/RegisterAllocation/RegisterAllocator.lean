module

public import Veir.Passes.RegisterAllocation.RegisterStack
public import Veir.Rewriter.WfRewriter
public import Veir.GlobalOpInfo

namespace Veir

public section

structure AllocateRegisterResult (oldCtx : WfIRContext OpCode) where
  ctx : WfIRContext OpCode
  intStack : RegisterStack .int
  slotStack : RegisterStack .stack
  reg : RegisterType
  inBounds : ∀ ptr : GenericPtr, ptr.InBounds ctx.raw ↔ ptr.InBounds oldCtx.raw

/-- Assign a virtual register to an unassigned register-typed SSA value. -/
def allocateRegister (ctx : WfIRContext OpCode) (value : ValuePtr)
    (intStack : RegisterStack .int) (slotStack : RegisterStack .stack)
    (hvalue : value.InBounds ctx.raw) : Except String (AllocateRegisterResult ctx) := do
  let .registerType reg := (value.getType ctx.raw).val
    | throw "expected a register-typed value"
  if reg.index.isSome then return ⟨ctx, intStack, slotStack, reg, by grind⟩
  match reg.cls with
  | .int =>
    let (reg, intStack) := intStack.pop
    return ⟨WfRewriter.setType ctx value reg hvalue, intStack, slotStack, reg,
      fun _ => WfRewriter.setType_inBounds_iff⟩
  | .stack =>
    let (reg, slotStack) := slotStack.pop
    return ⟨WfRewriter.setType ctx value reg hvalue, intStack, slotStack, reg,
      fun _ => WfRewriter.setType_inBounds_iff⟩

structure AllocateOpsResult (oldCtx : WfIRContext OpCode) where
  ctx : WfIRContext OpCode
  intStack : RegisterStack .int
  slotStack : RegisterStack .stack
  values : List ValuePtr
  valuesInBounds : ∀ value ∈ values, value.InBounds ctx.raw
  inBounds : ∀ ptr : GenericPtr, ptr.InBounds ctx.raw ↔ ptr.InBounds oldCtx.raw

/-- Allocate virtual registers while traversing operations backwards. -/
partial def allocateOps (ctx : WfIRContext OpCode) (op? : Option OperationPtr)
    (opIn : ∀ op, op? = some op → op.InBounds ctx.raw)
    (intStack : RegisterStack .int) (slotStack : RegisterStack .stack) (collectValues : Bool)
    (values : List ValuePtr := [])
    (valuesIn : ∀ value ∈ values, value.InBounds ctx.raw := by grind) :
    Except String (AllocateOpsResult ctx) := do
  match hopt : op? with
  | none => return ⟨ctx, intStack, slotStack, values, valuesIn, by grind⟩
  | some op =>
    have hop : op.InBounds ctx.raw := opIn op hopt
    let results := op.getResults ctx.raw
    let values := if collectValues then results.toList ++ values else values
    let mut state : {newCtx : WfIRContext OpCode //
        ∀ ptr : GenericPtr, ptr.InBounds newCtx.raw ↔ ptr.InBounds ctx.raw} := ⟨ctx, by grind⟩
    let mut intStack := intStack
    let mut slotStack := slotStack
    let mut resultRegs : Array RegisterType := #[]

    for ⟨result, hresultMem⟩ in results.attach do
      have hresult : result.InBounds ctx.raw := by
        exact OperationPtr.getResults_mem_inBounds hop result hresultMem
      have hresult' : result.InBounds state.val.raw := by
        have h := (state.property (.value result)).mpr (by simpa using hresult)
        simpa using h
      let allocated ← allocateRegister state.val result intStack slotStack hresult'
      state := ⟨allocated.ctx, fun ptr => (allocated.inBounds ptr).trans (state.property ptr)⟩
      intStack := allocated.intStack
      slotStack := allocated.slotStack
      resultRegs := resultRegs.push allocated.reg

    for reg in resultRegs do
      if let some index := reg.index.filter (· < 0) then
        match reg.cls with
        | .int => intStack := intStack.push index
        | .stack => slotStack := slotStack.push index

    let operandState := state
    have hop' : op.InBounds operandState.val.raw := by
      have h := (operandState.property (.operation op)).mpr (by simpa using hop)
      simpa using h
    for ⟨operand, hoperandMem⟩ in (op.getOperands operandState.val.raw).attach do
      have hoperandAtStart : operand.InBounds operandState.val.raw := by
        exact OperationPtr.getOperands_inBounds (by grind) hop' hoperandMem
      have hoperandOriginal : operand.InBounds ctx.raw := by
        have h := (operandState.property (.value operand)).mp (by simpa using hoperandAtStart)
        simpa using h
      have hoperand : operand.InBounds state.val.raw := by
        have h := (state.property (.value operand)).mpr (by simpa using hoperandOriginal)
        simpa using h
      let allocated ← allocateRegister state.val operand intStack slotStack hoperand
      state := ⟨allocated.ctx, fun ptr => (allocated.inBounds ptr).trans (state.property ptr)⟩
      intStack := allocated.intStack
      slotStack := allocated.slotStack

    have hop'' : op.InBounds state.val.raw := by
      have h := (state.property (.operation op)).mpr (by simpa using hop)
      simpa using h
    have valuesIn' : ∀ value ∈ values, value.InBounds state.val.raw := by
      intro value hvalue
      have hOriginal : value.InBounds ctx.raw := by
        simp only [values] at hvalue
        split at hvalue
        · rcases List.mem_append.mp hvalue with hresult | hvalue
          · have : value ∈ results := by simpa using hresult
            exact OperationPtr.getResults_mem_inBounds hop value this
          · exact valuesIn value hvalue
        · exact valuesIn value hvalue
      have h := (state.property (.value value)).mpr (by simpa using hOriginal)
      simpa using h
    let allocated ← allocateOps state.val (op.getPrevOp state.val.raw) (by grind)
      intStack slotStack collectValues values valuesIn'
    return { allocated with
      inBounds := fun ptr => (allocated.inBounds ptr).trans (state.property ptr) }

structure AllocateBlockResult (initial : WfIRContext OpCode) where
  ctx : WfIRContext OpCode
  values : List ValuePtr
  valuesInBounds : ∀ value ∈ values, value.InBounds ctx.raw
  inBounds : ∀ ptr : GenericPtr, ptr.InBounds ctx.raw ↔ ptr.InBounds initial.raw

/-- Allocate all operations in a block. -/
def allocateBlock (ctx : WfIRContext OpCode) (block : BlockPtr) (collectValues : Bool := false)
    (hblock : block.InBounds ctx.raw := by grind) :
    Except String (AllocateBlockResult ctx) := do
  let allocated ← allocateOps ctx (block.getLastOp ctx.raw) (by grind)
    default default collectValues
  have hblock' : block.InBounds allocated.ctx.raw := by
    have h := (allocated.inBounds (.block block)).mpr (by simpa using hblock)
    simpa using h
  let arguments := (List.range (block.getNumArguments allocated.ctx.raw)).map
    (fun i => ValuePtr.blockArgument { block, index := i })
  let values := if collectValues then arguments ++ allocated.values else allocated.values
  return ⟨allocated.ctx, values, by
    intro value hvalue
    simp only [values] at hvalue
    split at hvalue
    · rcases List.mem_append.mp hvalue with harg | hvalue
      · simp only [arguments, List.mem_map] at harg
        obtain ⟨i, hi, rfl⟩ := harg
        grind
      · exact allocated.valuesInBounds value hvalue
    · exact allocated.valuesInBounds value hvalue, allocated.inBounds⟩

end
end Veir
