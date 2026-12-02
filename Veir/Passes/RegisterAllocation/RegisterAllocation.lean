module

public import Veir.Pass
import Veir.Passes.RegisterAllocation.RegisterAllocator
import Veir.Passes.RegisterAllocation.RegisterPhysicalRename
import Veir.Passes.RegisterAllocation.Helper

namespace Veir


/--
Assign registers to the functions of the module `op`, with virtual-only (`physical := false`)
or physical output (`physical := true`).

Every function is collected and checked by `allocatableFunctions` (`Helper.lean`) before any is
rewritten, so unsupported function shapes are rejected before allocation starts.
-/
def RegisterAllocationPass.impl (physical : Bool) (ctx : WfIRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx.raw) : ExceptT String IO {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := do
    let funcs ← allocatableFunctions ctx op hop
    let mut state : {newCtx : WfIRContext OpCode //
      ∀ ptr : GenericPtr, ptr.InBounds newCtx.raw ↔ ptr.InBounds ctx.raw} := ⟨ctx, by grind⟩
    for (_, entry) in funcs do
      have hentry : entry.val.InBounds state.val.raw := by
        have h := (state.property (.block entry.val)).mpr (by simpa using entry.property)
        simpa using h
      let allocated ← allocateBlock state.val entry.val (collectValues := physical) hentry
      if physical then
        let renamed ← renameToPhysicalRegisters allocated.ctx allocated.values allocated.valuesInBounds
        state := ⟨renamed.val, fun ptr =>
          (renamed.property ptr).trans ((allocated.inBounds ptr).trans (state.property ptr))⟩
      else
        state := ⟨allocated.ctx, fun ptr => (allocated.inBounds ptr).trans (state.property ptr)⟩
    return ⟨state.val, by
      have h := (state.property (.operation op)).mpr (by simpa using hop)
      simpa using h⟩

public def RegisterAllocationPass : Pass OpCode :=
  { name := "register-allocation-riscv64"
    description := "Assign RV64 registers in single-block, call-free riscv functions with at most 8 arguments and 2 results."
    options := .ofList [
      ("physical", { description := "Allocate physical registers instead of virtual registers." })]
    run := fun options => RegisterAllocationPass.impl (options.getD "physical" false) }
