module

public import Veir.Passes.RegisterAllocation.Helper
public import Veir.Rewriter.WfRewriter
import Std.Data.HashMap

namespace Veir

/-!
The physical assignment maps virtual registers to physical registers. For each function:

1. Initialize a pool of allocatable physical register.
2. Every physical register already used in the function (precoloured arguments and return values,
   `x0`, ...) is removed from the pool.
3. Walking the function forward, each virtual integer register gets the next register of the pool.

Stack slots (`!riscv.stack<jk>`) are left as they are, as their virtual index is already their frame
index.

A function needing more integer registers than the pool holds is rejected, so run
`register-spilling-riscv64` first to keep the number of live values within the pool.
Excluding every precoloured register for the whole function is conservative, so expect worse
code than llc until copies are coalesced.

Assignment uses the values collected during backward allocation, without walking the IR again.
-/

structure Assignment (cls: RegisterClass) where
  /-- Physical registers not handed out yet in allocation order. -/
  pool : List Nat
  /-- Mapping from virtual register to its assigned physical register. -/
  assigned : Std.HashMap Int Nat := {}
deriving Inhabited, Repr

namespace Assignment

def assign {cls : RegisterClass} (a : Assignment cls) (v : Int) : Option (Nat × Assignment cls) :=
  match a.assigned[v]? with
  | some p => some (p, a)
  | none =>
    match a.pool with
    | p :: rest => some (p, { pool := rest, assigned := a.assigned.insert v p })
    | [] => none

end Assignment

/-- Map the virtual registers in the function's collected values to physical registers. -/
public def renameToPhysicalRegisters (ctx : WfIRContext OpCode) (values : List ValuePtr)
    (hvalues : ∀ value ∈ values, value.InBounds ctx.raw) :
    Except String {newCtx : WfIRContext OpCode //
      ∀ ptr : GenericPtr, ptr.InBounds newCtx.raw ↔ ptr.InBounds ctx.raw} := do
  let mut assignment : Assignment .int := { pool := availableRegisters ctx values }
  let available := assignment.pool.length
  let mut state : {newCtx : WfIRContext OpCode //
      ∀ ptr : GenericPtr, ptr.InBounds newCtx.raw ↔ ptr.InBounds ctx.raw} := ⟨ctx, by grind⟩
  for ⟨v, hvMem⟩ in values.attach do
    have hvOriginal : v.InBounds ctx.raw := hvalues v hvMem
    have hv : v.InBounds state.val.raw := by
      have h := (state.property (.value v)).mpr (by simpa using hvOriginal)
      simpa using h
    match (v.getType state.val.raw).val with
    | .registerType { cls := .int, index := some n } =>
      if n < 0 then
        let some (p, a) := assignment.assign n
          | throw s!"register assignment ran out of physical registers: needs more than \
              the {available} available"
        assignment := a
        let newCtx := WfRewriter.setType state.val v
          ({ cls := .int, index := some p } : RegisterType) hv
        state := ⟨newCtx, fun _ => WfRewriter.setType_inBounds_iff.trans (state.property _)⟩
    | .registerType { cls := .int, index := none } =>
      throw "register assignment found an unallocated register"
    | .registerType { cls := .stack, index := none } =>
      throw "register assignment found an unallocated stack slot"
    | .registerType { cls := .stack, index := some n } =>
      if n ≥ 0 then
        throw s!"register assignment expects stack slots to be virtual, got !riscv.stack<x{n}>"
    | _ => throw "register assignment expects only register values"
  return state

end Veir
