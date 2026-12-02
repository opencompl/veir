module

public import Veir.GlobalOpInfo
public import Veir.Interfaces.FunctionInterfaces
public import Veir.Passes.RegisterAllocation.RegisterInfo

namespace Veir

public section
/--
The number of function arguments passed in registers, `a0`–`a7`.
Functions with more arguments pass the rest on the stack, which the allocator does not
support yet.
-/
def maxRegisterArguments : Nat := (RegisterInfo.argRegisters .int).size

/--
The number of function results returned in registers, `a0` and `a1`.
Larger results are returned through memory, which the allocator does not support yet.
-/
def maxRegisterResults : Nat := (RegisterInfo.retRegisters .int).size

@[simp, grind =]
theorem maxRegisterArguments_eq : maxRegisterArguments = 8 := by decide

@[simp, grind =]
theorem maxRegisterResults_eq : maxRegisterResults = 2 := by decide

def argRegister (i : Nat) (hi : i < maxRegisterArguments := by omega) : RegisterType :=
  { cls := .int, index := some ((RegisterInfo.argRegisters .int)[i]'hi) }

def retRegister (i : Nat) (hi : i < maxRegisterResults := by omega) : RegisterType :=
  { cls := .int, index := some ((RegisterInfo.retRegisters .int)[i]'hi) }

/-- The physical register that `value` is preallocated to, if any. -/
def physicalRegister? (ctx : WfIRContext OpCode) (value : ValuePtr)
    (hv : value.InBounds ctx.raw := by grind) : Option Nat :=
  match (value.getType ctx.raw hv).val with
  | .registerType { cls := .int, index := some n } => if n ≥ 0 then some n.toNat else none
  | _ => none

/--
The registers in `RegisterInfo.allocOrder` that are not precoloured
-/
def availableRegisters (ctx : WfIRContext OpCode) (values : List ValuePtr)
    (hvalues : ∀ value ∈ values, value.InBounds ctx.raw := by grind) : List Nat :=
  let preallocated := values.attach.filterMap fun value =>
    physicalRegister? ctx value.val (hvalues value.val value.property)
  (RegisterInfo.allocOrder .int).toList.filter (!preallocated.contains ·)

/--
The results of function `funcOp`. An `llvm.func` that returns nothing declares a single
`!llvm.void` result, which is not a value and is dropped here.
-/
def functionResultTypes {ctx : IRContext OpCode} {op : OperationPtr}
    (funcOp : FunctionOp ctx op) : Array Attribute :=
  match funcOp.getResultTypes with
  | #[.llvmVoidType _] => #[]
  | outputs => outputs

/-- Erased calling-convention arity certificates. -/
structure CallingConventionBounds {ctx : IRContext OpCode} {op : OperationPtr}
    (funcOp : FunctionOp ctx op) : Prop where
  arguments : funcOp.getNumArguments ≤ maxRegisterArguments
  results : (functionResultTypes funcOp).size ≤ maxRegisterResults

/--
Check the calling-convention limits of the function `funcOp`, which precolouring and allocation
share: no variadic arguments, at most `maxRegisterArguments` arguments, and at most
`maxRegisterResults` results.

With `requirePrecoloured`, also check that every argument `i` is already assigned its
calling-convention register `a<i>` (`x10`, `x11`, ...) in the signature, as
`register-precolouring-riscv64` does.
-/
def checkCallingConvention {ctx : IRContext OpCode} {op : OperationPtr}
    (funcOp : FunctionOp ctx op) (requirePrecoloured : Bool := false) :
    Except String (PLift (CallingConventionBounds funcOp)) := do
  if funcOp.getFunctionType.isVarArg then
    throw "register allocation does not support variadic functions"
  rlet true := decide (funcOp.getNumArguments ≤ maxRegisterArguments)
    | throw s!"register allocation supports at most {maxRegisterArguments} function arguments"
  rlet true := decide ((functionResultTypes funcOp).size ≤ maxRegisterResults)
    | throw s!"register allocation supports at most {maxRegisterResults} function results"
  have hargs : funcOp.getNumArguments ≤ maxRegisterArguments := by grind
  if requirePrecoloured then
    for ⟨(t, i), hmem⟩ in funcOp.getArgumentTypes.zipIdx.attach do
      have hi : i < maxRegisterArguments := by
        have hindex := Array.snd_lt_of_mem_zipIdx hmem
        grind
      if t != .registerType (argRegister i hi) then
        throw s!"register allocation requires argument {i} to be precoloured to {argRegister i hi}; \
          run register-precolouring-riscv64 first"
  return ⟨⟨hargs, by grind⟩⟩

/--
Return block from module op, while enforcing the allocator's current restrictions on structures we can handle.

We accept only operations with:
- exactly one region
- this region has either one or zero blocks
- if it has a block, the block has no arguments
Invalid input throws an error.

Return the block inside `op`, or `none` if its region is empty.
-/
def getModuleBlock (ctx : WfIRContext OpCode) (op : OperationPtr) (hop : op.InBounds ctx.raw) :
    Except String (Option {block : BlockPtr // block.InBounds ctx.raw}) := do
  if hcount : op.getNumRegions ctx.raw = 1 then
    let region := op.getRegion ctx.raw 0 hop (by grind)
    have hregion : region.InBounds ctx.raw := by grind
    match hfirst : region.getFirstBlock ctx.raw hregion with
    | none => return none
    | some block =>
      have hblock : block.InBounds ctx.raw := by grind
      if (block.getNextBlock ctx.raw).isSome then
        throw "register allocation expects a module body with a single block"
      if block.getNumArguments ctx.raw != 0 then
        throw "register allocation does not support block arguments"
      return some ⟨block, hblock⟩
  else throw "register allocation expects a module with a single region"

/--
Return block from function op, while enforcing the allocator's current restrictions.

We accept only functions with:
- the calling-convention limits of `checkCallingConvention`, with precoloured arguments
- one or zero blocks
- if it has a block, the block has no nested regions
- if it has a block, the block has no calls. Otherwise, a value live across a call could be
  given a caller-saved register.
Invalid input throws an error.

Return the block inside function `f`, or `none` if it has no block.
-/
def getFunctionEntry (ctx : WfIRContext OpCode) (f : OperationPtr) (hf : f.InBounds ctx.raw) :
    Except String (Option {block : BlockPtr // block.InBounds ctx.raw}) := do
  let some funcOp := FunctionOp.of? f ctx.raw | return none
  rlet some entry := funcOp.getEntryBlock? | return none
  have hentry : entry.InBounds ctx.raw :=
    funcOp.getEntryBlock?_inBounds (by grind) hf (by assumption)
  if (entry.getNextBlock ctx.raw).isSome then
    throw "register allocation requires a single-block function"
  let _ ← checkCallingConvention funcOp (requirePrecoloured := true)
  let mut current : {next : Option OperationPtr // next.maybe OperationPtr.InBounds ctx.raw} :=
    ⟨entry.getFirstOp ctx.raw hentry, by grind⟩
  -- Scan for nested regions and calls while retaining the linked-list certificate.
  while hcurrent : current.val.isSome do
      let inner := current.val.get hcurrent
      have hinner : inner.InBounds ctx.raw := by grind
      current := ⟨inner.getNextOp ctx.raw hinner, by grind⟩
      if inner.getNumRegions ctx.raw hinner != 0 then
          throw "register allocation does not support operations with nested regions"
      if inner.getOpType ctx.raw hinner == .riscv_cf .call then
          throw "register allocation does not support function calls"
  return some ⟨entry, hentry⟩

/--
The functions in the module `op` paired with their validated entry blocks, or an error naming
the first constraint `op` breaks.

The shape of module this accepts, from the outside in:

- a *single region*, holding
- a *single block*, the module body, with *no block arguments*, holding
- *sibling functions*, each accepted by `getFunctionEntry`.

Anything else is rejected rather than worked around.

Operations in the module body that are not function are passed over, as are function
declarations, which have no body to allocate.
-/
def allocatableFunctions (ctx : WfIRContext OpCode) (op : OperationPtr) (hop : op.InBounds ctx.raw) :
    Except String (Array ({f : OperationPtr // f.InBounds ctx.raw} ×
      {block : BlockPtr // block.InBounds ctx.raw})) := do
    let some block ← getModuleBlock ctx op hop | return #[]
    let mut funcs : Array ({f : OperationPtr // f.InBounds ctx.raw} ×
      {block : BlockPtr // block.InBounds ctx.raw}) := #[]
    let mut next : {p : Option OperationPtr // p.maybe OperationPtr.InBounds ctx.raw} :=
      ⟨block.val.getFirstOp ctx.raw block.property, by grind⟩
    while hn : next.val.isSome do
      let f := next.val.get hn
      have hf : f.InBounds ctx.raw := by grind
      next := ⟨f.getNextOp ctx.raw hf, by grind⟩
      let some entry ← getFunctionEntry ctx f hf | continue
      funcs := funcs.push (⟨f, hf⟩, entry)
    return funcs

end
end Veir
