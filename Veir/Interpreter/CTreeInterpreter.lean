module

public import Veir.Interpreter.Basic
public import Veir.Interpreter.CTree
public import Veir.Dialects.Builtin.Interpreter
public import Veir.Dialects.LLVM.Interpreter
public import Veir.Dialects.GMIR.Interpreter
public import Veir.Dialects.RISCV.Interpreter

import all Veir.Interpreter.CTree
import all Veir.Dialects.LLVM.Interpreter
import all Veir.Dialects.GMIR.Interpreter
import all Veir.Dialects.RISCV.Interpreter
import all Veir.Dialects.Builtin.Interpreter

public section

open CTree

namespace Veir
namespace CTree

set_option linter.unusedVariables false in
/--
Interpret an opcode given its properties, result types, and runtime operands.
Regions may be called using the `runRegion` function, which triggers a `RunRegionE` effect, and
functions using `interpretCall`, which triggers a `CallE` effect.

This calls the dialect-specific interpreters, which can be either CTree-based or Interp-based.
-/
def interpretOp' (opType : OpCode) (properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue)
    (blockOperands : Array BlockPtr) (mem : MemoryState)
    (regions : Array RegionPtr := #[])
    : FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction) :=
  match opType with
  | .llvm opType =>
    Llvm.interpretOpCTree opType properties resultTypes operands blockOperands mem
  | .gmir opType =>
    GMIR.interpretOpCTree opType properties resultTypes operands blockOperands mem
  | .riscv opType =>
    Riscv.interpretOpCTree opType properties resultTypes operands blockOperands mem
  | .builtin opType =>
    Builtin.interpretOpCTree opType properties resultTypes operands blockOperands mem
  | .func .call => interpretCall Func.callInterface properties operands mem
  | .riscv_cf .call => interpretCall Riscv_Cf.callInterface properties operands mem
  /- Other dialects rely on lifting the `Interp`-based interpreter. -/
  | opType =>
    monadLift <| Veir.interpretOp' opType properties resultTypes operands blockOperands mem

private theorem llvm_branch_mem
    (h : CTree.MayReturn (Llvm.interpretOpCTree code props types operands blocks mem : FunctionTree _)
      (values, mem', some (.branch args dest))) : dest ∈ blocks := by
  have hbase : ∀ code (props : propertiesOf code) values mem' args dest,
      Llvm.interpretOp' code props types operands blocks mem .riscv64 =
        .ok (values, mem', some (.branch args dest)) → dest ∈ blocks := by
    intro code props values mem' args dest h
    exact Veir.interpretOp'_branch_dest_mem (opType := .llvm code) h
  unfold Llvm.interpretOpCTree at h
  split at h <;>
    (try simp_all only [interpretCall, Bind.bind, CTree.MayReturn.bind_iff,
      CTree.MayReturn.pure_iff, CTree.MayReturn.fail_iff, CTree.MayReturn.ub_iff,
      CTree.MayReturn.monadLift_iff, CTree.MayReturn.tau_iff, CTree.ret_pure]) <;> grind

private theorem gmir_branch_mem
    (h : CTree.MayReturn (GMIR.interpretOpCTree code props types operands blocks mem : FunctionTree _)
      (values, mem', some (.branch args dest))) : dest ∈ blocks := by
  have hbase : ∀ code (props : propertiesOf code) values mem' args dest,
      GMIR.interpretOp' code props types operands blocks mem =
        .ok (values, mem', some (.branch args dest)) → dest ∈ blocks := by
    intro code props values mem' args dest h
    exact Veir.interpretOp'_branch_dest_mem (opType := .gmir code) h
  unfold GMIR.interpretOpCTree at h
  split at h <;>
    (try simp_all only [Bind.bind, CTree.MayReturn.bind_iff, CTree.MayReturn.pure_iff,
      CTree.MayReturn.fail_iff, CTree.MayReturn.ub_iff, CTree.MayReturn.monadLift_iff,
      CTree.MayReturn.tau_iff, CTree.ret_pure]) <;> grind

private theorem riscv_branch_mem
    (h : CTree.MayReturn (Riscv.interpretOpCTree code props types operands blocks mem : FunctionTree _)
      (values, mem', some (.branch args dest))) : dest ∈ blocks := by
  have hbase : ∀ code (props : propertiesOf code) values mem' args dest,
      Riscv.interpretOp' code props types operands blocks mem =
        .ok (values, mem', some (.branch args dest)) → dest ∈ blocks := by
    intro code props values mem' args dest h
    exact Veir.interpretOp'_branch_dest_mem (opType := .riscv code) (resultTypes := types) h
  unfold Riscv.interpretOpCTree at h
  split at h <;>
    (try simp_all only [riscvLoadCTree, Bind.bind, CTree.MayReturn.bind_iff,
      CTree.MayReturn.pure_iff, CTree.MayReturn.fail_iff, CTree.MayReturn.monadLift_iff]) <;> grind

private theorem builtin_branch_mem
    (h : CTree.MayReturn (Builtin.interpretOpCTree code props types operands blocks mem : FunctionTree _)
      (values, mem', some (.branch args dest))) : dest ∈ blocks := by
  unfold Builtin.interpretOpCTree at h
  split at h
  · unfold Builtin.interpretUnrealizedConversionCastCTree at h
    split at h <;>
      (try simp_all only [Bind.bind, CTree.MayReturn.bind_iff, CTree.MayReturn.pure_iff,
        CTree.MayReturn.fail_iff, CTree.MayReturn.ub_iff, CTree.MayReturn.tau_iff,
        CTree.ret_pure]) <;> grind
  · simp_all

theorem interpretOp'_branch_mem
    (h : CTree.MayReturn (interpretOp' code props types operands blocks mem regions)
      (values, mem', some (.branch args dest))) : dest ∈ blocks := by
  unfold interpretOp' at h
  split at h
  · exact llvm_branch_mem h
  · exact gmir_branch_mem h
  · exact riscv_branch_mem h
  · exact builtin_branch_mem h
  · simp only [interpretCall, Bind.bind, CTree.MayReturn.bind_iff, CTree.MayReturn.pure_iff,
      CTree.MayReturn.fail_iff, CTree.MayReturn.ub_iff] at h
    grind
  · simp only [interpretCall, Bind.bind, CTree.MayReturn.bind_iff, CTree.MayReturn.pure_iff,
      CTree.MayReturn.fail_iff, CTree.MayReturn.ub_iff] at h
    grind
  · exact Veir.interpretOp'_branch_dest_mem ((CTree.MayReturn.monadLift_iff _ _).mp h)

end CTree

/-- CTree counterpart of `OperationPtr.interpret`, with the operation's IR metadata fixed. -/
def OperationPtr.interpretCTree {ctx : WfIRContext OpCode} (op : OperationPtr)
    (opIn : op.InBounds ctx.raw) (operands : Array RuntimeValue) (memory : MemoryState) :
    FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction) :=
  let code := op.getOpType ctx.raw opIn
  CTree.interpretOp' code (op.getProperties ctx.raw code) (op.getResultTypes ctx.raw)
    operands (op.getSuccessors ctx.raw) memory (op.getRegions ctx.raw)

/--
Unfold `OperationPtr.interpretCTree` into the `CTree.interpretOp'` of the operation's
`!`-accessors.
-/
theorem OperationPtr.interpretCTree_def! {ctx : WfIRContext OpCode}
    {op : OperationPtr} (opIn : op.InBounds ctx.raw) (operands : Array RuntimeValue)
    (mem : MemoryState) :
    op.interpretCTree opIn operands mem =
      CTree.interpretOp' (op.getOpType! ctx.raw)
        (op.getProperties! ctx.raw (op.getOpType! ctx.raw)) (op.getResultTypes! ctx.raw)
        operands (op.getSuccessors! ctx.raw) mem (op.getRegions! ctx.raw) := by
  rw [OperationPtr.interpretCTree, OperationPtr.getOpType!_eq_getOpType opIn,
    OperationPtr.getProperties!_eq_getProperties opIn (by grind),
    OperationPtr.getResultTypes!_eq_getResultTypes opIn,
    OperationPtr.getSuccessors!_eq_getSuccessors opIn,
    OperationPtr.getRegions!_eq_getRegions opIn]

/-- Specialize interpretation using an erased opcode equality, including its typed properties. -/
theorem OperationPtr.interpretCTree_eq_of_opType_eq {ctx : WfIRContext OpCode}
    {op : OperationPtr} (hop : op.InBounds ctx.raw) {code : OpCode}
    (hcode : op.getOpType ctx.raw hop = code) (operands : Array RuntimeValue) (mem : MemoryState) :
    op.interpretCTree hop operands mem =
      CTree.interpretOp' code (op.getProperties ctx.raw code hop hcode)
        (op.getResultTypes ctx.raw hop) operands (op.getSuccessors ctx.raw hop) mem
        (op.getRegions ctx.raw hop) := by
  cases hcode
  rfl

namespace CTree

/-- Interpret an operation given an operation pointer and an interpreter state. -/
def interpretOp (op : OperationPtr) {ctx : WfIRContext OpCode}
    (state : InterpreterState ctx) (inBounds : op.InBounds ctx.raw := by grind)
    : RegionTree ctx (InterpreterState ctx)
      {result : InterpreterState ctx × Option ControlFlowAction //
        ∀ args dest, result.2 = some (.branch args dest) → dest.InBounds ctx.raw} := do
  let some operands := state.variables.getOperandValues op
    | fail
  let opType := op.getOpType ctx.raw inBounds
  let opCTree := (interpretOp' opType (op.getProperties ctx.raw opType)
    (op.getResultTypes ctx.raw) operands (op.getSuccessors ctx.raw) state.memory
    (op.getRegions ctx.raw))
  let opCTreeWithRegion : RegionTree _ _ _ := CTree.interp CTree.trigger (CTree.attach opCTree)
  /- Call the dialect-specific operation interpreter.
  While the user-defined interpreter calls region with a `MemoryState`, we here attach the
  `InterpreterState` as well. This prevents the user from using the `InterpreterState` directly. -/
  let ⟨(resultValues, mem, action), hreturn⟩ ← CTree.interp (fun
    | .inl ⟨region, values, memoryState, inBounds⟩ => do
      let (state, results) ← runRegion region values
        ({ variables := state.variables, memory := memoryState } : InterpreterState ctx) inBounds
      return (state.memory, results)
    | .inr e => CTree.trigger (SubE := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) e)
    opCTreeWithRegion
  let some variables := state.variables.setResultValues? op resultValues inBounds
    | fail
  return ⟨(⟨variables, mem⟩, action), by
    intro args dest heq
    change action = some (.branch args dest) at heq
    dsimp only [opCTree] at hreturn
    rw [heq] at hreturn
    have hmem := interpretOp'_branch_mem hreturn
    exact OperationPtr.getSuccessors_inBounds (by grind) inBounds (by
      exact hmem)⟩

/--
A location where interpretation occurs during `interpretCFG`.
It is either a block in bounds with its argument values, or an operation in bounds.
-/
abbrev interpretCFG.StateLocation (ctx : WfIRContext OpCode) :=
  ({bb : BlockPtr // bb.InBounds ctx.raw} × Array RuntimeValue) ⊕ {op : OperationPtr // op.InBounds ctx.raw}

/--
Interpret one block entry or operation in the region's CFG, returning a tree of possible outcomes
and next locations to interpret.
-/
def interpretCFG.iter {ctx : WfIRContext OpCode} (location : interpretCFG.StateLocation ctx)
    (state : InterpreterState ctx)
    : RegionTree ctx (InterpreterState ctx)
        ((interpretCFG.StateLocation ctx × InterpreterState ctx) ⊕
          (InterpreterState ctx × Array RuntimeValue)) := do
  match location with
  | .inl (⟨block, blockInBounds⟩, values) =>
    if values.size != block.getNumArguments ctx.raw then
      return ← fail
    let some variables := state.variables.setArgumentValues? block values | fail
    rlet some firstOp := block.getFirstOp ctx.raw | fail
    return .inl (.inr ⟨firstOp, by grind⟩, ⟨variables, state.memory⟩)
  | .inr ⟨op, opInBounds⟩ =>
    let result ← interpretOp op state opInBounds
    let state := result.val.1
    let action := result.val.2
    match haction : action with
    | some (.return results) => return .inr (state, results)
    | some (.branch args dest) =>
      have hin : dest.InBounds ctx.raw := result.property args dest haction
      return .inl (.inl (⟨dest, hin⟩, args), state)
    | none =>
      rlet some nextOp := op.getNextOp ctx.raw | fail
      return .inl (.inr ⟨nextOp, by grind⟩, state)

/-- Interpret a region's CFG starting at its entry block, leaving nested region calls as effects. -/
def interpretCFG (region : RegionPtr) (values : Array RuntimeValue)
    {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : region.InBounds ctx.raw := by grind)
    : RegionTree ctx (InterpreterState ctx) (InterpreterState ctx × Array RuntimeValue) := do
  rlet some firstBlock := region.getFirstBlock ctx.raw | fail
  /- Iterate (possibly infinitely) over the region's blocks and operations. -/
  CTree.iter (fun (next, state) => interpretCFG.iter next state)
    (.inl (⟨firstBlock, by grind⟩, values), state)

/-- Interpret a region starting at its entry block with the given values. -/
def interpretRegion (region : RegionPtr) (values : Array RuntimeValue)
    {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : region.InBounds ctx.raw := by grind)
    : FunctionTree (InterpreterState ctx × Array RuntimeValue) :=
  CTree.mrec (E := RunRegionE ctx (InterpreterState ctx)) (fun ⟨region, values, state, inBounds⟩ =>
    interpretCFG region values state inBounds) ⟨region, values, state, inBounds⟩

/-- Interpret a function body with the given runtime arguments and initial memory. -/
def interpretFunction (op : OperationPtr) (values : Array RuntimeValue) (mem : MemoryState)
    {ctx : WfIRContext OpCode} (opIn : op.InBounds ctx.raw := by grind)
    : FunctionTree (MemoryState × Array RuntimeValue) := do
  let some funcOp := FunctionOp.of? op ctx.raw | fail
  if h : op.getNumRegions ctx.raw ≠ 1 then
    fail
  else
    let (state, results) ← interpretRegion funcOp.getFunctionBody
      values ⟨.empty ctx, mem⟩
    return (state.memory, results)

/-- Maps the symbol of each function, such as `@f`, to its function. -/
abbrev FunctionMap (ctx : WfIRContext OpCode) :=
  Std.HashMap String {op : OperationPtr // op.InBounds ctx.raw}

/--
Interpret the function calls of `tree` by running the callees in `functions`. Calling a symbol
that is not a function is undefined behavior.
-/
def resolveCalls {ctx : WfIRContext OpCode} (functions : FunctionMap ctx)
    (tree : FunctionTree α) : Tree α :=
  CTree.interp_mrec (E := CallE) (fun ⟨callee, arguments, memory⟩ => do
    let some funcPtr := functions[callee]? | ub
    interpretFunction (ctx := ctx) funcPtr.val arguments memory funcPtr.property) tree

end CTree
end Veir
