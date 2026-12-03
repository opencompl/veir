module

public import Veir.Interpreter.Basic
public import Veir.Interpreter.CTree
public import Veir.Dialects.Builtin.Interpreter
public import Veir.Dialects.LLVM.Interpreter
public import Veir.Dialects.GMIR.Interpreter
public import Veir.Dialects.RISCV.Interpreter
public import Veir.Dialects.WasmSSA.Interpreter

public section

open CTree

namespace Veir

abbrev InBoundsRegion (ctx : WfIRContext OpCode) := { r : RegionPtr // r.InBounds ctx.raw }

instance (ctx : WfIRContext OpCode) : RegionLike (InBoundsRegion ctx) where
  ptr := fun ⟨r, _⟩ => r

namespace CTree

set_option linter.unusedVariables false in
/--
Interpret an opcode given its properties, result types, and runtime operands.
Regions may be called using the `runRegion` function, which triggers a `RunRegionE` effect, and
functions using `interpretCall`, which triggers a `CallE` effect.

This calls the dialect-specific interpreters, which can be either CTree-based or Interp-based.
-/
def interpretOp' {Region : Type} [RegionLike Region] (opType : OpCode) (properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue)
    (blockOperands : Array BlockPtr) (mem : MemoryState)
    (regions : Array Region := #[])
    : RegionTree Region MemoryState (Array RuntimeValue × MemoryState × Option ControlFlowAction) :=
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
  | .wasmssa opType => do
    WasmSSA.interpretOpCTree opType properties resultTypes operands blockOperands mem regions
  /- Other dialects rely on lifting the `Interp`-based interpreter. -/
  | opType =>
    monadLift <| Veir.interpretOp' opType properties resultTypes operands blockOperands mem

end CTree

def OperationPtr.getRegionsWithInBounds
    {ctx : WfIRContext OpCode}
    (op : OperationPtr) (opIn : op.InBounds ctx.raw)
    : Array (InBoundsRegion ctx) :=
  Array.ofFn (n := op.getNumRegions! ctx.raw) fun i =>
    ⟨op.getRegion! ctx.raw i, by grind⟩

/-- CTree counterpart of `OperationPtr.interpret`, with the operation's IR metadata fixed. -/
def OperationPtr.interpretCTree {ctx : WfIRContext OpCode} (op : OperationPtr)
    (opIn : op.InBounds ctx.raw) (operands : Array RuntimeValue) (memory : MemoryState) :
    RegionTree (InBoundsRegion ctx) MemoryState (Array RuntimeValue × MemoryState × Option ControlFlowAction) := do
  let code := op.getOpType ctx.raw opIn

  CTree.interpretOp' (Region := InBoundsRegion ctx) code (op.getProperties ctx.raw code) (op.getResultTypes ctx.raw)
    operands (op.getSuccessors ctx.raw) memory (op.getRegionsWithInBounds opIn)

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
        operands (op.getSuccessors! ctx.raw) mem (op.getRegionsWithInBounds opIn) := by
  rw [OperationPtr.interpretCTree, OperationPtr.getOpType!_eq_getOpType opIn,
    OperationPtr.getProperties!_eq_getProperties opIn (by grind),
    OperationPtr.getResultTypes!_eq_getResultTypes opIn,
    OperationPtr.getSuccessors!_eq_getSuccessors opIn]

namespace CTree

/-- Interpret an operation given an operation pointer and an interpreter state. -/
def interpretOp (op : OperationPtr) {ctx : WfIRContext OpCode}
    (state : InterpreterState ctx) (inBounds : op.InBounds ctx.raw := by grind)
    : RegionTree (InBoundsRegion ctx) (InterpreterState ctx) (InterpreterState ctx × Option ControlFlowAction) := do
  let some operands := state.variables.getOperandValues op
    | fail
  let opType := op.getOpType ctx.raw inBounds
  let opCTree := (interpretOp' opType (op.getProperties ctx.raw opType)
    (op.getResultTypes ctx.raw) operands (op.getSuccessors ctx.raw) state.memory (op.getRegionsWithInBounds inBounds))
  let opCTreeWithRegion : RegionTree (InBoundsRegion ctx) _ _ := CTree.interp CTree.trigger opCTree
  /- Call the dialect-specific operation interpreter.
  While the user-defined interpreter calls region with a `MemoryState`, we here attach the
  `InterpreterState` as well. This prevents the user from using the `InterpreterState` directly. -/
  let (resultValues, mem, action) ← CTree.interp (fun
    | .inl ⟨region, values, memoryState⟩ => do
      let (state, results) ← runRegion region values
        ({ variables := state.variables, memory := memoryState } : InterpreterState ctx)
      return (state.memory, results)
    | .inr e => CTree.trigger (SubE := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) e)
    opCTreeWithRegion
  let some variables := state.variables.setResultValues? op resultValues inBounds
    | fail
  return (⟨variables, mem⟩, action)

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
    : RegionTree (InBoundsRegion ctx) (InterpreterState ctx)
        ((interpretCFG.StateLocation ctx × InterpreterState ctx) ⊕
          (InterpreterState ctx × RegionExitAction)) := do
  match location with
  | .inl (⟨block, blockInBounds⟩, values) =>
    if values.size != block.getNumArguments ctx.raw then
      return ← fail
    let some variables := state.variables.setArgumentValues? block values | fail
    rlet some firstOp := block.getFirstOp ctx.raw | fail
    return .inl (.inr ⟨firstOp, by grind⟩, ⟨variables, state.memory⟩)
  | .inr ⟨op, opInBounds⟩ =>
    let (state, action) ← interpretOp op state opInBounds
    match action with
    | some (.return results) => return .inr (state, .return results)
    | some (.regionExit results levels) => return .inr (state, .regionExit results levels)
    | some (.regionYield results) => return .inr (state, .regionYield results)
    | some (.branch args dest) =>
      if h : dest.InBounds ctx.raw then
        return .inl (.inl (⟨dest, h⟩, args), state)
      else
        fail
    | none =>
      rlet some nextOp := op.getNextOp ctx.raw | fail
      return .inl (.inr ⟨nextOp, by grind⟩, state)

/-- Interpret a region's CFG starting at its entry block, leaving nested region calls as effects. -/
def interpretCFG {ctx : WfIRContext OpCode} (region : InBoundsRegion ctx) (values : Array RuntimeValue)
    (state : InterpreterState ctx)
    : RegionTree (InBoundsRegion ctx) (InterpreterState ctx) (InterpreterState ctx × RegionExitAction) := do
  -- If the region is empty, just pass the values through. If this is the entry of a function,
  -- this will trigger fail in interpretFunction.
  rlet some firstBlock := region.val.getFirstBlock ctx.raw | return (state, .regionYield values)
  /- Iterate (possibly infinitely) over the region's blocks and operations. -/
  CTree.iter (fun (next, state) => interpretCFG.iter next state)
    (.inl (⟨firstBlock, by grind⟩, values), state)

/-- Interpret a region starting at its entry block with the given values. -/
def interpretRegion {ctx : WfIRContext OpCode} (region : InBoundsRegion ctx) (values : Array RuntimeValue) (state : InterpreterState ctx)
    : FunctionTree (InterpreterState ctx × RegionExitAction) :=
  CTree.mrec (E := RunRegionE (InBoundsRegion ctx) (InterpreterState ctx)) (fun ⟨region, values, state⟩ =>
    interpretCFG region values state) ⟨region, values, state⟩

/-- Interpret a function body with the given runtime arguments and initial memory. -/
def interpretFunction (op : OperationPtr) (values : Array RuntimeValue) (mem : MemoryState)
    {ctx : WfIRContext OpCode} (opIn : op.InBounds ctx.raw := by grind)
    : FunctionTree (MemoryState × Array RuntimeValue) := do
  let some funcOp := FunctionOp.of? op ctx.raw | fail
  if h : op.getNumRegions ctx.raw ≠ 1 then
    fail
  else
    let (state, results) ← interpretRegion ⟨funcOp.getFunctionBody, by grind⟩ values ⟨.empty ctx, mem⟩
    let .return results := results | fail
    return (state.memory, results)

/-- Maps the symbol of each function, such as `@f`, to its function. -/
abbrev FunctionMap := Std.HashMap String OperationPtr

/--
Interpret the function calls of `tree` by running the callees in `functions`. Calling a symbol
that is not a function is undefined behavior.
-/
def resolveCalls (functions : FunctionMap) {ctx : WfIRContext OpCode}
    (tree : FunctionTree α) : Tree α :=
  CTree.interp_mrec (E := CallE) (fun ⟨callee, arguments, memory⟩ => do
    let some funcPtr := functions[callee]? | ub
    if h : funcPtr.InBounds ctx.raw then
      interpretFunction (ctx := ctx) funcPtr arguments memory
    else
      fail) tree

end CTree
end Veir
