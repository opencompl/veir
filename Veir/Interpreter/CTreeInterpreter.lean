module

public import Veir.Interpreter.Basic
public import Veir.Interpreter.CTree
public import CTree.Code
public import Veir.Dialects.Builtin.Interpreter
public import Veir.Dialects.LLVM.Interpreter
public import Veir.Dialects.GMIR.Interpreter
public import Veir.Dialects.RISCV.Interpreter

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

namespace CTree

/--
An interpreter of a single operation's opcode with the effects `E`, such as `interpretOp'`, which
the functions below use to interpret the operations of a region.
-/
abbrev OpCodeInterpreter {EIn : Type} (E : EIn → Type) :=
  (opType : OpCode) → propertiesOf opType → Array TypeAttr → Array RuntimeValue →
    Array BlockPtr → MemoryState → Array RegionPtr →
    CTree E FreezeC (Array RuntimeValue × MemoryState × Option ControlFlowAction)

/-!
## The interpreter, written once

The interpreter below is written once, in `Exec`, as `Code` programs: inside `Exec`, `CTree`,
`RegionTree`, the CTree combinators, `fail`, `ub` and `runRegion` name their `Code` counterparts,
so the bodies read as the CTree code they denote. `interpretOp`, `interpretCFG`, `interpretRegion`,
`interpretFunction` and `resolveCalls` after `Exec` are those programs' `Code.den`, so proofs see
the same CTrees as before, and `veir-interpret --ctree` runs the programs on the machine that
`Code.run` compiles to.
-/
namespace Exec

/-- `CTree` as a `Code` program. -/
abbrev CTree {EIn CIn : Type} (E : EIn → Type) (C : CIn → Type) (α : Type) := Code C E α

/-- `RegionTree` as a `Code` program. -/
abbrev RegionTree {EIn : Type} (E : EIn → Type) (ctx : WfIRContext OpCode) (σ α : Type) :=
  Code FreezeC (RunRegionE ctx σ ⊕ₑ E) α

namespace CTree
export Code (iter interp interp_mrec mrec trigger)
end CTree

/-- `Veir.fail` as a `Code` program. -/
abbrev fail {EIn CIn} {E : EIn → Type} {C : CIn → Type} {R} [ErrorE -< E] : Code C E R :=
  .lift Veir.fail

/-- `Veir.ub` as a `Code` program. -/
abbrev ub {EIn CIn} {E : EIn → Type} {C : CIn → Type} {R} [UBE -< E] : Code C E R :=
  .lift Veir.ub

/-- `Veir.runRegion` as a `Code` program. -/
abbrev runRegion {EIn : Type} {E : EIn → Type} (region : RegionPtr) (values : Array RuntimeValue)
    (state : σ) (inBounds : region.InBounds ctx.raw := by grind) :
    RegionTree E ctx σ (σ × Array RuntimeValue) :=
  Code.trigger (SubE := RunRegionE ctx σ) ⟨region, values, state, inBounds⟩

section

variable {EIn : Type} {E : EIn → Type} [ErrorE -< E]

/-- Interpret an operation given an operation pointer and an interpreter state. -/
def interpretOp (interpOpCode : OpCodeInterpreter E) (op : OperationPtr)
    {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : op.InBounds ctx.raw := by grind)
    : RegionTree E ctx (InterpreterState ctx)
        (InterpreterState ctx × Option ControlFlowAction) := do
  let some operands := state.variables.getOperandValues op
    | fail
  let opType := op.getOpType ctx.raw inBounds
  let opCTree := (interpOpCode opType (op.getProperties ctx.raw opType)
    (op.getResultTypes ctx.raw) operands (op.getSuccessors ctx.raw) state.memory
    (op.getRegions ctx.raw))
  let opCTreeWithRegion : RegionTree E _ _ _ := CTree.interp CTree.trigger (.lift opCTree)
  /- Call the dialect-specific operation interpreter.
  While the user-defined interpreter calls region with a `MemoryState`, we here attach the
  `InterpreterState` as well. This prevents the user from using the `InterpreterState` directly. -/
  let (resultValues, mem, action) ← CTree.interp (fun
    | .inl ⟨region, values, memoryState, inBounds⟩ => do
      let (state, results) ← runRegion region values
        ({ variables := state.variables, memory := memoryState } : InterpreterState ctx) inBounds
      return (state.memory, results)
    | .inr e => CTree.trigger (SubE := E) e)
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
def interpretCFG.iter (interpOpCode : OpCodeInterpreter E) {ctx : WfIRContext OpCode}
    (location : interpretCFG.StateLocation ctx) (state : InterpreterState ctx)
    : RegionTree E ctx (InterpreterState ctx)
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
    let (state, action) ← interpretOp interpOpCode op state opInBounds
    match action with
    | some (.return results) => return .inr (state, results)
    | some (.branch args dest) =>
      if h : dest.InBounds ctx.raw then
        return .inl (.inl (⟨dest, h⟩, args), state)
      else
        fail
    | none =>
      rlet some nextOp := op.getNextOp ctx.raw | fail
      return .inl (.inr ⟨nextOp, by grind⟩, state)

/-- Interpret a region's CFG starting at its entry block, leaving nested region calls as effects. -/
def interpretCFG (interpOpCode : OpCodeInterpreter E) (region : RegionPtr)
    (values : Array RuntimeValue) {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : region.InBounds ctx.raw := by grind)
    : RegionTree E ctx (InterpreterState ctx) (InterpreterState ctx × Array RuntimeValue) := do
  rlet some firstBlock := region.getFirstBlock ctx.raw | fail
  /- Iterate (possibly infinitely) over the region's blocks and operations. -/
  CTree.iter (fun (next, state) => interpretCFG.iter interpOpCode next state)
    (.inl (⟨firstBlock, by grind⟩, values), state)

/-- Interpret a region starting at its entry block with the given values. -/
def interpretRegion (interpOpCode : OpCodeInterpreter E) (region : RegionPtr)
    (values : Array RuntimeValue) {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : region.InBounds ctx.raw := by grind)
    : CTree E FreezeC (InterpreterState ctx × Array RuntimeValue) :=
  CTree.mrec (E := RunRegionE ctx (InterpreterState ctx)) (fun ⟨region, values, state, inBounds⟩ =>
    interpretCFG interpOpCode region values state inBounds) ⟨region, values, state, inBounds⟩

/-- Interpret a function body with the given runtime arguments and initial memory. -/
def interpretFunction (interpOpCode : OpCodeInterpreter E) (op : OperationPtr)
    (values : Array RuntimeValue) (mem : MemoryState) {ctx : WfIRContext OpCode}
    (opIn : op.InBounds ctx.raw := by grind)
    : CTree E FreezeC (MemoryState × Array RuntimeValue) := do
  let some funcOp := FunctionOp.of? op ctx.raw | fail
  if h : op.getNumRegions ctx.raw ≠ 1 then
    fail
  else
    let (state, results) ← interpretRegion interpOpCode funcOp.getFunctionBody
      values ⟨.empty ctx, mem⟩
    return (state.memory, results)

end

/-- Maps the symbol of each function, such as `@f`, to its function. -/
abbrev FunctionMap := Std.HashMap String OperationPtr

/--
Interpret the function calls of `tree` by running the callees in `functions` with `interpOpCode`.
Calling a symbol that is not a function is undefined behavior.
-/
def resolveCalls {EIn : Type} {E : EIn → Type} [ErrorE -< E] [UBE -< E]
    (interpOpCode : OpCodeInterpreter (CallE ⊕ₑ E)) (functions : FunctionMap)
    {ctx : WfIRContext OpCode} (tree : CTree (CallE ⊕ₑ E) FreezeC α) : CTree E FreezeC α :=
  CTree.interp_mrec (E := CallE) (fun ⟨callee, arguments, memory⟩ => do
    let some funcPtr := functions[callee]? | ub
    if h : funcPtr.InBounds ctx.raw then
      interpretFunction interpOpCode (ctx := ctx) funcPtr arguments memory
    else
      fail) tree

end Exec

export Exec (interpretCFG.StateLocation FunctionMap)

section

variable {EIn : Type} {E : EIn → Type} [ErrorE -< E]

/-- Interpret an operation given an operation pointer and an interpreter state. -/
def interpretOp (interpOpCode : OpCodeInterpreter E) (op : OperationPtr)
    {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : op.InBounds ctx.raw := by grind)
    : RegionTree E ctx (InterpreterState ctx)
        (InterpreterState ctx × Option ControlFlowAction) :=
  (Exec.interpretOp interpOpCode op state inBounds).den

/--
Interpret one block entry or operation in the region's CFG, returning a tree of possible outcomes
and next locations to interpret.
-/
def interpretCFG.iter (interpOpCode : OpCodeInterpreter E) {ctx : WfIRContext OpCode}
    (location : interpretCFG.StateLocation ctx) (state : InterpreterState ctx)
    : RegionTree E ctx (InterpreterState ctx)
        ((interpretCFG.StateLocation ctx × InterpreterState ctx) ⊕
          (InterpreterState ctx × Array RuntimeValue)) :=
  (Exec.interpretCFG.iter interpOpCode location state).den

/-- Interpret a region's CFG starting at its entry block, leaving nested region calls as effects. -/
def interpretCFG (interpOpCode : OpCodeInterpreter E) (region : RegionPtr)
    (values : Array RuntimeValue) {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : region.InBounds ctx.raw := by grind)
    : RegionTree E ctx (InterpreterState ctx) (InterpreterState ctx × Array RuntimeValue) :=
  (Exec.interpretCFG interpOpCode region values state inBounds).den

/-- Interpret a region starting at its entry block with the given values. -/
def interpretRegion (interpOpCode : OpCodeInterpreter E) (region : RegionPtr)
    (values : Array RuntimeValue) {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : region.InBounds ctx.raw := by grind)
    : CTree E FreezeC (InterpreterState ctx × Array RuntimeValue) :=
  (Exec.interpretRegion interpOpCode region values state inBounds).den

/-- Interpret a function body with the given runtime arguments and initial memory. -/
def interpretFunction (interpOpCode : OpCodeInterpreter E) (op : OperationPtr)
    (values : Array RuntimeValue) (mem : MemoryState) {ctx : WfIRContext OpCode}
    (opIn : op.InBounds ctx.raw := by grind)
    : CTree E FreezeC (MemoryState × Array RuntimeValue) :=
  (Exec.interpretFunction interpOpCode op values mem opIn).den

end

/--
Interpret the function calls of `tree` by running the callees in `functions` with `interpOpCode`.
Calling a symbol that is not a function is undefined behavior.
-/
def resolveCalls {EIn : Type} {E : EIn → Type} [ErrorE -< E] [UBE -< E]
    (interpOpCode : OpCodeInterpreter (CallE ⊕ₑ E)) (functions : FunctionMap)
    {ctx : WfIRContext OpCode} (tree : CTree (CallE ⊕ₑ E) FreezeC α) : CTree E FreezeC α :=
  (Exec.resolveCalls interpOpCode functions (ctx := ctx) (.lift tree)).den

end CTree
end Veir
