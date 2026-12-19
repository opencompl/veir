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
@[single_eq]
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

/--
A location where interpretation occurs during `interpretCFG`.
It is either a block in bounds with its argument values, or an operation in bounds.
-/
abbrev interpretCFG.StateLocation (ctx : WfIRContext OpCode) :=
  ({bb : BlockPtr // bb.InBounds ctx.raw} × Array RuntimeValue) ⊕ {op : OperationPtr // op.InBounds ctx.raw}

/-- Maps the symbol of each function, such as `@f`, to its function. -/
abbrev FunctionMap := Std.HashMap String OperationPtr

/-!
## The interpreter

`Exec` is the interpreter, as `Code` programs; `veir-interpret --ctree` runs them with
`Tree.runCode`. The definitions of the same names after `Exec` are the CTrees those programs
denote, which is what the proofs about the interpreter talk about; `UnitTest/CTreeCode.lean`
checks those denotations against CTree bodies written by hand.
-/
namespace Exec

/-- A program with the effects `E` whose region calls are `RunRegionE` events. -/
abbrev RegionCode {EIn : Type} (E : EIn → Type) (ctx : WfIRContext OpCode) (σ α : Type) :=
  Code FreezeC (RunRegionE ctx σ ⊕ₑ E) α

/-- `Veir.fail` as a program: an `ErrorE` event, which has no answer. -/
def fail {EIn CIn} {E : EIn → Type} {C : CIn → Type} {R} [ErrorE -< E] : Code C E R := do
  let x ← Code.trigger (SubE := ErrorE) ErrorEIn.mk
  by cases x

@[code_den] theorem den_fail {EIn CIn} {E : EIn → Type} {C : CIn → Type} {R} [ErrorE -< E] :
    (fail : Code C E R).den = Veir.fail := by
  simp only [fail, Veir.fail, Code.den, Bind.bind, CTree.trigger_def, CTree.CTree.bind_vis,
    CTree.CTree.bind_ret]
  congr 1
  funext answer
  exact nomatch Subeffect.mapCont ErrorE E ErrorEIn.mk answer

/-- `Veir.ub` as a program: a `UBE` event, which has no answer. -/
def ub {EIn CIn} {E : EIn → Type} {C : CIn → Type} {R} [UBE -< E] : Code C E R := do
  let x ← Code.trigger (SubE := UBE) UBEIn.mk
  by cases x

@[code_den] theorem den_ub {EIn CIn} {E : EIn → Type} {C : CIn → Type} {R} [UBE -< E] :
    (ub : Code C E R).den = Veir.ub := by
  simp only [ub, Veir.ub, Code.den, Bind.bind, CTree.trigger_def, CTree.CTree.bind_vis,
    CTree.CTree.bind_ret]
  congr 1
  funext answer
  exact nomatch Subeffect.mapCont UBE E UBEIn.mk answer

/-- `Veir.runRegion` as a program. -/
abbrev runRegion {EIn : Type} {E : EIn → Type} (region : RegionPtr) (values : Array RuntimeValue)
    (state : σ) (inBounds : region.InBounds ctx.raw := by grind) :
    RegionCode E ctx σ (σ × Array RuntimeValue) :=
  Code.trigger (SubE := RunRegionE ctx σ) ⟨region, values, state, inBounds⟩

section

variable {EIn : Type} {E : EIn → Type} [ErrorE -< E]

/-- Interpret an operation given an operation pointer and an interpreter state. -/
def interpretOp (interpOpCode : OpCodeInterpreter E) (op : OperationPtr)
    {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : op.InBounds ctx.raw := by grind)
    : RegionCode E ctx (InterpreterState ctx)
        (InterpreterState ctx × Option ControlFlowAction) := do
  let some operands := state.variables.getOperandValues op
    | fail
  let opType := op.getOpType ctx.raw inBounds
  let opCTree := (interpOpCode opType (op.getProperties ctx.raw opType)
    (op.getResultTypes ctx.raw) operands (op.getSuccessors ctx.raw) state.memory
    (op.getRegions ctx.raw))
  let opProgram : RegionCode E ctx MemoryState _ := Code.interp Code.trigger (.lift opCTree)
  /- Call the dialect-specific operation interpreter.
  While the user-defined interpreter calls region with a `MemoryState`, we here attach the
  `InterpreterState` as well. This prevents the user from using the `InterpreterState` directly. -/
  let (resultValues, mem, action) ← Code.interp (fun
    | .inl ⟨region, values, memoryState, inBounds⟩ => do
      let (state, results) ← runRegion region values
        ({ variables := state.variables, memory := memoryState } : InterpreterState ctx) inBounds
      return (state.memory, results)
    | .inr e => Code.trigger (SubE := E) e)
    opProgram
  let some variables := state.variables.setResultValues? op resultValues inBounds
    | fail
  return (⟨variables, mem⟩, action)

/--
Interpret one block entry or operation in the region's CFG, returning a tree of possible outcomes
and next locations to interpret.
-/
def interpretCFG.iter (interpOpCode : OpCodeInterpreter E) {ctx : WfIRContext OpCode}
    (location : interpretCFG.StateLocation ctx) (state : InterpreterState ctx)
    : RegionCode E ctx (InterpreterState ctx)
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
    : RegionCode E ctx (InterpreterState ctx) (InterpreterState ctx × Array RuntimeValue) := do
  rlet some firstBlock := region.getFirstBlock ctx.raw | fail
  /- Iterate (possibly infinitely) over the region's blocks and operations. -/
  Code.iter (fun (next, state) => interpretCFG.iter interpOpCode next state)
    (.inl (⟨firstBlock, by grind⟩, values), state)

/-- Interpret a region starting at its entry block with the given values. -/
def interpretRegion (interpOpCode : OpCodeInterpreter E) (region : RegionPtr)
    (values : Array RuntimeValue) {ctx : WfIRContext OpCode} (state : InterpreterState ctx)
    (inBounds : region.InBounds ctx.raw := by grind)
    : Code FreezeC E (InterpreterState ctx × Array RuntimeValue) :=
  Code.mrec (E := RunRegionE ctx (InterpreterState ctx)) (fun ⟨region, values, state, inBounds⟩ =>
    interpretCFG interpOpCode region values state inBounds) ⟨region, values, state, inBounds⟩

/-- Interpret a function body with the given runtime arguments and initial memory. -/
def interpretFunction (interpOpCode : OpCodeInterpreter E) (op : OperationPtr)
    (values : Array RuntimeValue) (mem : MemoryState) {ctx : WfIRContext OpCode}
    (opIn : op.InBounds ctx.raw := by grind)
    : Code FreezeC E (MemoryState × Array RuntimeValue) := do
  let some funcOp := FunctionOp.of? op ctx.raw | fail
  if h : op.getNumRegions ctx.raw ≠ 1 then
    fail
  else
    let (state, results) ← interpretRegion interpOpCode funcOp.getFunctionBody
      values ⟨.empty ctx, mem⟩
    return (state.memory, results)

end

/--
Interpret the function calls of `code` by running the callees in `functions` with `interpOpCode`.
Calling a symbol that is not a function is undefined behavior.
-/
def resolveCalls {EIn : Type} {E : EIn → Type} [ErrorE -< E] [UBE -< E]
    (interpOpCode : OpCodeInterpreter (CallE ⊕ₑ E)) (functions : FunctionMap)
    {ctx : WfIRContext OpCode} (code : Code FreezeC (CallE ⊕ₑ E) α) : Code FreezeC E α :=
  Code.interp_mrec (E := CallE) (fun ⟨callee, arguments, memory⟩ => do
    let some funcPtr := functions[callee]? | ub
    if h : funcPtr.InBounds ctx.raw then
      interpretFunction interpOpCode (ctx := ctx) funcPtr arguments memory
    else
      fail) code

end Exec

/-! ## The CTrees the interpreter denotes -/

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

end CTree
end Veir
