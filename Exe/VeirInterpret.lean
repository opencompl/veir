import Veir.Parser.MlirParser
import Veir.Verifier
import Veir.Interpreter.Basic
import Veir.Interpreter.CTreeInterpreter
import Veir.Interpreter.CTreeRunner
import Veir.Input
import Veir.Panic

/-!
  # Veir Interpreter CLI Tool

  This file implements a simple command-line tool that reads an MLIR
  program from a file or from standard input, finds a zero-argument
  function-like operation named `main`, and then executes that function
  using the interpreter defined in `Veir.Interpreter`.
  With `--ctree`, it uses the CTree-based interpreter instead.
 -/

open Veir.Parser
open Veir.Input
open Veir

/-- Returns true if `op` is a viable zero-argument `@main` function. -/
private def isZeroArgMainFunc (ctx : IRContext OpCode) (op : OperationPtr) : Bool :=
  match FunctionOp.of? op ctx with
  | some funcOp =>
    String.fromUTF8! funcOp.getSymName.value == "main" && funcOp.getNumArguments == 0
  | none => false

/-- Scan the module's top-level ops for entry points. -/
partial def scanEntryPoints (ctx : IRContext OpCode) (op : Option OperationPtr)
    (entryPoints : List {op : OperationPtr // op.isFunctionLike ctx} := []) :
    IO (List {op : OperationPtr // op.isFunctionLike ctx}) := do
  match op with
  | none => return entryPoints
  | some op =>
    if hIsFunc : op.isFunctionLike ctx then
      let entryPoints := if isZeroArgMainFunc ctx op then ⟨op, hIsFunc⟩ :: entryPoints else entryPoints
      scanEntryPoints ctx (op.getNextOp! ctx) entryPoints
    else
      match op.getOpType! ctx with
      | .llvm .module_flags | .llvm .mlir__global =>
        scanEntryPoints ctx (op.getNextOp! ctx) entryPoints
      | _ =>
        IO.eprintln "Error: unsupported top-level operation; expected a function, llvm.mlir.global, or llvm.module_flags"
        IO.Process.exit 1

/-- Resolve the unique entry point of the module, if one exists. -/
def resolveEntryPoint (ctx : IRContext OpCode) (moduleOp : OperationPtr) :
    IO {op : OperationPtr // op.isFunctionLike ctx} := do
  let region := moduleOp.getRegion! ctx 0
  let entryPoints ←
    match region.getFirstBlock! ctx with
    | none => pure []
    | some blockPtr => scanEntryPoints ctx (blockPtr.getFirstOp! ctx)
  match entryPoints with
  | [] =>
    IO.eprintln "Error: No entry point: define a zero-argument function named 'main'"
    IO.Process.exit 1
  | [mainOp] => return mainOp
  | _ =>
    IO.eprintln "Error: Multiple entry points: define exactly one zero-argument function named 'main'"
    IO.Process.exit 1

/-- The value of an interpretation that must succeed before `main` can run. -/
private def expectOk (what : String) : Interp α → IO α
  | .ok a => pure a
  | .ub _ => do
    IO.println "Undefined behavior"
    IO.Process.exit 0
  | .fail _ => do
    IO.eprintln s!"error: failed to initialize {what}"
    IO.Process.exit 1

/--
  Give each global and function of the module an object, before any of them
  is initialized, so that an initializer can take the address of any symbol.
  A function gets an object of no bytes. Returns the globals still to be
  initialized, with their objects, and the functions.
-/
partial def allocateGlobals (ctx : WfIRContext OpCode) (op : Option OperationPtr)
    (mem : MemoryState) (pending : Array (OperationPtr × Data.Pointer) := #[])
    (functions : CTree.FunctionMap := {}) :
    IO (MemoryState × Array (OperationPtr × Data.Pointer) × CTree.FunctionMap) := do
  let some op := op | return (mem, pending, functions)
  let raw : IRContext OpCode := ctx
  let (mem, pending, functions) ← match op.getOpType! raw with
    | .llvm .mlir__global => do
      let props : LLVMGlobalProperties := op.getProperties! raw (OpCode.llvm .mlir__global)
      let name := "@" ++ String.fromUTF8! props.sym_name.value
      let some size := DataLayout.riscv64.getTypeAllocSize props.global_type.val
        | IO.eprintln s!"error: cannot size global {name}"; IO.Process.exit 1
      -- The new object is the last one.
      let index := mem.objects.size
      let (mem, ptr) ← expectOk name (mem.alloc size.toUInt64)
      pure ({ mem with globals := mem.globals.insert name index }, pending.push (op, ptr),
        functions)
    | _ =>
      match FunctionOp.of? op raw with
      | some funcOp =>
        let name := "@" ++ String.fromUTF8! funcOp.getSymName.value
        let index := mem.objects.size
        let (mem, _) ← expectOk name (mem.alloc 0)
        pure ({ mem with globals := mem.globals.insert name index }, pending,
          functions.insert name op)
      | none => pure (mem, pending, functions)
  allocateGlobals ctx (op.getNextOp! raw) mem pending functions

/--
  Fill the object of a global with its `value`, or with what its initializer
  region returns. A global with neither stays poison. With `useCTree`, the
  initializer region runs with the CTree-based interpreter.
-/
def initializeGlobal (ctx : WfIRContext OpCode) (functions : CTree.FunctionMap)
    (op : OperationPtr) (ptr : Data.Pointer) (mem : MemoryState) (useCTree : Bool) :
    IO MemoryState := do
  let raw : IRContext OpCode := ctx
  let props : LLVMGlobalProperties := op.getProperties! raw (OpCode.llvm .mlir__global)
  let name := "@" ++ String.fromUTF8! props.sym_name.value
  match props.value with
  | some (.integerAttr a) =>
    let bw := a.type.bitwidth
    expectOk name (mem.llvmStore ptr (.int bw (.val (BitVec.ofInt bw a.value))))
  | some (.stringAttr str) => expectOk name (mem.store ptr str.value)
  | some _ => IO.eprintln s!"error: unsupported value of global {name}"; IO.Process.exit 1
  | none =>
    if hop : ¬op.InBounds ctx.raw then pure mem
    else if h : op.getNumRegions ctx.raw ≠ 1 then pure mem
    else
      let region := op.getRegion ctx.raw 0
      match region.getFirstBlock ctx.raw with
      | none => pure mem
      | some _ => do
        let initial : InterpreterState ctx := ⟨{ EffectState.empty with memory := mem }, .empty ctx⟩
        let (state, results) ← expectOk name <|
          if useCTree then
            Tree.run <| CTree.resolveCalls @CTree.interpretOp' (ctx := ctx) functions
              (CTree.interpretRegion @CTree.interpretOp' region #[] initial)
          else interpretRegion region #[] (ctx := ctx) initial
        let some value := results[0]? | pure state.memory
        expectOk name (state.memory.llvmStore ptr value)

/--
  Give each global and function of the module an object before `main` runs,
  in two passes: first every object, then every initial value.
-/
def materializeGlobals (ctx : WfIRContext OpCode) (op : Option OperationPtr)
    (mem : MemoryState) (useCTree : Bool) : IO (MemoryState × CTree.FunctionMap) := do
  let (mem, pending, functions) ← allocateGlobals ctx op mem
  let mem ← pending.foldlM
    (fun mem (op, ptr) => initializeGlobal ctx functions op ptr mem useCTree) mem
  return (mem, functions)

/--
  Arguments for the `veir-interpret` command-line tool, parsed from the CLI.
-/
structure VeirInterpretArgs where
  /-- The input filename. -/
  filename : Option String
  /-- Whether to run `main` with the CTree-based interpreter. -/
  useCTree : Bool

/--
  Parse CLI arguments. Returns an error if the arguments are malformed.
-/
def parseArgs (args : List String) : Except String VeirInterpretArgs := do
  let (flags, positional) := args.partition (·.startsWith "-")
  -- Consume `--ctree` if present.
  let useCTree := flags.contains "--ctree"
  let flags := flags.filter (· != "--ctree")
  -- If anything survived, it was unrecognized and we error out.
  if let some flag := flags.head? then
    throw s!"Unrecognized flag '{flag}'."
  return { filename := ← inputSourceOfArgs positional, useCTree }

set_option warn.sorry false in
def main (args : List String) : IO Unit := do
  enableExitOnPanic
  let { filename, useCTree } ←
    match parseArgs args with
    | .ok args => pure args
    | .error errMsg =>
      IO.eprintln errMsg
      IO.eprintln "Usage: veir-interpret [--ctree] [filename]"
      IO.eprintln "  Reads the program from standard input if no filename is given."
      IO.eprintln "  --ctree runs `main` and global initializers with the CTree-based interpreter."
      IO.Process.exit 2
  match ← parseSourceFile filename (allowUnregisteredDialect := true) with
  | .ok (ctx, op, source) =>
    let rawCtx : IRContext OpCode := ctx
    let mainOp ← resolveEntryPoint rawCtx op
    let mainFunc := FunctionOp.of mainOp.val rawCtx mainOp.property
    let firstOp := ((op.getRegion! rawCtx 0).getFirstBlock! rawCtx).bind
      fun b => b.getFirstOp! rawCtx
    let (mem, functions) ← materializeGlobals ctx firstOp MemoryState.empty useCTree
    let result :=
      if useCTree then
        (Tree.run <| CTree.resolveCalls @CTree.interpretOp' (ctx := ctx) functions
          (CTree.interpretFunction @CTree.interpretOp' (ctx := ctx) mainOp.val #[] mem
            (by sorry))).map (·.2)
      else
        let es := { EffectState.empty with memory := mem }
        (interpretFunction (ctx := ctx) mainFunc #[] es (by sorry)).map (·.2)
    match result with
    | .ok results => IO.println s!"Program output: {results}"
    | .ub op? =>
      IO.println "Undefined behavior"
      if let some op := op? then
        IO.println (source.formatAt op "note" "triggered here")
    | .fail op? =>
      match op? with
      | some op => IO.eprintln (source.formatAt op "error" "failed to interpret operation")
      | none => IO.eprintln "error: failed to interpret module"
      IO.Process.exit 1
  | .error errMsg =>
    IO.eprintln errMsg
    IO.Process.exit 1
