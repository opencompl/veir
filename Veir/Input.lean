module

public import Veir.Parser.MlirParser
public import Veir.Parser.ParserError
public import Veir.GlobalOpInfo
import Veir.Verifier

/-!
  Helpers shared by the VeIR command-line tools (`veir-opt`, `veir-interpret`,
  `veir2mir`) for reading an input program from a file or from standard input
  and parsing it into a well-formed IR context.

  When no file argument is given, the program is read from standard input.
 -/

open Veir.Parser
open Veir

public section

namespace Veir.Input

/-- Read the input program from `filename`, or from standard input when it is
    `none`. -/
def getFileContent (filename : Option String) : ExceptT String IO ByteArray := do
  if let some f := filename then
    try
      return ← IO.FS.readBinFile f
    catch e =>
      throw s!"Error reading file '{f}': {e}"
  return ← IO.FS.Stream.readBinToEnd (←IO.getStdin)

/--
  The source input of a parsed program, along with the location of each parsed operation.
-/
structure SourceInfo where
  /-- The name of the source. -/
  sourceName : String
  /-- The content of the source. -/
  content : ByteArray
  /-- The location in `content` for each parsed operation. -/
  opLocations : Std.HashMap OperationPtr Parser.Location

/--
  Format a caret-style diagnostic about `op`.
  The location is <unknown location> if `op` was not parsed from the source.
-/
def SourceInfo.formatAt (info : SourceInfo) (op : OperationPtr) (severity msg : String) : String :=
  ParserError.formatLabel info.sourceName info.content severity info.opLocations[op]? msg

/-- A parsed program with an erased certificate for its root. -/
structure ParsedSource where
  ctx : WfIRContext OpCode
  op : OperationPtr
  source : SourceInfo
  opIn : op.InBounds ctx.raw

/-- Parse program bytes starting at `start` into a well-formed IR context and its top-level
    operation, formatting parse errors caret-style against `sourceName`.
    Unless `verifyAfterParse` is false, the program is also verified. -/
def parseSourceStringWithBounds (content : ByteArray) (sourceName : String := "<string>")
    (allowUnregisteredDialect : Bool := false) (verifyAfterParse : Bool := true)
    (start : Parser.Location := { byteOffset := 0 }) :
    Except String ParsedSource := do
  let some (ctx, _) := WfIRContext.create OpCode
    | throw "Failed to create IR context"
  match ParserState.fromInput content start with
  | .ok parser =>
    let state := MlirParserState.fromContext ctx allowUnregisteredDialect
    match (parseTopLevelOpWithBounds state).run parser with
    | .ok parsed _ =>
      let state := parsed.state
      let op := parsed.op
      if verifyAfterParse then
        if let .error err := state.ctx.verify op parsed.opIn then
          throw s!"Error verifying input program: {err}"
      return ⟨state.ctx, op, { sourceName, content, opLocations := state.opLocations }, parsed.opIn⟩
    | .error err _ =>
      throw (err.format sourceName content)
  | .error err =>
    throw (err.format sourceName content)

/-- Projection for clients which only inspect the parsed context and source locations. -/
def parseSourceString (content : ByteArray) (sourceName : String := "<string>")
    (allowUnregisteredDialect : Bool := false) (verifyAfterParse : Bool := true)
    (start : Parser.Location := { byteOffset := 0 }) :
    Except String (WfIRContext OpCode × OperationPtr × SourceInfo) :=
  (parseSourceStringWithBounds content sourceName allowUnregisteredDialect verifyAfterParse start).map
    (fun parsed => (parsed.ctx, parsed.op, parsed.source))

/-- Read and parse the input program, naming the source `<stdin>` when it comes
    from standard input. -/
def parseSourceFile (filename : Option String) (allowUnregisteredDialect : Bool := false)
    (verifyAfterParse : Bool := true) :
    ExceptT String IO (WfIRContext OpCode × OperationPtr × SourceInfo) := do
  let content ← getFileContent filename
  let sourceName := if let some f := filename then f else "<stdin>"
  liftExcept (parseSourceString content sourceName allowUnregisteredDialect verifyAfterParse)

/-- Read and parse a program while retaining its root certificate. -/
def parseSourceFileWithBounds (filename : Option String) (allowUnregisteredDialect : Bool := false)
    (verifyAfterParse : Bool := true) : ExceptT String IO ParsedSource := do
  let content ← getFileContent filename
  let sourceName := if let some f := filename then f else "<stdin>"
  liftExcept (parseSourceStringWithBounds content sourceName allowUnregisteredDialect verifyAfterParse)

/-- Map positional CLI arguments to an input source: `[]` means standard input;
    a single argument names the input file. -/
def inputSourceOfArgs (positional : List String) : Except String (Option String) :=
  match positional with
  | [] => .ok none
  | [filename] => .ok (some filename)
  | _ => .error "Expected at most one positional argument for the input filename."

/-- The marker separating the chunks of a split input by default. -/
def defaultSplitMarker : String := "// -----"

/-- The start and end byte offsets of the chunks of `content` separated by `splitMarker`.
    Without `splitMarker`, all of `content` is one chunk. -/
def splitInput (content : ByteArray) : (splitMarker : Option String) → Array (Nat × Nat)
  | none => #[(0, content.size)]
  | some marker =>
    ((String.fromUTF8! content).split marker).toArray.map fun chunk =>
      (chunk.startInclusive.offset.byteIdx, chunk.endExclusive.offset.byteIdx)

end Veir.Input

end
