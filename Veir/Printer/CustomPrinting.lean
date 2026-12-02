module

/-
# Certified custom-printer services

The reader is indexed by the immutable well-formed context being printed. Pointer
certificates are erased; recursive callbacks receive the certificate of their region.
-/

public import Veir.IR.WellFormed
public import Veir.IR.OpCode

namespace Veir
public section
namespace Printer

variable {OpCode : Type} [IsOpCode OpCode]

structure OpPrinterContext (ctx : WfIRContext OpCode) where
  private printRegion : (region : RegionPtr) → region.InBounds ctx.raw → Bool → StateT Nat IO Unit
  deriving Inhabited

/-- Supply the recursive printer without storing another copy of the IR context. -/
def OpPrinterContext.create (ctx : WfIRContext OpCode)
    (printRegion : (region : RegionPtr) → region.InBounds ctx.raw → Bool → StateT Nat IO Unit) :
    OpPrinterContext ctx := ⟨printRegion⟩

abbrev OpPrinter (ctx : WfIRContext OpCode) :=
  ReaderT (OpPrinterContext ctx) (StateT Nat IO)

namespace OpPrinter

variable {ctx : WfIRContext OpCode}

def run (context : OpPrinterContext ctx) (indent : Nat) (action : OpPrinter ctx α) : IO α :=
  StateT.run' (ReaderT.run action context) indent

def getContext : OpPrinter ctx (IRContext OpCode) := pure ctx.raw

def printString (s : String) : OpPrinter ctx Unit := (IO.print s : IO Unit)

def printNewline : OpPrinter ctx Unit := (IO.println "" : IO Unit)

def printSymbolName (sym : ByteArray) : OpPrinter ctx Unit := do
  let some s := String.fromUTF8? sym
    | printString s!"@\"{escapeStringLiteral sym}\""
  let isAsciiAlpha (c : Char) : Bool :=
    ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
  let isBare := !s.isEmpty && (isAsciiAlpha s.front || s.front == '_') &&
    s.all (fun c => isAsciiAlpha c || ('0' ≤ c && c ≤ '9') || c == '_' || c == '.' || c == '$')
  if isBare then printString s!"@{s}"
  else printString s!"@\"{escapeStringLiteral sym}\""

def printType (t : Attribute) : OpPrinter ctx Unit := printString s!"{t}"

def printAttribute (a : Attribute) : OpPrinter ctx Unit := printString s!"{a}"

/-- SSA names use the canonical owner and index encoded by a certified pointer. -/
def printOperand (value : ValuePtr) (hv : value.InBounds ctx.raw := by grind) : OpPrinter ctx Unit := do
  match hValue : value with
  | .opResult result =>
    let owner := result.op
    if owner.getNumResults ctx.raw (by grind) == 1 then
      printString s!"%{owner.id}"
    else
      printString s!"%{owner.id}#{result.index}"
  | .blockArgument argument =>
    printString s!"%arg{argument.block.id}_{argument.index}"

def printRegionArgument (value : ValuePtr) (hv : value.InBounds ctx.raw := by grind) : OpPrinter ctx Unit :=
  printOperand value hv

def printSuccessor (block : BlockPtr) : OpPrinter ctx Unit := printString s!"^{block.id}"

def printFunctionalType (op : OperationPtr) (hop : op.InBounds ctx.raw := by grind) : OpPrinter ctx Unit := do
  printString "("
  for (type, index) in (op.getOperandTypes ctx.raw hop ctx.wellFormed.inBounds).zipIdx do
    if index != 0 then printString ", "
    printString s!"{type}"
  printString ") -> "
  let results := op.getResultTypes ctx.raw hop
  if results.isEmpty then
    printString "()"
  else if hsingle : results.size = 1 then
    let type := results[0]'(by omega)
    match type.val with
    | .functionType _ => printString s!"({type})"
    | _ => printString s!"{type}"
  else
    printString "("
    for (type, index) in results.zipIdx do
      if index != 0 then printString ", "
      printString s!"{type}"
    printString ")"

def printOptionalAttrDict (attrs : DictionaryAttr) (elided : Array String := #[]) : OpPrinter ctx Unit := do
  let elidedBytes := elided.map (·.toUTF8)
  let filtered := attrs.entries.filter fun (k, _) => !elidedBytes.contains k
  if filtered.isEmpty then return
  printString " "
  printString s!"{{ attrs with entries := filtered }}"

def printOptionalAttrDictWithKeyword (attrs : DictionaryAttr) (elided : Array String := #[]) : OpPrinter ctx Unit := do
  let elidedBytes := elided.map (·.toUTF8)
  let filtered := attrs.entries.filter fun (k, _) => !elidedBytes.contains k
  if filtered.isEmpty then return
  printString " attributes "
  printString s!"{{ attrs with entries := filtered }}"

def printRegion (region : RegionPtr) (printEntryBlockArgs : Bool := false)
    (hr : region.InBounds ctx.raw := by grind) : OpPrinter ctx Unit := do
  let context ← read
  monadLift (context.printRegion region hr printEntryBlockArgs)

end OpPrinter

/-- A custom printer receives both allocation and dispatch certificates. -/
abbrev CustomPrinter (opcode : OpCode) :=
  (ctx : WfIRContext OpCode) → (op : OperationPtr) →
  (hop : op.InBounds ctx.raw) → op.getOpType ctx.raw hop = opcode → OpPrinter ctx Unit

end Printer

class HasCustomPrinting (Dialect GlobalOpCode : Type)
    [IsOpCode Dialect] [IsOpCode GlobalOpCode] [HasDialect GlobalOpCode Dialect] where
  customPrinter? (opcode : Dialect) :
    Option (Printer.CustomPrinter (ofDialect GlobalOpCode opcode)) := none

end
end Veir
