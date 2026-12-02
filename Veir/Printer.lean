module

public import Veir.IR.Basic
public import Veir.Dialects.Builtin.OpInfo
public import Veir.Printer.CustomPrinting
import Veir.Rewriter.Basic

open Veir
public section
namespace Veir

structure PrinterOptions where
  printGenericOpForm : Bool := false
  deriving Inhabited, DecidableEq, Repr

end Veir
namespace Veir.Printer

variable {OpCode : Type} [IsOpCode OpCode] [HasDialect OpCode Builtin]
  [HasCustomPrinting OpCode OpCode]
variable {ctx : WfIRContext OpCode}

namespace OpPrinter

private def increaseIndent : OpPrinter ctx Unit := modify (· + 1)
private def decreaseIndent : OpPrinter ctx Unit := modify fun n => if n == 0 then 0 else n - 1

private def printIndent : OpPrinter ctx Unit := do
  let n ← (get : OpPrinter ctx Nat)
  for _ in List.range n do printString "  "

private def printOpResults (op : OperationPtr) (hop : op.InBounds ctx.raw) : OpPrinter ctx Unit := do
  let count := op.getNumResults ctx.raw hop
  if count != 0 then
    printString s!"%{op.id}"
    if count > 1 then printString s!":{count}"
    printString " = "

private def printOpOperands (op : OperationPtr) (hop : op.InBounds ctx.raw) : OpPrinter ctx Unit := do
  printString "("
  for (value, index) in (op.getOperands ctx.raw hop).attach.zipIdx do
    if index != 0 then printString ", "
    printOperand value.val (OperationPtr.getOperands_inBounds ctx.wellFormed.inBounds hop value.property)
  printString ")"

private def printBlockOperands (op : OperationPtr) (hop : op.InBounds ctx.raw) : OpPrinter ctx Unit := do
  let successors := op.getSuccessors ctx.raw hop
  if successors.isEmpty then return
  printString " ["
  for (block, index) in successors.zipIdx do
    if index != 0 then printString ", "
    printSuccessor block
  printString "]"

end OpPrinter

private def printOpAttrDict (op : OperationPtr) (hop : op.InBounds ctx.raw) : OpPrinter ctx Unit := do
  let attrs := op.getAttributes ctx.raw hop
  if attrs.entries.isEmpty then return
  OpPrinter.printString s!" {attrs}"

private def printOpProperties (op : OperationPtr) (hop : op.InBounds ctx.raw) : OpPrinter ctx Unit := do
  let opcode := op.getOpType ctx.raw hop
  let properties := op.getProperties ctx.raw opcode hop (by grind)
  let attrs := IsOpCode.toAttrDict opcode properties
  if attrs.isEmpty then return
  OpPrinter.printString s!" <{DictionaryAttr.fromArray attrs.toArray}>"

mutual

private partial def printOpList (op : OperationPtr) (options : PrinterOptions)
    (hop : op.InBounds ctx.raw) : OpPrinter ctx Unit := do
  printOperation op options hop
  match hNext : op.getNextOp ctx.raw hop with
  | none => pure ()
  | some next => printOpList next options (by grind)

private partial def printBlock (block : BlockPtr) (options : PrinterOptions)
    (hblock : block.InBounds ctx.raw) : OpPrinter ctx Unit := do
  OpPrinter.printIndent
  OpPrinter.printString s!"^{block.id}("
  for (argument, index) in (block.argumentPtrs ctx.raw hblock).zipIdx do
    if index != 0 then OpPrinter.printString ", "
    OpPrinter.printRegionArgument argument.val argument.property
    OpPrinter.printString s!" : {argument.val.getType ctx.raw argument.property}"
  OpPrinter.printString "):"
  OpPrinter.printNewline
  match hFirst : block.getFirstOp ctx.raw hblock with
  | none => pure ()
  | some first =>
    OpPrinter.increaseIndent
    printOpList first options (by grind)
    OpPrinter.decreaseIndent

private partial def printBlockList (block : BlockPtr) (options : PrinterOptions)
    (hblock : block.InBounds ctx.raw) : OpPrinter ctx Unit := do
  printBlock block options hblock
  match hNext : block.getNextBlock ctx.raw hblock with
  | none => pure ()
  | some next => printBlockList next options (by grind)

private partial def printRegionImpl (region : RegionPtr) (printEntryBlockArgs : Bool)
    (options : PrinterOptions) (hr : region.InBounds ctx.raw) : OpPrinter ctx Unit := do
  OpPrinter.printString "{"
  match hFirst : region.getFirstBlock ctx.raw hr with
  | none => OpPrinter.printString "}"
  | some block =>
    have hb : block.InBounds ctx.raw := by grind
    OpPrinter.printNewline
    OpPrinter.increaseIndent
    if printEntryBlockArgs then
      printBlockList block options hb
    else
      match hOp : block.getFirstOp ctx.raw hb with
      | none => pure ()
      | some first => printOpList first options (by grind)
      match hNext : block.getNextBlock ctx.raw hb with
      | none => pure ()
      | some next => printBlockList next options (by grind)
    OpPrinter.decreaseIndent
    OpPrinter.printIndent
    OpPrinter.printString "}"

private partial def printRegions (op : OperationPtr) (options : PrinterOptions)
    (hop : op.InBounds ctx.raw) : OpPrinter ctx Unit := do
  let regions := op.getRegions ctx.raw hop
  if regions.isEmpty then return
  OpPrinter.printString "("
  for (region, index) in regions.attach.zipIdx do
    if index != 0 then OpPrinter.printString ", "
    printRegionImpl region.val true options
      (OperationPtr.getRegions_inBounds ctx.wellFormed.inBounds hop region.property)
  OpPrinter.printString ")"

private partial def printOperation (op : OperationPtr) (options : PrinterOptions)
    (hop : op.InBounds ctx.raw) : OpPrinter ctx Unit := do
  let opcode := op.getOpType ctx.raw hop
  if !options.printGenericOpForm then
    match HasCustomPrinting.customPrinter? (Dialect := OpCode) (GlobalOpCode := OpCode) opcode with
    | none => pure ()
    | some printer =>
      OpPrinter.printIndent
      OpPrinter.printOpResults op hop
      OpPrinter.printString s!"{String.fromUTF8! (IsOpCode.name opcode)}"
      printer ctx op hop (by grind)
      OpPrinter.printNewline
      return
  OpPrinter.printIndent
  OpPrinter.printOpResults op hop
  let name : ByteArray := match hOpcode : toDialect? Builtin opcode with
    | some .unregistered =>
      (op.getProperties ctx.raw Builtin.unregistered hop (by grind)).opName
    | _ => IsOpCode.name opcode
  OpPrinter.printString s!"\"{String.fromUTF8! name}\""
  OpPrinter.printOpOperands op hop
  OpPrinter.printBlockOperands op hop
  printOpProperties op hop
  if op.getNumRegions ctx.raw hop > 0 then
    OpPrinter.printString " "
    printRegions op options hop
  printOpAttrDict op hop
  OpPrinter.printString " : "
  OpPrinter.printFunctionalType op hop
  OpPrinter.printNewline
end

private partial def makeOpPrinterContext (ctx : WfIRContext OpCode) (options : PrinterOptions) :
    OpPrinterContext ctx :=
  OpPrinterContext.create ctx fun region hr printArgs =>
    ReaderT.run (printRegionImpl region printArgs options hr) (makeOpPrinterContext ctx options)

def printModule (ctx : WfIRContext OpCode) (op : OperationPtr) (options : PrinterOptions := {})
    (hop : op.InBounds ctx.raw := by grind) : IO Unit :=
  OpPrinter.run (makeOpPrinterContext ctx options) 0 (printOperation op options hop)

end Veir.Printer
