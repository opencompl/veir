module

public import Veir.Printer.CustomPrinting
public import Veir.Dialects.Func.OpInfo

namespace Veir
open Printer.OpPrinter
public section

variable {GlobalOpCode : Type} [IsOpCode GlobalOpCode] [HasDialect GlobalOpCode Func]

/-- `func.func` custom syntax, with allocation and opcode certificates from dispatch. -/
def Func.printFuncFunc : Printer.CustomPrinter (ofDialect GlobalOpCode Func.func) :=
    fun ctx op hop hOpcode => do
  let props : FuncFuncProperties := op.getProperties ctx.raw Func.func hop hOpcode
  let functionType := props.function_type
  let regions := (op.getRegions ctx.raw hop).attach
  let some body := regions[0]?
    | throw (IO.userError "func.func: expected a body region")
  have hr := OperationPtr.getRegions_inBounds ctx.wellFormed.inBounds hop body.property
  let entry := body.val.getFirstBlock ctx.raw hr
  let visibility? := props.extra.entries.find? fun (k, _) => k == "sym_visibility".toUTF8
  let extraWithoutVisibility := DictionaryAttr.fromArray (props.extra.entries.filter fun (k, value) =>
    k != "sym_visibility".toUTF8 || !value.isa StringAttr)
  let operationAttrs := op.getAttributes ctx.raw hop
  printString " "
  if let some (_, .stringAttr visibility) := visibility? then
    unless visibility.value == "public".toUTF8 do
      printString s!"{String.fromUTF8! visibility.value} "
  printSymbolName props.sym_name.value
  printString "("
  match hEntry : entry with
  | some block =>
    have hb : block.InBounds ctx.raw := by grind
    let args := block.argumentPtrs ctx.raw hb
    for (argument, index) in args.zipIdx do
      if index != 0 then printString ", "
      printRegionArgument argument.val argument.property
      printString s!": {argument.val.getType ctx.raw argument.property}"
    if functionType.isVarArg then
      if !args.isEmpty then printString ", "
      printString "..."
  | none =>
    for (type, index) in functionType.inputs.zipIdx do
      if index != 0 then printString ", "
      printType type
    if functionType.isVarArg then
      if !functionType.inputs.isEmpty then printString ", "
      printString "..."
  printString ")"
  let outputs := functionType.outputs
  if hsingle : outputs.size = 1 then
    let type := outputs[0]'(by omega)
    match type with
    | .functionType _ => printString s!" -> ({type})"
    | _ => printString s!" -> {type}"
  else if outputs.size > 1 then
    printString " -> ("
    for (type, index) in outputs.zipIdx do
      if index != 0 then printString ", "
      printString s!"{type}"
    printString ")"
  printOptionalAttrDictWithKeyword extraWithoutVisibility
  printOptionalAttrDictWithKeyword operationAttrs #["sym_name", "sym_visibility", "function_type"]
  if entry.isSome then
    printString " "
    printRegion body.val false hr

instance {GlobalOpCode : Type} [IsOpCode GlobalOpCode] [HasDialect GlobalOpCode Func] :
    HasCustomPrinting Func GlobalOpCode where
  customPrinter?
    | .func => some (Func.printFuncFunc (GlobalOpCode := GlobalOpCode))
    | _ => none

end
end Veir
