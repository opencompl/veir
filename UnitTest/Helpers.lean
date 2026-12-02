import Veir.GlobalOpInfo
import Veir.Input

open Veir

/-! Helpers to navigate parsed IR in unit tests. -/

/-- Parse a literal fixture whose success is proved at its call site. -/
def parseFixture (text : String) (verifyAfterParse : Bool := true)
    (hSuccess : (Veir.Input.parseSourceStringWithBounds text.toUTF8
      (verifyAfterParse := verifyAfterParse)).isOk := by native_decide) : Veir.Input.ParsedSource :=
  match hParsed : Veir.Input.parseSourceStringWithBounds text.toUTF8
      (verifyAfterParse := verifyAfterParse) with
  | .ok parsed => parsed
  | .error _ => False.elim (by rw [hParsed] at hSuccess; contradiction)

/-- The certified first operation in a body, if it exists. -/
def Veir.OperationPtr.body (op : OperationPtr) (ctx : WfIRContext OpCode)
    (hop : op.InBounds ctx.raw) : Option {child : OperationPtr // child.InBounds ctx.raw} := do
  rlet some region := (op.getRegions ctx.raw hop)[0]? | none
  have hregion : region.InBounds ctx.raw := by
    apply OperationPtr.getRegions_inBounds (by grind) hop
    grind [Array.mem_of_getElem?]
  rlet some block := region.getFirstBlock ctx.raw hregion | none
  rlet some child := block.getFirstOp ctx.raw (by grind) | none
  return ⟨child, by grind⟩

/-- The certified next operation, if it exists. -/
def Veir.OperationPtr.next (op : OperationPtr) (ctx : WfIRContext OpCode)
    (hop : op.InBounds ctx.raw) : Option {next : OperationPtr // next.InBounds ctx.raw} := do
  rlet some next := op.getNextOp ctx.raw hop | none
  return ⟨next, by grind⟩

