module

public import Veir.Parser.Parser
public import Veir.Rewriter.InsertPoint

public section

namespace Veir.Parser

open Veir.Parser.ParserError

variable {OpInfo : Type} [HasOpInfo OpInfo]
variable {m : Type → Type} [Monad m] [MonadExcept ParserError m]

/-- Check that a block has no arguments. -/
def checkBlockHasNoArgs (block : BlockPtr) (ctx : IRContext OpInfo)
    (hblock : block.InBounds ctx := by grind) : m (PLift (block.getNumArguments ctx hblock = 0)) :=
  if h : block.getNumArguments ctx hblock = 0 then pure ⟨h⟩
  else throwString s!"internal error: block has {block.getNumArguments ctx hblock} arguments, expected 0"

/-- Check that two values are distinct. -/
def checkValuesNe (v₁ v₂ : ValuePtr) : m (PLift (v₁ ≠ v₂)) :=
  if h : v₁ ≠ v₂ then pure ⟨h⟩
  else throwString s!"internal error: values are unexpectedly equal"

/-- Check that an operation has no regions. -/
def checkOpNoRegions (op : OperationPtr) (ctx : IRContext OpInfo)
    (hop : op.InBounds ctx := by grind) : m (PLift (op.getNumRegions ctx hop = 0)) :=
  if h : op.getNumRegions ctx hop = 0 then pure ⟨h⟩
  else throwString s!"internal error: operation unexpectedly has regions"

/-- Check that an operation has no uses. -/
def checkOpNoUses (op : OperationPtr) (ctx : IRContext OpInfo)
    (hop : op.InBounds ctx := by grind) : m (PLift (!op.hasUses ctx hop)) :=
  if h : !op.hasUses ctx hop then pure ⟨h⟩
  else throwString s!"internal error: operation unexpectedly has uses"

end Veir.Parser
