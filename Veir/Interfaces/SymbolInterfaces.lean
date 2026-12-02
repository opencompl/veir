module

public import Veir.IR.OpInfo

/-!
# Symbols and Symbol Tables

This file provides the `SymbolOpInterface` interface, which describes operations that define a
symbol. It also provides the lookup of symbols by name in the operations with the `SymbolTable`
trait.

Also see:
https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/IR/SymbolInterfaces.td
https://github.com/llvm/llvm-project/blob/main/mlir/docs/SymbolsAndSymbolTables.md
-/

namespace Veir

variable {OpCode : Type} [HasOpInfo OpCode]

public section

/-! ## SymbolOp -/

/--
Whether this operation is a symbol. As in MLIR, an optional symbol without a name is not a symbol.
-/
def OperationPtr.isSymbol (op : OperationPtr) (ctx : IRContext OpCode)
    (hop : op.InBounds ctx := by grind) : Bool :=
  (HasOpInfo.symbolInterface? (op.getOpType ctx hop)).any fun symbolInterface =>
    (symbolInterface.getSymName (op.getProperties ctx (op.getOpType ctx hop))).isSome

/-- An operation that is a symbol. -/
structure SymbolOp (ctx : IRContext OpCode) (op : OperationPtr) where
  inBounds : op.InBounds ctx
  symbolInterface : SymbolOpInterface (propertiesOf (op.getOpType ctx inBounds))
  symbolInterface?_eq : HasOpInfo.symbolInterface? (op.getOpType ctx inBounds) = some symbolInterface
  /-- The symbol has a name, which an optional symbol may lack. -/
  getSymName_isSome :
    (symbolInterface.getSymName (op.getProperties ctx (op.getOpType ctx inBounds) inBounds)).isSome

namespace SymbolOp

/--
The `SymbolOp` view of `op`, or `none` if it is not a symbol.

As with `mlir::dyn_cast<SymbolOpInterface>(op)` in MLIR, an optional symbol without a name is not a
symbol.
-/
@[inline]
def of? (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (SymbolOp ctx op) :=
  match h : HasOpInfo.symbolInterface? (op.getOpType ctx hop) with
  | some symbolInterface =>
    if hName : (symbolInterface.getSymName (op.getProperties ctx (op.getOpType ctx hop) hop)).isSome then
      some ⟨hop, symbolInterface, h, hName⟩
    else
      none
  | none => none

/--
The `SymbolOp` view of a symbol operation.

This is equivalent to `mlir::cast<SymbolOpInterface>(op)` in MLIR.
-/
@[inline]
def of (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind)
    (h : op.isSymbol ctx hop := by grind) : SymbolOp ctx op :=
  (of? op ctx hop).get (by grind [of?, OperationPtr.isSymbol])

variable {ctx : IRContext OpCode} {op : OperationPtr}

/-- Returns the name of the symbol. -/
def getSymName (symbolOp : SymbolOp ctx op) : StringAttr :=
  let opType := op.getOpType ctx symbolOp.inBounds
  let props := op.getProperties ctx opType symbolOp.inBounds
  (symbolOp.symbolInterface.getSymName props).get symbolOp.getSymName_isSome

end SymbolOp

/-! ## Symbol Tables -/

/-- Whether this operation has the `SymbolTable` trait. -/
def OperationPtr.isSymbolTable (op : OperationPtr) (ctx : IRContext OpCode)
    (hop : op.InBounds ctx := by grind) : Bool :=
  HasOpInfo.isSymbolTable (op.getOpType ctx hop)

/-- An operation that has the `SymbolTable` trait. -/
structure SymbolTableOp (ctx : IRContext OpCode) (op : OperationPtr) : Type where
  inBounds : op.InBounds ctx
  isSymbolTable : HasOpInfo.isSymbolTable (op.getOpType ctx inBounds)

namespace SymbolTableOp

/--
The `SymbolTableOp` view of `op`, or `none` if it does not have the `SymbolTable` trait.

This is equivalent to `op->hasTrait<OpTrait::SymbolTable>()` in MLIR.
-/
@[inline]
def of? (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (SymbolTableOp ctx op) :=
  if h : HasOpInfo.isSymbolTable (op.getOpType ctx hop) then some ⟨hop, h⟩ else none

/-- The `SymbolTableOp` view of an operation with the `SymbolTable` trait. -/
@[inline]
def of (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind)
    (h : op.isSymbolTable ctx hop := by grind) : SymbolTableOp ctx op :=
  (of? op ctx hop).get (by grind [of?, OperationPtr.isSymbolTable])

/-- The first operation from `op` onward in its block that defines the symbol `name`. -/
private partial def findSymbolFrom? (op : OperationPtr) (ctx : IRContext OpCode)
    (name : StringAttr) (hop : op.InBounds ctx) (hctx : ctx.FieldsInBounds) :
    Option {found : OperationPtr // found.InBounds ctx} := do
  if (SymbolOp.of? op ctx hop).map (·.getSymName) = some name then
    return ⟨op, hop⟩
  rlet some next := op.getNextOp ctx hop | none
  findSymbolFrom? next ctx name (by grind) hctx

variable {ctx : IRContext OpCode} {op : OperationPtr}

/-- Returns the symbol named `name` defined directly in the symbol table. -/
def lookupSymbol? (symbolTableOp : SymbolTableOp ctx op) (name : StringAttr)
    (hop : op.InBounds ctx := symbolTableOp.inBounds) (hctx : ctx.FieldsInBounds := by grind) :
    Option {found : OperationPtr // found.InBounds ctx} := do
  rlet some region := (op.getRegions ctx hop)[0]? | none
  have hregion : region.InBounds ctx := by
    apply OperationPtr.getRegions_inBounds hctx hop
    grind [Array.mem_of_getElem?]
  rlet some block := region.getFirstBlock ctx hregion | none
  rlet some firstOp := block.getFirstOp ctx (by grind) | none
  findSymbolFrom? firstOp ctx name (by grind) hctx

end SymbolTableOp

/--
Returns the symbol named `name` defined directly in the certified symbol table `op`.
-/
def OperationPtr.lookupSymbolIn (op : OperationPtr) (ctx : IRContext OpCode)
    (name : StringAttr) (hop : op.InBounds ctx := by grind)
    (hctx : ctx.FieldsInBounds := by grind) (htable : op.isSymbolTable ctx hop := by grind) :
    Option {found : OperationPtr // found.InBounds ctx} :=
  (SymbolTableOp.of op ctx hop htable).lookupSymbol? name hop hctx

/--
Returns the closest symbol table containing `op`, which is `op` itself if it is a symbol table.

This differs from upstream MLIR in that an unregistered operation does not end the search.
-/
partial def OperationPtr.getNearestSymbolTable? (op : OperationPtr) (ctx : IRContext OpCode)
    (hop : op.InBounds ctx := by grind) (hctx : ctx.FieldsInBounds := by grind) :
    Option ((table : OperationPtr) × SymbolTableOp ctx table) := do
  if let some table := SymbolTableOp.of? op ctx hop then
    return ⟨op, table⟩
  let parent ← op.getParentOp ctx hop hctx
  parent.val.getNearestSymbolTable? ctx parent.property hctx

/-- Returns the symbol named `name` in the closest symbol table containing `op`. -/
def OperationPtr.lookupNearestSymbolFrom? (op : OperationPtr) (ctx : IRContext OpCode)
    (name : StringAttr) (hop : op.InBounds ctx := by grind)
    (hctx : ctx.FieldsInBounds := by grind) :
    Option {found : OperationPtr // found.InBounds ctx} := do
  let ⟨_, table⟩ ← op.getNearestSymbolTable? ctx hop hctx
  table.lookupSymbol? name table.inBounds hctx

end

end Veir
