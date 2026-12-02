module

public import Veir.Rewriter.WfRewriter
public import Veir.Interfaces.SymbolInterfaces

namespace Veir

variable {OpCode : Type} [HasOpInfo OpCode]

public section

/-- Whether this operation acts like a function. -/
def OperationPtr.isFunctionLike (op : OperationPtr) (ctx : IRContext OpCode)
    (hop : op.InBounds ctx := by grind) : Bool :=
  (HasOpInfo.functionInterface? (op.getOpType ctx hop)).isSome

/-- A certified function-like operation. -/
structure FunctionOp (ctx : IRContext OpCode) (op : OperationPtr) extends SymbolOp ctx op where
  functionInterface : FunctionOpInterface (propertiesOf (op.getOpType ctx inBounds))
  functionInterface?_eq :
    HasOpInfo.functionInterface? (op.getOpType ctx inBounds) = some functionInterface
  symbolInterface := (HasOpInfo.symbolInterface? (op.getOpType ctx inBounds)).get
    (HasOpInfo.functionInterface_requires_symbol functionInterface?_eq)
  symbolInterface?_eq := by simp
  getSymName_isSome :=
    HasOpInfo.functionInterface_getSymName_isSome functionInterface?_eq symbolInterface?_eq

namespace FunctionOp

/-- The certified function view, if this opcode implements the interface. -/
@[inline]
def of? (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (FunctionOp ctx op) :=
  match h : HasOpInfo.functionInterface? (op.getOpType ctx hop) with
  | some functionInterface => some { inBounds := hop, functionInterface, functionInterface?_eq := h }
  | none => none

@[inline]
def of (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind)
    (h : op.isFunctionLike ctx hop := by grind) : FunctionOp ctx op :=
  (of? op ctx hop).get (by grind [of?, OperationPtr.isFunctionLike])

variable {ctx : IRContext OpCode} {op : OperationPtr}

/-- The declared function type. -/
def getFunctionType (funcOp : FunctionOp ctx op) : FunctionType :=
  let opType := op.getOpType ctx funcOp.inBounds
  funcOp.functionInterface.getFunctionType (op.getProperties ctx opType funcOp.inBounds)

/-- The body region, when present. -/
def getFunctionBody (funcOp : FunctionOp ctx op)
    (opInBounds : op.InBounds ctx := funcOp.inBounds)
    (hasRegion : 0 < op.getNumRegions ctx opInBounds := by grind) : RegionPtr :=
  op.getRegion ctx 0 opInBounds hasRegion

@[grind .]
theorem getFunctionBody_inBounds (funcOp : FunctionOp ctx op)
    (hctx : ctx.FieldsInBounds) (hop : op.InBounds ctx)
    (hregions : 0 < op.getNumRegions ctx hop) :
    (funcOp.getFunctionBody hop hregions).InBounds ctx := by
  grind [getFunctionBody]

/-- The first block in the body region, or `none` for an absent/empty body. -/
def getEntryBlock? (funcOp : FunctionOp ctx op) (hctx : ctx.FieldsInBounds := by grind) :
    Option BlockPtr :=
  if hregions : op.getNumRegions ctx funcOp.inBounds = 0 then none else
    let body := funcOp.getFunctionBody funcOp.inBounds (by omega)
    body.getFirstBlock ctx (by grind [getFunctionBody])

@[grind .]
theorem getEntryBlock?_inBounds (funcOp : FunctionOp ctx op)
    (hctx : ctx.FieldsInBounds) (hop : op.InBounds ctx)
    (hentry : funcOp.getEntryBlock? hctx = some block) : block.InBounds ctx := by
  unfold getEntryBlock? at hentry
  split at hentry <;> grind

/-- A discovered entry block certifies that the body's region exists. -/
@[grind →]
theorem getEntryBlock?_numRegions (funcOp : FunctionOp ctx op) (hop : op.InBounds ctx)
    (hctx : ctx.FieldsInBounds) (hentry : funcOp.getEntryBlock? hctx = some block) :
    0 < op.getNumRegions ctx hop := by
  unfold getEntryBlock? at hentry
  split at hentry <;> grind

/-- Whether the body is absent or empty. -/
def isExternal (funcOp : FunctionOp ctx op) (hctx : ctx.FieldsInBounds := by grind) : Bool :=
  (funcOp.getEntryBlock? hctx).isNone

/-- Update the declared function type without changing allocation. -/
def setFunctionType (wfCtx : WfIRContext OpCode) (funcOp : FunctionOp wfCtx.raw op)
    (inputs outputs : Array Attribute)
    (opInBounds : op.InBounds wfCtx.raw := funcOp.inBounds) : WfIRContext OpCode :=
  let opType := op.getOpType wfCtx.raw opInBounds
  let props := op.getProperties wfCtx.raw opType opInBounds
  let newProps := funcOp.functionInterface.setFunctionType props { inputs, outputs }
  WfRewriter.setProperties wfCtx op opType newProps opInBounds

@[simp, grind =]
theorem setFunctionType_inBounds_iff (wfCtx : WfIRContext OpCode)
    (funcOp : FunctionOp wfCtx.raw op) (inputs outputs : Array Attribute)
    (hop : op.InBounds wfCtx.raw) (ptr : GenericPtr) :
    ptr.InBounds (setFunctionType wfCtx funcOp inputs outputs hop).raw ↔
      ptr.InBounds wfCtx.raw := by
  simp only [setFunctionType, WfRewriter.setProperties_inBounds_iff]

/-- The number of declared function arguments. -/
def getNumArguments (funcOp : FunctionOp ctx op) : Nat := funcOp.getFunctionType.inputs.size

/-- The declared argument types. -/
def getArgumentTypes (funcOp : FunctionOp ctx op) : Array Attribute := funcOp.getFunctionType.inputs

@[simp, grind =]
theorem getArgumentTypes_size (funcOp : FunctionOp ctx op) :
    funcOp.getArgumentTypes.size = funcOp.getNumArguments := by
  grind [getArgumentTypes, getNumArguments]

/-- The number of declared function results. -/
def getNumResults (funcOp : FunctionOp ctx op) : Nat := funcOp.getFunctionType.outputs.size

/-- The declared result types. -/
def getResultTypes (funcOp : FunctionOp ctx op) : Array Attribute := funcOp.getFunctionType.outputs

/-- Check that the entry arguments agree with the declared signature. -/
def verifyBody (funcOp : FunctionOp ctx op) (hctx : ctx.FieldsInBounds := by grind) :
    Except String Unit := do
  rlet some entry := funcOp.getEntryBlock? hctx | return
  have hentry : entry.InBounds ctx :=
    funcOp.getEntryBlock?_inBounds hctx funcOp.inBounds (by assumption)
  let inputs := funcOp.getArgumentTypes
  rlet true := decide (entry.getNumArguments ctx hentry = inputs.size)
    | throw s!"entry block must have {inputs.size} arguments to match function signature"
  have hsize : entry.getNumArguments ctx hentry = inputs.size := by grind
  for h : i in [0:inputs.size] do
    have hi : i < inputs.size := h.2.1
    have harg : (entry.getArgument i : ValuePtr).InBounds ctx := by
      have ha := entry.getArgument_inBounds hentry i (by omega)
      simpa using ha
    let argType := ((entry.getArgument i : ValuePtr).getType ctx harg).val
    if argType ≠ inputs[i] then
      throw s!"type of entry block argument #{i}({argType}) must match the type of the \
        corresponding argument in function signature({inputs[i]})"

/-- Check the invariants shared by function-like operations. -/
def verifyTrait (funcOp : FunctionOp ctx op) (hctx : ctx.FieldsInBounds := by grind) :
    Except String Unit := funcOp.verifyBody hctx

end FunctionOp

end

end Veir
