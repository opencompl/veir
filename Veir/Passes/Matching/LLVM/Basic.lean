module

public import Veir.Passes.Matching.Basic
public import Veir.Dialects.LLVM.OpInfo
public import Veir.IR.Fields

public section

/-! This file contains helper functions to match operations when defining a rewrite. -/

namespace Veir

variable {OpCode : Type} [HasOpInfo OpCode] [HasDialect OpCode Llvm]

def matchSubi (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (ValuePtr × ValuePtr × propertiesOf Llvm.sub) := do
  rlet! (op, properties) ← matchOp op ctx (Llvm.sub) 2
  return (op[0]'(by grind), op[1]'(by grind), properties)

def matchMuli (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (ValuePtr × ValuePtr × propertiesOf Llvm.mul) := do
  rlet! (op, properties) ← matchOp op ctx (Llvm.mul) 2
  return (op[0]'(by grind), op[1]'(by grind), properties)

def matchAndi (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (ValuePtr × ValuePtr) := do
  rlet! (op, _) ← matchOp op ctx (Llvm.and) 2
  return (op[0]'(by grind), op[1]'(by grind))

def matchOri (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (ValuePtr × ValuePtr × propertiesOf Llvm.or) := do
  rlet! (op, properties) ← matchOp op ctx (Llvm.or) 2
  return (op[0]'(by grind), op[1]'(by grind), properties)

def matchXori (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (ValuePtr × ValuePtr) := do
  rlet! (op, _) ← matchOp op ctx (Llvm.xor) 2
  return (op[0]'(by grind), op[1]'(by grind))

/-- Match the raw integer attribute; use `matchConstantIntVal` for the result's value. -/
def matchConstantIntOp (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option IntegerAttr := do
  rlet some Llvm.mlir__constant := toDialect? Llvm (op.getOpType ctx) | none
  let properties := op.getProperties ctx Llvm.mlir__constant
  let .integer intAttr := properties.value | none
  return intAttr

/-- Read the constant's bit pattern as a signed integer (so `i1` true is -1). -/
def matchConstantIntVal (val : ValuePtr) (ctx : IRContext OpCode) (hval : val.InBounds ctx := by grind) :
    Option Int := do
  rlet .opResult opResultPtr := val | none
  let op := opResultPtr.op
  let attr ← matchConstantIntOp op ctx
  let .integerType type := (val.getType ctx).val | none
  return (BitVec.ofInt type.bitwidth attr.value).toInt

/-- Recognize the one bit pattern, including i1 true whose signed value is -1. -/
def isConstantOne (val : ValuePtr) (ctx : IRContext OpCode) (hval : val.InBounds ctx := by grind) : Bool :=
  match matchConstantIntVal val ctx, (val.getType ctx).val with
  | some value, .integerType type =>
    (BitVec.ofInt type.bitwidth value).toNat == 1
  | _, _ => false

def matchSmax (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (ValuePtr × ValuePtr) := do
  rlet! (op, _) ← matchOp op ctx (Llvm.intr__smax) 2
  return (op[0]'(by grind), op[1]'(by grind))

def matchSmin (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (ValuePtr × ValuePtr) := do
  rlet! (op, _) ← matchOp op ctx (Llvm.intr__smin) 2
  return (op[0]'(by grind), op[1]'(by grind))

def matchUmax (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) : Option (ValuePtr × ValuePtr) := do
  rlet! (op, _) ← matchOp op ctx (Llvm.intr__umax) 2
  return (op[0]'(by grind), op[1]'(by grind))

def matchUmin (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) : Option (ValuePtr × ValuePtr) := do
  rlet! (op, _) ← matchOp op ctx (Llvm.intr__umin) 2
  return (op[0]'(by grind), op[1]'(by grind))

/-- Keep the operand certificate while looking through the xor's second operand. -/
def matchNotOp (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx)
    (hctx : ctx.FieldsInBounds) : Option {value : ValuePtr // value.InBounds ctx} := do
  rlet! (lhs, rhs) ← matchXori op ctx hop
  have hlhs : lhs.InBounds ctx := by grind [matchXori, Option.bind_eq_some_iff]
  have hrhs : rhs.InBounds ctx := by grind [matchXori, Option.bind_eq_some_iff]
  let cst ← matchConstantIntVal rhs ctx hrhs
  guard (cst = -1)
  return ⟨lhs, hlhs⟩

/-- Match `xor X, -1` (the canonical "not X"), returning `X`. -/
def matchNot (val : ValuePtr) (ctx : IRContext OpCode) (hval : val.InBounds ctx := by grind)
    (hctx : ctx.FieldsInBounds := by grind) : Option ValuePtr := do
  rlet .opResult opResultPtr := val | none
  let result ← matchNotOp opResultPtr.op ctx (by grind) hctx
  return result.val

def matchMul (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
Option (ValuePtr × ValuePtr × propertiesOf Llvm.mul) := do
  rlet! (op, properties) ← matchOp op ctx (Llvm.mul) 2
  return (op[0]'(by grind), op[1]'(by grind), properties)

def matchUrem (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (ValuePtr × ValuePtr × propertiesOf Llvm.urem) := do
  rlet! (op, properties) ← matchOp op ctx (Llvm.urem) 2
  return (op[0]'(by grind), op[1]'(by grind), properties)

def matchSext (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (ValuePtr × propertiesOf Llvm.sext) := do
  rlet! (op, properties) ← matchOp op ctx (Llvm.sext) 1
  return (op[0]'(by grind), properties)

def matchBitreverse (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) : Option ValuePtr := do
  rlet! (op, _) ← matchOp op ctx (Llvm.intr__bitreverse) 1
  return op[0]'(by grind)

/-- Match a `llvm.getelementptr` with any number of indices, returning its base
  pointer and its dynamic index operands, in order. -/
def matchGetelementptrIndices (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) :
    Option (ValuePtr × Array ValuePtr × propertiesOf Llvm.getelementptr) := do
  rlet true := decide (op.getOpType ctx hop = Llvm.getelementptr) | none
  guard (op.getNumResults ctx hop = 1)
  let operands := op.getOperands ctx
  let ptr ← operands[0]?
  return (ptr, operands.extract 1, op.getProperties ctx Llvm.getelementptr)