module

public import Veir.Passes.Matching.Basic
public import Veir.Dialects.LLVM.OpInfo

public section

/-! This file contains helper functions to match operations when defining a rewrite. -/

namespace Veir

variable {OpCode : Type} [HasOpInfo OpCode] [HasDialect OpCode Llvm]

def matchSubi (op : OperationPtr) (ctx : IRContext OpCode) :
    Option (ValuePtr × ValuePtr × propertiesOf Llvm.sub) := do
  let (op, properties) ← matchOp op ctx (Llvm.sub) 2
  return (op[0]!, op[1]!, properties)

def matchMuli (op : OperationPtr) (ctx : IRContext OpCode) :
    Option (ValuePtr × ValuePtr × propertiesOf Llvm.mul) := do
  let (op, properties) ← matchOp op ctx (Llvm.mul) 2
  return (op[0]!, op[1]!, properties)

def matchAndi (op : OperationPtr) (ctx : IRContext OpCode) :
    Option (ValuePtr × ValuePtr) := do
  let (op, _) ← matchOp op ctx (Llvm.and) 2
  return (op[0]!, op[1]!)

def matchOri (op : OperationPtr) (ctx : IRContext OpCode) :
    Option (ValuePtr × ValuePtr × propertiesOf Llvm.or) := do
  let (op, properties) ← matchOp op ctx (Llvm.or) 2
  return (op[0]!, op[1]!, properties)

def matchXori (op : OperationPtr) (ctx : IRContext OpCode) :
    Option (ValuePtr × ValuePtr) := do
  let (op, _) ← matchOp op ctx (Llvm.xor) 2
  return (op[0]!, op[1]!)

/-- Match the raw integer attribute; use `matchConstantIntVal` for the result's value. -/
def matchConstantIntOp (op : OperationPtr) (ctx : IRContext OpCode) :
    Option IntegerAttr := do
  let Llvm.mlir__constant := toDialect? Llvm (op.getOpType! ctx) | none
  let properties := op.getProperties! ctx Llvm.mlir__constant
  let .integer intAttr := properties.value | none
  return intAttr

/-- Read the constant's bit pattern as a signed integer (so `i1` true is -1). -/
def matchConstantIntVal (val : ValuePtr) (ctx : IRContext OpCode) :
    Option Int := do
  let .opResult opResultPtr := val | none
  let op := opResultPtr.op
  let attr ← matchConstantIntOp op ctx
  let .integerType type := (val.getType! ctx).val | none
  return (BitVec.ofInt type.bitwidth attr.value).toInt

/-- Recognize the one bit pattern, including i1 true whose signed value is -1. -/
def isConstantOne (val : ValuePtr) (ctx : IRContext OpCode) : Bool :=
  match matchConstantIntVal val ctx, (val.getType! ctx).val with
  | some value, .integerType type =>
    (BitVec.ofInt type.bitwidth value).toNat == 1
  | _, _ => false

def matchSmax (op : OperationPtr) (ctx : IRContext OpCode) :
    Option (ValuePtr × ValuePtr) := do
  let (op, _) ← matchOp op ctx (Llvm.intr__smax) 2
  return (op[0]!, op[1]!)

def matchSmin (op : OperationPtr) (ctx : IRContext OpCode) :
    Option (ValuePtr × ValuePtr) := do
  let (op, _) ← matchOp op ctx (Llvm.intr__smin) 2
  return (op[0]!, op[1]!)

def matchUmax (op : OperationPtr) (ctx : IRContext OpCode) : Option (ValuePtr × ValuePtr) := do
  let (op, _) ← matchOp op ctx (Llvm.intr__umax) 2
  return (op[0]!, op[1]!)

def matchUmin (op : OperationPtr) (ctx : IRContext OpCode) : Option (ValuePtr × ValuePtr) := do
  let (op, _) ← matchOp op ctx (Llvm.intr__umin) 2
  return (op[0]!, op[1]!)

/-- Match `xor X, -1` (the canonical "not X"), returning `X`. -/
def matchNot (val : ValuePtr) (ctx : IRContext OpCode) : Option ValuePtr := do
  let .opResult opResultPtr := val | none
  let op := opResultPtr.op
  let (lhs, rhs) ← matchXori op ctx
  let cst ← matchConstantIntVal rhs ctx
  guard (cst = -1)
  return lhs

def matchMul (op : OperationPtr) (ctx : IRContext OpCode) :
Option (ValuePtr × ValuePtr × propertiesOf Llvm.mul) := do
  let (op, properties) ← matchOp op ctx (Llvm.mul) 2
  return (op[0]!, op[1]!, properties)

def matchUrem (op : OperationPtr) (ctx : IRContext OpCode) :
    Option (ValuePtr × ValuePtr × propertiesOf Llvm.urem) := do
  let (op, properties) ← matchOp op ctx (Llvm.urem) 2
  return (op[0]!, op[1]!, properties)

def matchSext (op : OperationPtr) (ctx : IRContext OpCode) :
    Option (ValuePtr × propertiesOf Llvm.sext) := do
  let (op, properties) ← matchOp op ctx (Llvm.sext) 1
  return (op[0]!, properties)

def matchBitreverse (op : OperationPtr) (ctx : IRContext OpCode) : Option ValuePtr := do
  let (op, _) ← matchOp op ctx (Llvm.intr__bitreverse) 1
  return op[0]!

/-- Match a `llvm.getelementptr` with any number of indices, returning its base
  pointer and its dynamic index operands, in order. -/
def matchGetelementptrIndices (op : OperationPtr) (ctx : IRContext OpCode) :
    Option (ValuePtr × Array ValuePtr × propertiesOf Llvm.getelementptr) := do
  guard (op.getOpType! ctx = Llvm.getelementptr)
  let operands := op.getOperands! ctx
  return (operands[0]!, operands.extract 1, op.getProperties! ctx Llvm.getelementptr)