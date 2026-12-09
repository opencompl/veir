module

public import Veir.IR.Simp
public import Veir.IR.OpInfo
public import Veir.Verifier.Basic
public import Veir.Dialects.RISCV_Stack.Properties
public import Veir.Dialects.RISCV.OpInfo
import Veir.Dialects.Builtin.Properties
meta import Veir.Meta.OpCode
public import Veir.Interpreter.RuntimeValue.Basic
public import Veir.Interpreter.Interp
import Veir.Data.Casting

namespace Veir

public section

@[opcodes]
inductive Riscv_Stack where
| alloca
/-- The address of the first variadic argument of the enclosing variadic function: the start
  of its varargs save area, or of its variadic stack arguments if every argument register
  holds a fixed argument (see the psABI's `va_start`). The MIR printer lays out the area. -/
| vararg_area
deriving Inhabited, Repr, Hashable, DecidableEq

@[expose, implicit_reducible, properties_of]
def Riscv_Stack.propertiesOf (op : Riscv_Stack) : Type :=
match op with
| .alloca => RISCVStackAllocaProperties
| .vararg_area => Unit

def Riscv_Stack.fromAttrDict
    (op : Riscv_Stack) (attrDict : Std.HashMap ByteArray Attribute) :
    Except String (Riscv_Stack.propertiesOf op) := by
  cases op
  case alloca => exact RISCVStackAllocaProperties.fromAttrDict attrDict
  case vararg_area => exact expectNoProperties "riscv_stack.vararg_area" attrDict

def Riscv_Stack.toAttrDict
    (op : Riscv_Stack) (props : Riscv_Stack.propertiesOf op) :
    Std.HashMap ByteArray Attribute :=
  match op with
  | .alloca => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 2
    dict := dict.insert "size".toUTF8 (i64Attr props.size)
    dict.insert "alignment".toUTF8 (i64Attr props.alignment)
  | .vararg_area => {}

@[get_effects]
def Riscv_Stack.getEffects
    (op : Riscv_Stack) (_props : Riscv_Stack.propertiesOf op) : MemoryEffects :=
  match op with
  | .alloca => .allocate
  | .vararg_area => .none

def Riscv_Stack.isConstantLike (_op : Riscv_Stack) : Bool :=
  false

def Riscv_Stack.hasSSADominance (_op : Riscv_Stack) (_index : Nat) : Bool :=
  true

#generate_dialect Riscv_Stack

instance : IsOpCode Riscv_Stack where
  fromName := Riscv_Stack.fromName
  name := Riscv_Stack.name
  propertiesOf := Riscv_Stack.propertiesOf
  fromAttrDict := Riscv_Stack.fromAttrDict
  toAttrDict := Riscv_Stack.toAttrDict

/--
Verify the local invariants of a `riscv_stack` operation in any operation-info
type containing the `riscv_stack` dialect.
-/
def Riscv_Stack.verifyLocalInvariants {OpInfo : Type} [IsOpCode OpInfo]
    [HasDialect OpInfo Riscv_Stack] (opType : Riscv_Stack) (op : OperationPtr)
    (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  match opType with
  | .alloca => do
    op.verifyPlainOpCounts ctx opIn 0 1
    op.verifyRISCVRegisterTypes ctx opIn
    let properties := op.getProperties! ctx.raw Riscv_Stack.alloca
    if properties.size.toInt < 0 then
      throw "size must be nonnegative"
    if properties.alignment.toInt ≤ 0 then
      throw "alignment must be a positive power of two"
    let alignment := properties.alignment
    if alignment &&& (alignment - 1) ≠ 0 then
      throw "alignment must be a positive power of two"
    pure ()
  | .vararg_area => do
    op.verifyPlainOpCounts ctx opIn 0 1
    op.verifyRISCVRegisterTypes ctx opIn

def Riscv_Stack.interpretOp' (opType : Veir.Riscv_Stack) (properties : propertiesOf opType)
    (_resultTypes : Array TypeAttr) (_operands : Array RuntimeValue) (_blockOperands : Array BlockPtr)
    (mem : MemoryState)
    : Interp ((Array RuntimeValue) × MemoryState × Option ControlFlowAction) :=
  match opType with
  | .alloca => do
    let (mem, addr) ← mem.alloc properties.size.toNat.toUInt64
    return (#[.reg (LLVM.Int.toReg (Data.LLVM.Ptr.toInt (.val addr)))], mem, none)
  -- The interpreter does not model variadic arguments.
  | .vararg_area => Interp.fail none

instance : HasOpInfo Riscv_Stack where
  verifyLocalInvariants := Riscv_Stack.verifyLocalInvariants
  getEffects := Riscv_Stack.getEffects
  isConstantLike := Riscv_Stack.isConstantLike
  hasSSADominance := Riscv_Stack.hasSSADominance

end

end Veir
