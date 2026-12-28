module

public import Veir.IR.Simp
public import Veir.IR.OpInfo
public import Veir.Interfaces.ControlFlowInterfaces
public import Veir.Verifier.Basic
public import Veir.Dialects.Cf.Properties
public import Veir.Interpreter.RuntimeValue.Basic
public import Veir.Interpreter.Interp
meta import Veir.Meta.OpCode

namespace Veir

public section

@[opcodes]
inductive Cf where
| br
| cond_br
deriving Inhabited, Repr, Hashable, DecidableEq

@[expose, implicit_reducible, single_eq, properties_of]
def Cf.propertiesOf (op : Cf) : Type :=
match op with
| .cond_br => CondBrProperties
| _ => Unit

def Cf.fromAttrDict
    (op : Cf) (attrDict : Std.HashMap ByteArray Attribute) :
    Except String (Cf.propertiesOf op) := by
  cases op
  case cond_br => exact CondBrProperties.fromAttrDict attrDict
  all_goals exact .ok ()

@[single_eq]
def Cf.toAttrDict
    (op : Cf) (props : Cf.propertiesOf op) :
    Std.HashMap ByteArray Attribute :=
  match op with
  | .cond_br => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 2
    if props.branch_weights.values.size ≠ 0 then
      dict := dict.insert "branch_weights".toUTF8 (.denseArrayAttr props.branch_weights)
    dict.insert "operandSegmentSizes".toUTF8
      (Attribute.denseArrayAttr props.operandSegmentSizes)
  | _ => Std.HashMap.emptyWithCapacity 0

@[get_effects]
def Cf.getEffects
    (_op : Cf) (_props : Cf.propertiesOf _op) : MemoryEffects :=
  .none

def Cf.isConstantLike (_op : Cf) : Bool :=
  false

def Cf.hasSSADominance (_op : Cf) (_index : Nat) : Bool :=
  true

/-- Every `cf` operation is a branch, and so terminates its block. -/
@[is_terminator]
def Cf.isTerminator (_op : Cf) : Bool :=
  true

#generate_dialect Cf

instance : IsOpCode Cf where
  fromName := Cf.fromName
  name := Cf.name
  propertiesOf := Cf.propertiesOf
  fromAttrDict := Cf.fromAttrDict
  toAttrDict := Cf.toAttrDict

@[single_eq]
def Cf.unconditionalBranch? (op : Cf) (_props : Cf.propertiesOf op) : Option (OpKind Cf) :=
  match op with
  | .br | .cond_br => some ⟨.br, ()⟩

@[single_eq]
def Cf.branchOpInterface? (op : Cf) : Option (BranchOpInterface (Cf.propertiesOf op)) :=
  match op with
  | .br =>
    some {
      getSuccessorOperandsImpl? := fun _ operands successorIndex => do
        guard (successorIndex = 0)
        some { forwardedOperands := operands }
      setSuccessorOperandsImpl? := fun props _ successorIndex forwarded => do
        guard (successorIndex = 0)
        some (props, forwarded)
      getSuccessorIndexForOperandsImpl? := fun _ _ => some 0
    }
  | .cond_br =>
    some {
      getSuccessorOperandsImpl? := fun props operands successorIndex =>
        BranchOpInterface.getSegmentedSuccessorOperands?
          1 props.operandSegmentSizes.values operands successorIndex
      setSuccessorOperandsImpl? := fun props operands successorIndex forwarded => do
        guard (successorIndex < 2)
        let (sizes, operands) ← BranchOpInterface.setSegmentedSuccessorOperands?
          1 props.operandSegmentSizes.values operands successorIndex forwarded
        some ({ props with operandSegmentSizes := { props.operandSegmentSizes with values := sizes } }, operands)
      getSuccessorIndexForOperandsImpl? := fun _ operands => do
        let some (.int _ (.val condition)) ← operands[0]? | none
        some (BranchOpInterface.getConditionalSuccessorIndex (condition ≠ 0))
    }

/--
Verify the local invariants of a `cf` operation in any operation-info type
containing the `cf` dialect.
-/
@[single_eq]
def Cf.verifyLocalInvariants {OpInfo : Type} [IsOpCode OpInfo] [HasDialect OpInfo Cf]
    (opType : Cf) (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  match opType with
  | .br =>
    op.verifyUnconditionalBranch ctx opIn
  | .cond_br =>
    op.verifyTerminatorCounts ctx opIn 2
    let props : Cf.propertiesOf .cond_br :=
      HasDialect.toDialectProperties (OpInfo := OpInfo) Cf.cond_br
        (op.getProperties! ctx.raw (ofDialect OpInfo Cf.cond_br))
    if props.branch_weights.values.size ≠ 2 && props.branch_weights.values.size ≠ 0 then
      throw "Expected 0 or 2 branch weights"
    op.verifyCondBranchOperandSegmentSizes ctx opIn props.operandSegmentSizes 1

@[single_eq]
def Cf.interpretOp' (opType : Veir.Cf) (properties : propertiesOf opType)
    (_resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (blockOperands : Array BlockPtr)
    : Interp ((Array RuntimeValue) × Option ControlFlowAction) :=
  match opType with
  | .br => do
    let [dest] := blockOperands.toList | none
    return (#[], some (.branch operands dest))
  | .cond_br => do
    let [destTrue, destFalse] := blockOperands.toList | none
    let some condVal := operands[0]? | none
    let some (trueSizeInt : Int) := properties.operandSegmentSizes.values[1]? | none
    let trueSize := trueSizeInt.toNat
    match condVal with
    | .int 1 (.val cond) =>
      if cond = 1#1 then
        return (#[], some (.branch (operands.extract 1 (trueSize + 1)) destTrue))
      else
        return (#[], some (.branch (operands.extract (trueSize + 1) operands.size) destFalse))
    | .int 1 .poison => Interp.ub none
    | _ => none

instance : HasOpInfo Cf where
  verifyLocalInvariants := Cf.verifyLocalInvariants
  getEffects := Cf.getEffects
  isConstantLike := Cf.isConstantLike
  branchOpInterface? := Cf.branchOpInterface?
  unconditionalBranch? := Cf.unconditionalBranch?
  hasSSADominance := Cf.hasSSADominance
  isTerminator := Cf.isTerminator

end

end Veir
