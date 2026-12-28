module

public import Veir.IR.OpInfo
public import Veir.Verifier.Basic
meta import Veir.Meta.OpCode

namespace Veir

public section

@[opcodes]
inductive SCF where
  | «for»
  | yield
deriving Inhabited, Repr, Hashable, DecidableEq

@[expose, implicit_reducible, properties_of]
def SCF.propertiesOf (_ : SCF) : Type :=
  Unit

#generate_dialect SCF

def SCF.fromAttrDict (op : SCF) (attrs : Std.HashMap ByteArray Attribute) :
    Except String (SCF.propertiesOf op) :=
  expectNoProperties (String.fromUTF8! (SCF.name op)) attrs

def SCF.toAttrDict (op : SCF) (_ : SCF.propertiesOf op) :
    Std.HashMap ByteArray Attribute := {}

instance : IsOpCode SCF where
  fromName := SCF.fromName
  name := SCF.name
  propertiesOf := SCF.propertiesOf
  fromAttrDict := SCF.fromAttrDict
  toAttrDict := SCF.toAttrDict

def SCF.verifyLocalInvariants {OpInfo : Type} [IsOpCode OpInfo] [HasDialect OpInfo SCF]
    (code : SCF) (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let raw := ctx.raw
  match code with
  | .«for» =>
    let operands := op.getOperands! raw
    unless operands.size ≥ 3 do
      throw "scf.for requires a lower bound, upper bound and step"
    let carriedCount := operands.size - 3
    op.verifyNonOperandCounts ctx opIn carriedCount 1 0
    let boundType := (operands[0]!.getType! raw).val
    match boundType with
    | .indexType _ | .integerType ⟨_, .signless⟩ => pure ()
    | _ => throw "scf.for bounds and step must have index or signless integer type"
    for i in [1:3] do
      unless (operands[i]!.getType! raw).val == boundType do
        throw "scf.for bounds and step must have the same type"
    let block ← (op.getRegion! raw 0).getSingleBlock ctx "scf.for requires exactly one body block"
    let args := block.getArgumentTypes! raw
    unless args.size == carriedCount + 1 && args[0]!.val == boundType do
      throw "scf.for body must take an induction variable and one argument per iter operand"
    let some terminator := block.getLastOp! raw | throw "scf.for body must end in scf.yield"
    let yieldCode := (ofDialect OpInfo SCF.yield)
    unless terminator.getOpType! raw == yieldCode do
      throw "scf.for body must end in scf.yield"
    let yielded := terminator.getOperands! raw
    unless yielded.size == carriedCount do
      throw "scf.yield must yield one value per scf.for iter operand"
    for i in [:carriedCount] do
      let type := (operands[i + 3]!.getType! raw).val
      unless args[i + 1]!.val == type &&
          ((op.getResult i).getType! raw).val == type &&
          (yielded[i]!.getType! raw).val == type do
        throw "scf.for iter operand, block argument, yielded value and result types must match"
  | .yield =>
    op.verifyTerminatorCounts ctx opIn 0
    let some parent := op.getParentOp! raw | throw "scf.yield must be inside scf.for"
    unless parent.getOpType! raw == ofDialect OpInfo SCF.«for» do
      throw "scf.yield must be inside scf.for"

instance : HasOpInfo SCF where
  verifyLocalInvariants := SCF.verifyLocalInvariants
  hasSSADominance := fun _ _ => true
  isTerminator := fun op => op == .yield

end
end Veir
