import Veir.GlobalOpInfo
import Veir.Interfaces.SideEffectInterfaces
import Veir.Rewriter.WfRewriter

open Veir

private def volatileLoadProperties : LoadProperties :=
  { (default : LoadProperties) with volatile_ := true }

private def volatileStoreProperties : StoreProperties :=
  { (default : StoreProperties) with volatile_ := true }

private def volatileMemProperties : RISCVMemProperties :=
  { (default : RISCVMemProperties) with volatile_ := true }

#guard OpCode.getEffects (.llvm .load) (default : LoadProperties) == .read
#guard OpCode.getEffects (.llvm .load) volatileLoadProperties == .readWrite

#guard OpCode.getEffects (.llvm .store) (default : StoreProperties) == .write
#guard OpCode.getEffects (.llvm .store) volatileStoreProperties == .readWrite

#guard OpCode.getEffects (.llvm .alloca) (default : AllocaProperties) == .allocate

#guard OpCode.getEffects (.llvm .insertelement) (default : Unit) == .none
#guard OpCode.getEffects (.llvm .insertvalue) (default : LLVMPositionProperties) == .none
#guard OpCode.getEffects (.llvm .extractvalue) (default : LLVMPositionProperties) == .none

#guard OpCode.getEffects (.arith .addi) (default : ArithIntegerOverflowFlagsProperties) == .none

/- RISC-V models volatility the same way, on its own load and store opcodes. -/

#guard OpCode.getEffects (.riscv .lw) (default : RISCVMemProperties) == .read
#guard OpCode.getEffects (.riscv .lw) volatileMemProperties == .readWrite

#guard OpCode.getEffects (.riscv .sw) (default : RISCVMemProperties) == .write
#guard OpCode.getEffects (.riscv .sw) volatileMemProperties == .readWrite

#guard OpCode.getEffects (.riscv .add) (default : Unit) == .none

#guard OpCode.getEffects (.riscv_stack .alloca)
  (default : RISCVStackAllocaProperties) == .allocate

/-
  A CIRCT memory models its effects on the declaration and its ports rather than on a pointer:
  `seq.firmem` allocates the storage, and each port has the effect its name says. A register is
  not memory at all, so `seq.firreg` has none.
-/

#guard OpCode.getEffects (.seq .firmem) (default : SeqFirMemProperties) == .allocate
#guard OpCode.getEffects (.seq .firmem__read_port) (default : Unit) == .read
#guard OpCode.getEffects (.seq .firmem__write_port)
  (default : SeqFirMemPortProperties) == .write
#guard OpCode.getEffects (.seq .firmem__read_write_port)
  (default : SeqFirMemPortProperties) == .readWrite
#guard OpCode.getEffects (.seq .firreg) (default : SeqFirRegProperties) == .none

/-
  A call is conservative in both directions: we have no interprocedural effect
  analysis, so the callee may do anything. Upstream reaches the same answer by
  a different route, as `func.call` implements no memory effect interface at
  all and so has unknown effects.
-/

#guard OpCode.getEffects (.func .call) (default : FuncCallProperties) == .unknown

/- Operations carrying regions conservatively have every modeled memory effect. -/

/-- A `builtin.module` op, which always carries a single region. -/
private def moduleWithRegion : Option ((ctx : IRContext OpCode) × {op : OperationPtr // op.InBounds ctx}) := do
  rlet some (ctx, op) := WfIRContext.create OpCode | none
  return ⟨ctx.raw, op, by grind⟩

#guard moduleWithRegion.map (fun ⟨ctx, op⟩ => op.val.getEffects ctx op.property) == some .unknown
#guard moduleWithRegion.map (fun ⟨ctx, op⟩ => op.val.isMemoryIndependent ctx op.property) == some false

/- Executable memory independence is derived from the complete memory-effect summary. -/

private def opWithType {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpCode Dialect]
    (opType : Dialect) (properties : propertiesOf opType) :
    Option ((ctx : IRContext OpCode) × {op : OperationPtr // op.InBounds ctx}) := do
  rlet some (ctx, op) :=
    WfRewriter.createOp (default : WfIRContext OpCode) opType #[] #[] #[] #[] properties none | none
  return ⟨ctx.raw, op, by grind⟩

private def independent {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpCode Dialect]
    (opType : Dialect) (properties : propertiesOf opType) : Option Bool :=
  (opWithType opType properties).map fun ⟨ctx, op⟩ => op.val.isMemoryIndependent ctx op.property

#guard independent Arith.addi default == some true
#guard independent Llvm.load default == some false
#guard independent Llvm.store default == some false
#guard independent Llvm.alloca default == some false
