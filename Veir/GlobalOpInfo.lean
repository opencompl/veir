module

import Veir.Meta.OpCode

public import Veir.IR.Basic
public import Veir.OpCode
public import Veir.Printer.CustomPrinting
public import Veir.Dialects.Func.Printing

namespace Veir

public section

/--
  A type family that maps an operation code to the type of its properties.
  For operations that do not have any properties, the type is `Unit`.
-/
@[expose, implicit_reducible, properties_of]
def _propertiesOf (opCode : OpCode) : Type :=
match opCode with
| .arith op => Arith.propertiesOf op
| .llvm op => Llvm.propertiesOf op
| .riscv op => Riscv.propertiesOf op
| .riscv_cf op => Riscv_Cf.propertiesOf op
| .riscv_stack op => Riscv_Stack.propertiesOf op
| .rv64 op => Rv64.propertiesOf op
| .riscv_regalloc op => Riscv_RegAlloc.propertiesOf op
| .mod_arith op => Mod_Arith.propertiesOf op
| .cf op => Cf.propertiesOf op
| .comb op => Comb.propertiesOf op
| .hw op => HW.propertiesOf op
| .verif op => Verif.propertiesOf op
| .builtin op => Builtin.propertiesOf op
| .func op => Func.propertiesOf op
| .datapath op => Datapath.propertiesOf op
| .pdl op => PDL.propertiesOf op
| .io op => Io.propertiesOf op
| .gmir op => GMIR.propertiesOf op
| .gmir_riscv op => GMIR_RISCV.propertiesOf op
| .test op => Test.propertiesOf op
| .felt op => Felt.propertiesOf op
| .cir op => Cir.propertiesOf op
| .include op => LLZK.Include.propertiesOf op
| .function op => LLZK.Function.propertiesOf op
| .seq op => Seq.propertiesOf op
| .tensor op => Tensor.propertiesOf op
| .smt op => SMT.propertiesOf op

/--
  What are the memory effects of an operation with this opcode and these
  properties?
-/
@[get_effects]
def OpCode.getEffects (opCode : OpCode) (props : _propertiesOf opCode) : MemoryEffects :=
  match opCode, props with
  | .arith op, props => Arith.getEffects op props
  | .llvm op, props => Llvm.getEffects op props
  | .riscv op, props => Riscv.getEffects op props
  | .riscv_cf op, props => Riscv_Cf.getEffects op props
  | .riscv_stack op, props => Riscv_Stack.getEffects op props
  | .rv64 op, props => Rv64.getEffects op props
  | .riscv_regalloc op, props => Riscv_RegAlloc.getEffects op props
  | .mod_arith op, props => Mod_Arith.getEffects op props
  | .cf op, props => Cf.getEffects op props
  | .comb op, props => Comb.getEffects op props
  | .hw op, props => HW.getEffects op props
  | .verif op, props => Verif.getEffects op props
  | .builtin op, props => Builtin.getEffects op props
  | .func op, props => Func.getEffects op props
  | .datapath op, props => Datapath.getEffects op props
  | .pdl op, props => PDL.getEffects op props
  | .io op, props => Io.getEffects op props
  | .gmir op, props => GMIR.getEffects op props
  | .gmir_riscv op, props => GMIR_RISCV.getEffects op props
  | .test op, props => Test.getEffects op props
  | .felt op, props => Felt.getEffects op props
  | .cir op, props => Cir.getEffects op props
  | .include op, props => LLZK.Include.getEffects op props
  | .function op, props => LLZK.Function.getEffects op props
  | .seq op, props => Seq.getEffects op props
  | .tensor op, props => Tensor.getEffects op props
  | .smt op, props => SMT.getEffects op props

/-- Delegate folding to the operation's dialect-local `HasOpInfo` instance. -/
def OpCode.tryFold (opCode : OpCode) (props : _propertiesOf opCode)
    (resultTypes : Array TypeAttr) (constantOperands : Array (Option RuntimeValue)) :
    Option (Array FoldDecision) :=
  match opCode, props with
  | .arith op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .llvm op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .riscv op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .riscv_cf op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .riscv_stack op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .rv64 op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .riscv_regalloc op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .mod_arith op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .cf op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .comb op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .hw op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .verif op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .builtin op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .func op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .datapath op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .pdl op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .io op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .gmir op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .gmir_riscv op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .test op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .felt op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .cir op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .include op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .function op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .seq op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .tensor op, props => HasOpInfo.tryFold op props resultTypes constantOperands
  | .smt op, props => HasOpInfo.tryFold op props resultTypes constantOperands

/--
  Return the kind of the region with the given index inside this operation.
-/
def OpCode.getRegionKind (opCode : OpCode) (index : Nat) : RegionKind :=
  match opCode with
  | .arith op => HasOpInfo.getRegionKind op index
  | .llvm op => HasOpInfo.getRegionKind op index
  | .riscv op => HasOpInfo.getRegionKind op index
  | .riscv_cf op => HasOpInfo.getRegionKind op index
  | .riscv_stack op => HasOpInfo.getRegionKind op index
  | .rv64 op => HasOpInfo.getRegionKind op index
  | .riscv_regalloc op => HasOpInfo.getRegionKind op index
  | .mod_arith op => HasOpInfo.getRegionKind op index
  | .cf op => HasOpInfo.getRegionKind op index
  | .comb op => HasOpInfo.getRegionKind op index
  | .hw op => HasOpInfo.getRegionKind op index
  | .verif op => HasOpInfo.getRegionKind op index
  | .builtin op => HasOpInfo.getRegionKind op index
  | .func op => HasOpInfo.getRegionKind op index
  | .datapath op => HasOpInfo.getRegionKind op index
  | .pdl op => HasOpInfo.getRegionKind op index
  | .io op => HasOpInfo.getRegionKind op index
  | .gmir op => HasOpInfo.getRegionKind op index
  | .gmir_riscv op => HasOpInfo.getRegionKind op index
  | .test op => HasOpInfo.getRegionKind op index
  | .felt op => HasOpInfo.getRegionKind op index
  | .cir op => HasOpInfo.getRegionKind op index
  | .include op => HasOpInfo.getRegionKind op index
  | .function op => HasOpInfo.getRegionKind op index
  | .seq op => HasOpInfo.getRegionKind op index
  | .tensor op => HasOpInfo.getRegionKind op index
  | .smt op => HasOpInfo.getRegionKind op index

/--
  Whether definitions in the indexed region of this opcode must dominate
  their uses.
-/
def OpCode.hasSSADominance (opCode : OpCode) (index : Nat) : Bool :=
  match opCode with
  | .arith op => Arith.hasSSADominance op index
  | .llvm op => Llvm.hasSSADominance op index
  | .riscv op => Riscv.hasSSADominance op index
  | .riscv_cf op => Riscv_Cf.hasSSADominance op index
  | .riscv_stack op => Riscv_Stack.hasSSADominance op index
  | .rv64 op => Rv64.hasSSADominance op index
  | .riscv_regalloc op => Riscv_RegAlloc.hasSSADominance op index
  | .mod_arith op => Mod_Arith.hasSSADominance op index
  | .cf op => Cf.hasSSADominance op index
  | .comb op => Comb.hasSSADominance op index
  | .hw op => HW.hasSSADominance op index
  | .verif op => Verif.hasSSADominance op index
  | .builtin op => Builtin.hasSSADominance op index
  | .func op => Func.hasSSADominance op index
  | .datapath op => Datapath.hasSSADominance op index
  | .pdl op => PDL.hasSSADominance op index
  | .io op => Io.hasSSADominance op index
  | .gmir op => GMIR.hasSSADominance op index
  | .gmir_riscv op => GMIR_RISCV.hasSSADominance op index
  | .test op => Test.hasSSADominance op index
  | .felt op => Felt.hasSSADominance op index
  | .cir op => Cir.hasSSADominance op index
  | .include op => LLZK.Include.hasSSADominance op index
  | .function op => LLZK.Function.hasSSADominance op index
  | .seq op => Seq.hasSSADominance op index
  | .tensor op => Tensor.hasSSADominance op index
  | .smt op => SMT.hasSSADominance op index

/--
  Whether the indexed region of this opcode is exempt from the requirement
  that each of its blocks ends in a terminator. Dialects that do not say
  otherwise inherit the `HasOpInfo` default of `false`.
-/
def OpCode.hasNoTerminator (opCode : OpCode) (index : Nat) : Bool :=
  match opCode with
  | .arith op => HasOpInfo.hasNoTerminator op index
  | .llvm op => HasOpInfo.hasNoTerminator op index
  | .riscv op => HasOpInfo.hasNoTerminator op index
  | .riscv_cf op => HasOpInfo.hasNoTerminator op index
  | .riscv_stack op => HasOpInfo.hasNoTerminator op index
  | .rv64 op => HasOpInfo.hasNoTerminator op index
  | .riscv_regalloc op => HasOpInfo.hasNoTerminator op index
  | .mod_arith op => HasOpInfo.hasNoTerminator op index
  | .cf op => HasOpInfo.hasNoTerminator op index
  | .comb op => HasOpInfo.hasNoTerminator op index
  | .hw op => HasOpInfo.hasNoTerminator op index
  | .verif op => HasOpInfo.hasNoTerminator op index
  | .builtin op => HasOpInfo.hasNoTerminator op index
  | .func op => HasOpInfo.hasNoTerminator op index
  | .datapath op => HasOpInfo.hasNoTerminator op index
  | .pdl op => HasOpInfo.hasNoTerminator op index
  | .io op => HasOpInfo.hasNoTerminator op index
  | .gmir op => HasOpInfo.hasNoTerminator op index
  | .gmir_riscv op => HasOpInfo.hasNoTerminator op index
  | .test op => HasOpInfo.hasNoTerminator op index
  | .felt op => HasOpInfo.hasNoTerminator op index
  | .cir op => HasOpInfo.hasNoTerminator op index
  | .include op => HasOpInfo.hasNoTerminator op index
  | .function op => HasOpInfo.hasNoTerminator op index
  | .seq op => HasOpInfo.hasNoTerminator op index
  | .tensor op => HasOpInfo.hasNoTerminator op index
  | .smt op => HasOpInfo.hasNoTerminator op index

/-- Whether this opcode carries MLIR's `IsolatedFromAbove` trait. -/
def OpCode.isIsolatedFromAbove (opCode : OpCode) : Bool :=
  match opCode with
  | .arith op => HasOpInfo.isIsolatedFromAbove op
  | .llvm op => HasOpInfo.isIsolatedFromAbove op
  | .riscv op => HasOpInfo.isIsolatedFromAbove op
  | .riscv_cf op => HasOpInfo.isIsolatedFromAbove op
  | .riscv_stack op => HasOpInfo.isIsolatedFromAbove op
  | .rv64 op => HasOpInfo.isIsolatedFromAbove op
  | .riscv_regalloc op => HasOpInfo.isIsolatedFromAbove op
  | .mod_arith op => HasOpInfo.isIsolatedFromAbove op
  | .cf op => HasOpInfo.isIsolatedFromAbove op
  | .comb op => HasOpInfo.isIsolatedFromAbove op
  | .hw op => HasOpInfo.isIsolatedFromAbove op
  | .verif op => HasOpInfo.isIsolatedFromAbove op
  | .builtin op => HasOpInfo.isIsolatedFromAbove op
  | .func op => HasOpInfo.isIsolatedFromAbove op
  | .datapath op => HasOpInfo.isIsolatedFromAbove op
  | .pdl op => HasOpInfo.isIsolatedFromAbove op
  | .io op => HasOpInfo.isIsolatedFromAbove op
  | .gmir op => HasOpInfo.isIsolatedFromAbove op
  | .gmir_riscv op => HasOpInfo.isIsolatedFromAbove op
  | .test op => HasOpInfo.isIsolatedFromAbove op
  | .felt op => HasOpInfo.isIsolatedFromAbove op
  | .cir op => HasOpInfo.isIsolatedFromAbove op
  | .include op => HasOpInfo.isIsolatedFromAbove op
  | .function op => HasOpInfo.isIsolatedFromAbove op
  | .seq op => HasOpInfo.isIsolatedFromAbove op
  | .tensor op => HasOpInfo.isIsolatedFromAbove op
  | .smt op => HasOpInfo.isIsolatedFromAbove op

/-- Whether this opcode carries MLIR's `SymbolTable` trait. -/
def OpCode.isSymbolTable (opCode : OpCode) : Bool :=
  match opCode with
  | .arith op => HasOpInfo.isSymbolTable op
  | .llvm op => HasOpInfo.isSymbolTable op
  | .riscv op => HasOpInfo.isSymbolTable op
  | .riscv_cf op => HasOpInfo.isSymbolTable op
  | .riscv_stack op => HasOpInfo.isSymbolTable op
  | .rv64 op => HasOpInfo.isSymbolTable op
  | .riscv_regalloc op => HasOpInfo.isSymbolTable op
  | .mod_arith op => HasOpInfo.isSymbolTable op
  | .cf op => HasOpInfo.isSymbolTable op
  | .comb op => HasOpInfo.isSymbolTable op
  | .hw op => HasOpInfo.isSymbolTable op
  | .verif op => HasOpInfo.isSymbolTable op
  | .builtin op => HasOpInfo.isSymbolTable op
  | .func op => HasOpInfo.isSymbolTable op
  | .datapath op => HasOpInfo.isSymbolTable op
  | .pdl op => HasOpInfo.isSymbolTable op
  | .io op => HasOpInfo.isSymbolTable op
  | .gmir op => HasOpInfo.isSymbolTable op
  | .gmir_riscv op => HasOpInfo.isSymbolTable op
  | .test op => HasOpInfo.isSymbolTable op
  | .felt op => HasOpInfo.isSymbolTable op
  | .cir op => HasOpInfo.isSymbolTable op
  | .include op => HasOpInfo.isSymbolTable op
  | .function op => HasOpInfo.isSymbolTable op
  | .seq op => HasOpInfo.isSymbolTable op
  | .tensor op => HasOpInfo.isSymbolTable op
  | .smt op => HasOpInfo.isSymbolTable op

/--
  Does this OpCode count as an MLIR basic block terminator? Dialects that do
  not say otherwise inherit the `HasOpInfo` default of `false`.
-/
@[is_terminator]
def OpCode.isTerminator (opCode : OpCode) : Bool :=
  match opCode with
  | .arith op => HasOpInfo.isTerminator op
  | .llvm op => HasOpInfo.isTerminator op
  | .riscv op => HasOpInfo.isTerminator op
  | .riscv_cf op => HasOpInfo.isTerminator op
  | .riscv_stack op => HasOpInfo.isTerminator op
  | .rv64 op => HasOpInfo.isTerminator op
  | .riscv_regalloc op => HasOpInfo.isTerminator op
  | .mod_arith op => HasOpInfo.isTerminator op
  | .cf op => HasOpInfo.isTerminator op
  | .comb op => HasOpInfo.isTerminator op
  | .hw op => HasOpInfo.isTerminator op
  | .verif op => HasOpInfo.isTerminator op
  | .builtin op => HasOpInfo.isTerminator op
  | .func op => HasOpInfo.isTerminator op
  | .datapath op => HasOpInfo.isTerminator op
  | .pdl op => HasOpInfo.isTerminator op
  | .io op => HasOpInfo.isTerminator op
  | .gmir op => HasOpInfo.isTerminator op
  | .gmir_riscv op => HasOpInfo.isTerminator op
  | .test op => HasOpInfo.isTerminator op
  | .felt op => HasOpInfo.isTerminator op
  | .cir op => HasOpInfo.isTerminator op
  | .include op => HasOpInfo.isTerminator op
  | .function op => HasOpInfo.isTerminator op
  | .seq op => HasOpInfo.isTerminator op
  | .tensor op => HasOpInfo.isTerminator op
  | .smt op => HasOpInfo.isTerminator op

/--
  Does this `OpCode` materialize a literal constant value, i.e. an op
  whose single result is a compile-time constant taken from its
  properties, with no SSA operands and no side effects?

  This is the analogue of MLIR's `ConstantLike` op trait, which likewise
  covers `llvm.mlir.poison`: poison is a perfectly good constant.
-/
def OpCode.isConstantLike (opCode : OpCode) : Bool :=
  match opCode with
  | .arith op => Arith.isConstantLike op
  | .llvm op => Llvm.isConstantLike op
  | .riscv op => Riscv.isConstantLike op
  | .riscv_cf op => Riscv_Cf.isConstantLike op
  | .riscv_stack op => Riscv_Stack.isConstantLike op
  | .rv64 op => Rv64.isConstantLike op
  | .riscv_regalloc op => Riscv_RegAlloc.isConstantLike op
  | .mod_arith op => Mod_Arith.isConstantLike op
  | .cf op => Cf.isConstantLike op
  | .comb op => Comb.isConstantLike op
  | .hw op => HW.isConstantLike op
  | .verif op => Verif.isConstantLike op
  | .builtin op => Builtin.isConstantLike op
  | .func op => Func.isConstantLike op
  | .datapath op => Datapath.isConstantLike op
  | .pdl op => PDL.isConstantLike op
  | .io op => Io.isConstantLike op
  | .gmir op => GMIR.isConstantLike op
  | .gmir_riscv op => GMIR_RISCV.isConstantLike op
  | .test op => Test.isConstantLike op
  | .felt op => Felt.isConstantLike op
  | .cir op => Cir.isConstantLike op
  | .include op => LLZK.Include.isConstantLike op
  | .function op => LLZK.Function.isConstantLike op
  | .seq op => Seq.isConstantLike op
  | .tensor op => Tensor.isConstantLike op
  | .smt op => SMT.isConstantLike op

/--
  Does an operation with this opcode produce a wholly poisoned result whenever
  any one of its operands is wholly poison?
-/
def OpCode.propagatesPoison (opCode : OpCode) : Bool :=
  match opCode with
  | .arith op => HasOpInfo.propagatesPoison op
  | .llvm op => HasOpInfo.propagatesPoison op
  | .riscv op => HasOpInfo.propagatesPoison op
  | .riscv_cf op => HasOpInfo.propagatesPoison op
  | .riscv_stack op => HasOpInfo.propagatesPoison op
  | .rv64 op => HasOpInfo.propagatesPoison op
  | .riscv_regalloc op => HasOpInfo.propagatesPoison op
  | .mod_arith op => HasOpInfo.propagatesPoison op
  | .cf op => HasOpInfo.propagatesPoison op
  | .comb op => HasOpInfo.propagatesPoison op
  | .hw op => HasOpInfo.propagatesPoison op
  | .verif op => HasOpInfo.propagatesPoison op
  | .builtin op => HasOpInfo.propagatesPoison op
  | .func op => HasOpInfo.propagatesPoison op
  | .datapath op => HasOpInfo.propagatesPoison op
  | .pdl op => HasOpInfo.propagatesPoison op
  | .io op => HasOpInfo.propagatesPoison op
  | .gmir op => HasOpInfo.propagatesPoison op
  | .gmir_riscv op => HasOpInfo.propagatesPoison op
  | .test op => HasOpInfo.propagatesPoison op
  | .felt op => HasOpInfo.propagatesPoison op
  | .cir op => HasOpInfo.propagatesPoison op
  | .include op => HasOpInfo.propagatesPoison op
  | .function op => HasOpInfo.propagatesPoison op
  | .seq op => HasOpInfo.propagatesPoison op
  | .tensor op => HasOpInfo.propagatesPoison op
  | .smt op => SMT.propagatesPoison op

def Properties.fromAttrDict (opCode : OpCode) (attrDict : Std.HashMap ByteArray Attribute) :
    Except String (_propertiesOf opCode) :=
  match opCode with
  | .arith op => Arith.fromAttrDict op attrDict
  | .llvm op => Llvm.fromAttrDict op attrDict
  | .riscv op => Riscv.fromAttrDict op attrDict
  | .riscv_cf op => Riscv_Cf.fromAttrDict op attrDict
  | .riscv_stack op => Riscv_Stack.fromAttrDict op attrDict
  | .rv64 op => Rv64.fromAttrDict op attrDict
  | .riscv_regalloc op => Riscv_RegAlloc.fromAttrDict op attrDict
  | .mod_arith op => Mod_Arith.fromAttrDict op attrDict
  | .cf op => Cf.fromAttrDict op attrDict
  | .comb op => Comb.fromAttrDict op attrDict
  | .hw op => HW.fromAttrDict op attrDict
  | .verif op => Verif.fromAttrDict op attrDict
  | .builtin op => Builtin.fromAttrDict op attrDict
  | .func op => Func.fromAttrDict op attrDict
  | .datapath op => Datapath.fromAttrDict op attrDict
  | .pdl op => PDL.fromAttrDict op attrDict
  | .io op => Io.fromAttrDict op attrDict
  | .gmir op => GMIR.fromAttrDict op attrDict
  | .gmir_riscv op => GMIR_RISCV.fromAttrDict op attrDict
  | .test op => Test.fromAttrDict op attrDict
  | .felt op => Felt.fromAttrDict op attrDict
  | .cir op => Cir.fromAttrDict op attrDict
  | .include op => LLZK.Include.fromAttrDict op attrDict
  | .function op => LLZK.Function.fromAttrDict op attrDict
  | .seq op => Seq.fromAttrDict op attrDict
  | .tensor op => Tensor.fromAttrDict op attrDict
  | .smt op => SMT.fromAttrDict op attrDict

/--
  Converts the properties of an operation into a dictionary of attributes.
-/
def Properties.toAttrDict
    (opCode : OpCode) (props : _propertiesOf opCode) :
    Std.HashMap ByteArray Attribute :=
  match opCode, props with
  | .arith op, props => Arith.toAttrDict op props
  | .llvm op, props => Llvm.toAttrDict op props
  | .riscv op, props => Riscv.toAttrDict op props
  | .riscv_cf op, props => Riscv_Cf.toAttrDict op props
  | .riscv_stack op, props => Riscv_Stack.toAttrDict op props
  | .rv64 op, props => Rv64.toAttrDict op props
  | .riscv_regalloc op, props => Riscv_RegAlloc.toAttrDict op props
  | .mod_arith op, props => Mod_Arith.toAttrDict op props
  | .cf op, props => Cf.toAttrDict op props
  | .comb op, props => Comb.toAttrDict op props
  | .hw op, props => HW.toAttrDict op props
  | .verif op, props => Verif.toAttrDict op props
  | .builtin op, props => Builtin.toAttrDict op props
  | .func op, props => Func.toAttrDict op props
  | .datapath op, props => Datapath.toAttrDict op props
  | .pdl op, props => PDL.toAttrDict op props
  | .io op, props => Io.toAttrDict op props
  | .gmir op, props => GMIR.toAttrDict op props
  | .gmir_riscv op, props => GMIR_RISCV.toAttrDict op props
  | .test op, props => Test.toAttrDict op props
  | .felt op, props => Felt.toAttrDict op props
  | .cir op, props => Cir.toAttrDict op props
  | .include op, props => LLZK.Include.toAttrDict op props
  | .function op, props => LLZK.Function.toAttrDict op props
  | .seq op, props => Seq.toAttrDict op props
  | .tensor op, props => Tensor.toAttrDict op props
  | .smt op, props => SMT.toAttrDict op props

instance : IsOpCode OpCode where
  fromName := OpCode.fromName
  name := OpCode.name
  propertiesOf := _propertiesOf
  fromAttrDict := Properties.fromAttrDict
  toAttrDict := Properties.toAttrDict

/-- Symbol-interface information assembled from the registered dialects. -/
def OpCode.symbolInterface? (opCode : OpCode) : Option (SymbolOpInterface (_propertiesOf opCode)) :=
  match opCode with
  | .arith op => HasOpInfo.symbolInterface? op
  | .llvm op => HasOpInfo.symbolInterface? op
  | .riscv op => HasOpInfo.symbolInterface? op
  | .riscv_cf op => HasOpInfo.symbolInterface? op
  | .riscv_stack op => HasOpInfo.symbolInterface? op
  | .rv64 op => HasOpInfo.symbolInterface? op
  | .riscv_regalloc op => HasOpInfo.symbolInterface? op
  | .mod_arith op => HasOpInfo.symbolInterface? op
  | .cf op => HasOpInfo.symbolInterface? op
  | .comb op => HasOpInfo.symbolInterface? op
  | .hw op => HasOpInfo.symbolInterface? op
  | .verif op => HasOpInfo.symbolInterface? op
  | .builtin op => HasOpInfo.symbolInterface? op
  | .func op => HasOpInfo.symbolInterface? op
  | .datapath op => HasOpInfo.symbolInterface? op
  | .pdl op => HasOpInfo.symbolInterface? op
  | .io op => HasOpInfo.symbolInterface? op
  | .gmir op => HasOpInfo.symbolInterface? op
  | .gmir_riscv op => HasOpInfo.symbolInterface? op
  | .test op => HasOpInfo.symbolInterface? op
  | .felt op => HasOpInfo.symbolInterface? op
  | .cir op => HasOpInfo.symbolInterface? op
  | .include op => HasOpInfo.symbolInterface? op
  | .function op => HasOpInfo.symbolInterface? op
  | .seq op => HasOpInfo.symbolInterface? op
  | .tensor op => HasOpInfo.symbolInterface? op
  | .smt op => HasOpInfo.symbolInterface? op

/-- Function-interface information assembled from the registered dialects. -/
def OpCode.functionInterface? (opCode : OpCode) : Option (FunctionOpInterface (_propertiesOf opCode)) :=
  match opCode with
  | .arith op => HasOpInfo.functionInterface? op
  | .llvm op => HasOpInfo.functionInterface? op
  | .riscv op => HasOpInfo.functionInterface? op
  | .riscv_cf op => HasOpInfo.functionInterface? op
  | .riscv_stack op => HasOpInfo.functionInterface? op
  | .rv64 op => HasOpInfo.functionInterface? op
  | .riscv_regalloc op => HasOpInfo.functionInterface? op
  | .mod_arith op => HasOpInfo.functionInterface? op
  | .cf op => HasOpInfo.functionInterface? op
  | .comb op => HasOpInfo.functionInterface? op
  | .hw op => HasOpInfo.functionInterface? op
  | .verif op => HasOpInfo.functionInterface? op
  | .builtin op => HasOpInfo.functionInterface? op
  | .func op => HasOpInfo.functionInterface? op
  | .datapath op => HasOpInfo.functionInterface? op
  | .pdl op => HasOpInfo.functionInterface? op
  | .io op => HasOpInfo.functionInterface? op
  | .gmir op => HasOpInfo.functionInterface? op
  | .gmir_riscv op => HasOpInfo.functionInterface? op
  | .test op => HasOpInfo.functionInterface? op
  | .felt op => HasOpInfo.functionInterface? op
  | .cir op => HasOpInfo.functionInterface? op
  | .include op => HasOpInfo.functionInterface? op
  | .function op => HasOpInfo.functionInterface? op
  | .seq op => HasOpInfo.functionInterface? op
  | .tensor op => HasOpInfo.functionInterface? op
  | .smt op => HasOpInfo.functionInterface? op

theorem OpCode.functionInterface_requires_symbol {opCode : OpCode}
    {f : FunctionOpInterface (_propertiesOf opCode)}
    (h : OpCode.functionInterface? opCode = some f) :
    (OpCode.symbolInterface? opCode).isSome := by
  cases opCode <;> exact HasOpInfo.functionInterface_requires_symbol h

theorem OpCode.functionInterface_getSymName_isSome {opCode : OpCode}
    {f : FunctionOpInterface (_propertiesOf opCode)}
    {symbolInterface : SymbolOpInterface (_propertiesOf opCode)}
    (h : OpCode.functionInterface? opCode = some f)
    (hs : OpCode.symbolInterface? opCode = some symbolInterface) {props : _propertiesOf opCode} :
    (symbolInterface.getSymName props).isSome := by
  cases opCode <;> exact HasOpInfo.functionInterface_getSymName_isSome h hs

/-- Branch-interface information assembled from the registered dialects. -/
def OpCode.branchOpInterface?
    (opCode : OpCode) : Option (BranchOpInterface (_propertiesOf opCode)) :=
  match opCode with
  | .arith op => HasOpInfo.branchOpInterface? op
  | .llvm op => HasOpInfo.branchOpInterface? op
  | .riscv op => HasOpInfo.branchOpInterface? op
  | .riscv_cf op => HasOpInfo.branchOpInterface? op
  | .riscv_stack op => HasOpInfo.branchOpInterface? op
  | .rv64 op => HasOpInfo.branchOpInterface? op
  | .riscv_regalloc op => HasOpInfo.branchOpInterface? op
  | .mod_arith op => HasOpInfo.branchOpInterface? op
  | .cf op => HasOpInfo.branchOpInterface? op
  | .comb op => HasOpInfo.branchOpInterface? op
  | .hw op => HasOpInfo.branchOpInterface? op
  | .verif op => HasOpInfo.branchOpInterface? op
  | .builtin op => HasOpInfo.branchOpInterface? op
  | .func op => HasOpInfo.branchOpInterface? op
  | .datapath op => HasOpInfo.branchOpInterface? op
  | .pdl op => HasOpInfo.branchOpInterface? op
  | .io op => HasOpInfo.branchOpInterface? op
  | .gmir op => HasOpInfo.branchOpInterface? op
  | .gmir_riscv op => HasOpInfo.branchOpInterface? op
  | .test op => HasOpInfo.branchOpInterface? op
  | .felt op => HasOpInfo.branchOpInterface? op
  | .cir op => HasOpInfo.branchOpInterface? op
  | .include op => HasOpInfo.branchOpInterface? op
  | .function op => HasOpInfo.branchOpInterface? op
  | .seq op => HasOpInfo.branchOpInterface? op
  | .tensor op => HasOpInfo.branchOpInterface? op
  | .smt op => HasOpInfo.branchOpInterface? op

/-- Call-interface information assembled from the registered dialects. -/
def OpCode.callOpInterface?
    (opCode : OpCode) : Option (CallOpInterface (_propertiesOf opCode)) :=
  match opCode with
  | .arith op => HasOpInfo.callOpInterface? op
  | .llvm op => HasOpInfo.callOpInterface? op
  | .riscv op => HasOpInfo.callOpInterface? op
  | .riscv_cf op => HasOpInfo.callOpInterface? op
  | .riscv_stack op => HasOpInfo.callOpInterface? op
  | .rv64 op => HasOpInfo.callOpInterface? op
  | .riscv_regalloc op => HasOpInfo.callOpInterface? op
  | .mod_arith op => HasOpInfo.callOpInterface? op
  | .cf op => HasOpInfo.callOpInterface? op
  | .comb op => HasOpInfo.callOpInterface? op
  | .hw op => HasOpInfo.callOpInterface? op
  | .verif op => HasOpInfo.callOpInterface? op
  | .builtin op => HasOpInfo.callOpInterface? op
  | .func op => HasOpInfo.callOpInterface? op
  | .datapath op => HasOpInfo.callOpInterface? op
  | .pdl op => HasOpInfo.callOpInterface? op
  | .io op => HasOpInfo.callOpInterface? op
  | .gmir op => HasOpInfo.callOpInterface? op
  | .gmir_riscv op => HasOpInfo.callOpInterface? op
  | .test op => HasOpInfo.callOpInterface? op
  | .felt op => HasOpInfo.callOpInterface? op
  | .cir op => HasOpInfo.callOpInterface? op
  | .include op => HasOpInfo.callOpInterface? op
  | .function op => HasOpInfo.callOpInterface? op
  | .seq op => HasOpInfo.callOpInterface? op
  | .tensor op => HasOpInfo.callOpInterface? op
  | .smt op => HasOpInfo.callOpInterface? op

#generate_has_dialect_instances OpCode

@[simp, grind =]
theorem ofDialect_OpCode_arith (op : Arith) :
    ofDialect OpCode op = OpCode.arith op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_llvm (op : Llvm) :
    ofDialect OpCode op = OpCode.llvm op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_riscv (op : Riscv) :
    ofDialect OpCode op = OpCode.riscv op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_riscv_cf (op : Riscv_Cf) :
    ofDialect OpCode op = OpCode.riscv_cf op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_riscv_stack (op : Riscv_Stack) :
    ofDialect OpCode op = OpCode.riscv_stack op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_rv64 (op : Rv64) :
    ofDialect OpCode op = OpCode.rv64 op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_riscv_regalloc (op : Riscv_RegAlloc) :
    ofDialect OpCode op = OpCode.riscv_regalloc op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_mod_arith (op : Mod_Arith) :
    ofDialect OpCode op = OpCode.mod_arith op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_cf (op : Cf) :
    ofDialect OpCode op = OpCode.cf op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_comb (op : Comb) :
    ofDialect OpCode op = OpCode.comb op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_hw (op : HW) :
    ofDialect OpCode op = OpCode.hw op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_verif (op : Verif) :
    ofDialect OpCode op = OpCode.verif op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_builtin (op : Builtin) :
    ofDialect OpCode op = OpCode.builtin op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_func (op : Func) :
    ofDialect OpCode op = OpCode.func op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_datapath (op : Datapath) :
    ofDialect OpCode op = OpCode.datapath op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_pdl (op : PDL) :
    ofDialect OpCode op = OpCode.pdl op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_io (op : Io) :
    ofDialect OpCode op = OpCode.io op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_gmir (op : GMIR) :
    ofDialect OpCode op = OpCode.gmir op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_gmir_riscv (op : GMIR_RISCV) :
    ofDialect OpCode op = OpCode.gmir_riscv op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_test (op : Test) :
    ofDialect OpCode op = OpCode.test op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_felt (op : Felt) :
    ofDialect OpCode op = OpCode.felt op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_cir (op : Cir) :
    ofDialect OpCode op = OpCode.cir op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_include (op : LLZK.Include) :
    ofDialect OpCode op = OpCode.include op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_function (op : LLZK.Function) :
    ofDialect OpCode op = OpCode.function op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_seq (op : Seq) :
    ofDialect OpCode op = OpCode.seq op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_tensor (op : Tensor) :
    ofDialect OpCode op = OpCode.tensor op := by rfl

@[simp, grind =]
theorem ofDialect_OpCode_smt (op : SMT) :
    ofDialect OpCode op = OpCode.smt op := by rfl

/-- Unconditional-branch replacements assembled from the registered dialects. -/
def OpCode.unconditionalBranch? (opCode : OpCode) (props : propertiesOf opCode) :
    Option (OpKind OpCode) :=
  match opCode, props with
  | .arith op, props => lift op props
  | .llvm op, props => lift op props
  | .riscv op, props => lift op props
  | .riscv_cf op, props => lift op props
  | .riscv_stack op, props => lift op props
  | .rv64 op, props => lift op props
  | .riscv_regalloc op, props => lift op props
  | .mod_arith op, props => lift op props
  | .cf op, props => lift op props
  | .comb op, props => lift op props
  | .hw op, props => lift op props
  | .verif op, props => lift op props
  | .builtin op, props => lift op props
  | .func op, props => lift op props
  | .datapath op, props => lift op props
  | .pdl op, props => lift op props
  | .io op, props => lift op props
  | .gmir op, props => lift op props
  | .gmir_riscv op, props => lift op props
  | .test op, props => lift op props
  | .felt op, props => lift op props
  | .cir op, props => lift op props
  | .include op, props => lift op props
  | .function op, props => lift op props
  | .seq op, props => lift op props
  | .tensor op, props => lift op props
  | .smt op, props => lift op props
where
  lift {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpCode Dialect]
      (op : Dialect) (props : propertiesOf op) : Option (OpKind OpCode) := do
    let ⟨branch, branchProps⟩ ← HasOpInfo.unconditionalBranch? op props
    return Materialized.of branch branchProps

@[expose]
def OpCode.verifyLocalInvariants (opCode : OpCode) (op : OperationPtr)
    (ctx : WfIRContext OpCode) (opIn : op.InBounds ctx.raw) (hCode : op.getOpType ctx.raw opIn = opCode) : Except String Unit :=
  match hType : opCode with
  | .builtin opType => Builtin.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.builtin opType := rfl
      exact hCode.trans hc.symm)
  | .arith opType => Arith.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.arith opType := rfl
      exact hCode.trans hc.symm)
  | .datapath opType => Datapath.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.datapath opType := rfl
      exact hCode.trans hc.symm)
  | .func opType => Func.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.func opType := rfl
      exact hCode.trans hc.symm)
  | .cf opType => Cf.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.cf opType := rfl
      exact hCode.trans hc.symm)
  | .pdl opType => PDL.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.pdl opType := rfl
      exact hCode.trans hc.symm)
  | .test .test => pure ()
  | .llvm opType => Llvm.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.llvm opType := rfl
      exact hCode.trans hc.symm)
  | .mod_arith opType => Mod_Arith.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.mod_arith opType := rfl
      exact hCode.trans hc.symm)
  | .riscv opType => Riscv.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.riscv opType := rfl
      exact hCode.trans hc.symm)
  | .riscv_cf opType =>
    Riscv_Cf.verifyLocalInvariants OpCode.functionInterface? opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.riscv_cf opType := rfl
      exact hCode.trans hc.symm)
  | .riscv_stack opType => Riscv_Stack.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.riscv_stack opType := rfl
      exact hCode.trans hc.symm)
  | .gmir opType => GMIR.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.gmir opType := rfl
      exact hCode.trans hc.symm)
  | .gmir_riscv opType => GMIR_RISCV.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.gmir_riscv opType := rfl
      exact hCode.trans hc.symm)
  | .rv64 opType => Rv64.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.rv64 opType := rfl
      exact hCode.trans hc.symm)
  | .riscv_regalloc opType => Riscv_RegAlloc.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.riscv_regalloc opType := rfl
      exact hCode.trans hc.symm)
  | .comb opType => Comb.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.comb opType := rfl
      exact hCode.trans hc.symm)
  | .hw opType => HW.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.hw opType := rfl
      exact hCode.trans hc.symm)
  | .verif opType => Verif.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.verif opType := rfl
      exact hCode.trans hc.symm)
  | .felt opType => Felt.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.felt opType := rfl
      exact hCode.trans hc.symm)
  | .cir opType => Cir.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.cir opType := rfl
      exact hCode.trans hc.symm)
  | .io opType => Io.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.io opType := rfl
      exact hCode.trans hc.symm)
  | .include opType => LLZK.Include.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.include opType := rfl
      exact hCode.trans hc.symm)
  | .function opType => LLZK.Function.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.function opType := rfl
      exact hCode.trans hc.symm)
  | .seq opType => Seq.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.seq opType := rfl
      exact hCode.trans hc.symm)
  | .tensor opType => Tensor.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.tensor opType := rfl
      exact hCode.trans hc.symm)
  | .smt opType => SMT.verifyLocalInvariants opType op ctx opIn (by
      have hc : ofDialect OpCode opType = OpCode.smt opType := rfl
      exact hCode.trans hc.symm)

/-- Delegate commutativity to the operation's dialect-local `HasOpInfo` instance. -/
def OpCode.isCommutative (opCode : OpCode) : Bool :=
  match hType : opCode with
  | .arith op => HasOpInfo.isCommutative op
  | .llvm op => HasOpInfo.isCommutative op
  | .riscv op => HasOpInfo.isCommutative op
  | .riscv_cf op => HasOpInfo.isCommutative op
  | .riscv_stack op => HasOpInfo.isCommutative op
  | .rv64 op => HasOpInfo.isCommutative op
  | .riscv_regalloc op => HasOpInfo.isCommutative op
  | .mod_arith op => HasOpInfo.isCommutative op
  | .cf op => HasOpInfo.isCommutative op
  | .comb op => HasOpInfo.isCommutative op
  | .hw op => HasOpInfo.isCommutative op
  | .verif op => HasOpInfo.isCommutative op
  | .builtin op => HasOpInfo.isCommutative op
  | .func op => HasOpInfo.isCommutative op
  | .datapath op => HasOpInfo.isCommutative op
  | .pdl op => HasOpInfo.isCommutative op
  | .io op => HasOpInfo.isCommutative op
  | .gmir op => HasOpInfo.isCommutative op
  | .gmir_riscv op => HasOpInfo.isCommutative op
  | .test op => HasOpInfo.isCommutative op
  | .felt op => HasOpInfo.isCommutative op
  | .cir op => HasOpInfo.isCommutative op
  | .include op => HasOpInfo.isCommutative op
  | .function op => HasOpInfo.isCommutative op
  | .seq op => HasOpInfo.isCommutative op
  | .tensor op => HasOpInfo.isCommutative op
  | .smt op => HasOpInfo.isCommutative op

instance : HasOpInfo OpCode where
  verifyLocalInvariants := OpCode.verifyLocalInvariants
  tryFold := OpCode.tryFold
  getEffects := OpCode.getEffects
  isConstantLike := OpCode.isConstantLike
  isCommutative := OpCode.isCommutative
  propagatesPoison := OpCode.propagatesPoison
  symbolInterface? := OpCode.symbolInterface?
  functionInterface? := OpCode.functionInterface?
  functionInterface_requires_symbol := OpCode.functionInterface_requires_symbol
  functionInterface_getSymName_isSome := OpCode.functionInterface_getSymName_isSome
  callOpInterface? := OpCode.callOpInterface?
  branchOpInterface? := OpCode.branchOpInterface?
  unconditionalBranch? := OpCode.unconditionalBranch?
  getRegionKind := OpCode.getRegionKind
  hasSSADominance := OpCode.hasSSADominance
  hasNoTerminator := OpCode.hasNoTerminator
  isTerminator := OpCode.isTerminator
  isIsolatedFromAbove := OpCode.isIsolatedFromAbove
  isSymbolTable := OpCode.isSymbolTable

/--
Ask the dialect of `opCode` how to represent a folded
constant. Dialects without a materializer, and values a dialect cannot
represent, decline to fold.
-/
def OpCode.materializeConstant (opCode : OpCode) (value : RuntimeValue)
    (type : TypeAttr) : Option (Materialized OpCode) := do
  let materialized ←
    match opCode with
    | .arith op => Arith.materializeConstant op value type
    | .comb op => Comb.materializeConstant op value type
    | .hw op => HW.materializeConstant op value type
    | .llvm op => Llvm.materializeConstant op value type
    | .mod_arith op => Mod_Arith.materializeConstant op value type
    | .riscv op => Riscv.materializeConstant op value type
    | .felt op => Felt.materializeConstant op value type
    | .gmir op => GMIR.materializeConstant op value type
    -- Listed rather than folded into a catch-all so that adding a dialect
    -- fails to compile until it decides how, or whether, to materialize.
    | .riscv_cf _ | .riscv_stack _ | .rv64 _ | .riscv_regalloc _ | .gmir_riscv _ | .cf _
    | .builtin _
    | .verif _
    | .func _ | .datapath _ | .pdl _ | .test _ | .cir _ | .io _ | .include _
    | .function _ | .seq _ | .tensor _ | .smt _ => none
  guard materialized.fst.isConstantLike
  return materialized

instance : HasCustomPrinting OpCode OpCode where
  customPrinter?
    | .func f => by
      have h : ofDialect OpCode f = OpCode.func f := by rfl
      simpa only [ofDialect_hasDialectRefl, h] using
        (HasCustomPrinting.customPrinter? (Dialect := Func) (GlobalOpCode := OpCode) f)
    | _ => none
