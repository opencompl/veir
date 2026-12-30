module

public import Veir.IR.Simp
public import Veir.IR.OpInfo
public import Veir.Interfaces.ControlFlowInterfaces
public import Veir.Verifier.Basic
public import Veir.Dialects.LLVM.Properties
public import Veir.Dialects.Cf.Properties
public import Veir.ConstantMaterialization
public import Veir.Interpreter.RuntimeValue.Basic
public import Veir.Interpreter.Interp
public import Veir.Data.LLVM.Int.Basic
public import Veir.Interfaces.DataLayoutInterfaces
public import Veir.Interpreter.Memory

meta import Veir.Meta.OpCode

open Veir.Data

namespace Veir

public section

@[opcodes]
inductive Llvm where
| mlir__constant
| mlir__poison
| mlir__undef
| mlir__zero
| mlir__global
| mlir__alias
| mlir__addressof
| and
| or
| xor
| add
| sub
| shl
| lshr
| ashr
| intr__ctlz
| intr__cttz
| intr__lifetime__start
| intr__lifetime__end
| intr__vastart
| intr__vaend
| va_arg
| intr__memset
| intr__memcpy
| intr__memmove
| intr__ctpop
| intr__bswap
| intr__bitreverse
| intr__fshl
| intr__fshr
| intr__assume
| intr__vector__reduce__or
| intr__vscale
| mul
| sdiv
| udiv
| srem
| urem
| icmp
| select
| trunc
| sext
| zext
| br
| cond_br
| switch
| unreachable
| fence
| alloca
| load
| store
| getelementptr
| insertelement
| insertvalue
| extractvalue
| call
| call_intrinsic
| return
| func
| module_flags
| comdat
| comdat_selector
| fadd
| fsub
| fmul
| fdiv
| frem
| fneg
| fcmp
| sitofp
| uitofp
| fptosi
| fptoui
| fpext
| intr__fmuladd
| intr__fabs
| freeze
| bitcast
| bitinsert
| bitextract
| inttoptr
| ptrtoint
| intr__smax
| intr__smin
| intr__umax
| intr__umin
| intr__scmp
| intr__ucmp
| intr__abs
| intr__sadd__sat
| intr__uadd__sat
| intr__ssub__sat
| intr__usub__sat
| intr__sshl__sat
| intr__ushl__sat
| intr__smulh
| intr__umulh
| intr__sadd__with__overflow
| intr__uadd__with__overflow
| intr__ssub__with__overflow
| intr__usub__with__overflow
| intr__smul__with__overflow
| intr__umul__with__overflow
deriving Inhabited, Repr, Hashable, DecidableEq

@[expose, implicit_reducible, single_eq, properties_of]
def Llvm.propertiesOf (op : Llvm) : Type :=
match op with
| .mlir__constant => LLVMConstantProperties
| .mlir__global => LLVMGlobalProperties
| .mlir__alias => LLVMAliasProperties
| .mlir__addressof => LLVMAddressOfProperties
| .add => NswNuwProperties
| .sub => NswNuwProperties
| .mul => NswNuwProperties
| .udiv => ExactProperties
| .sdiv => ExactProperties
| .shl => NswNuwProperties
| .lshr => ExactProperties
| .ashr => ExactProperties
| .intr__ctlz | .intr__cttz => ZeroPoisonProperties
| .intr__abs => IntMinPoisonProperties
| .intr__assume => LLVMAssumeProperties
| .or => DisjointProperties
| .trunc => NswNuwProperties
| .zext | .uitofp => NnegProperties
| .icmp => IcmpProperties
| .br => LLVMBrProperties
| .cond_br => LLVMCondBrProperties
| .switch => LLVMSwitchProperties
| .intr__memset | .intr__memcpy | .intr__memmove => LLVMMemIntrinsicProperties
| .alloca => AllocaProperties
| .load => LoadProperties
| .store => StoreProperties
| .getelementptr => GetelementptrProperties
| .insertvalue | .extractvalue => LLVMPositionProperties
| .fence => LLVMFenceProperties
| .comdat => LLVMComdatProperties
| .comdat_selector => LLVMComdatSelectorProperties
| .fadd | .fsub | .fmul | .fdiv | .frem | .fneg | .intr__fmuladd | .intr__fabs =>
  FastMathFlagsProperties
| .fcmp => FcmpProperties
| .call => LLVMCallProperties
| .call_intrinsic => LLVMCallIntrinsicProperties
| .func => LLVMFuncProperties
| .module_flags => LLVMModuleFlagsProperties
| _ => Unit

def Llvm.fromAttrDict
    (op : Llvm) (attrDict : Std.HashMap ByteArray Attribute) :
    Except String (Llvm.propertiesOf op) := by
  cases op
  case mlir__constant => exact LLVMConstantProperties.fromAttrDict attrDict
  case mlir__global => exact LLVMGlobalProperties.fromAttrDict attrDict
  case mlir__alias => exact LLVMAliasProperties.fromAttrDict attrDict
  case mlir__addressof => exact LLVMAddressOfProperties.fromAttrDict attrDict
  case add | sub | mul | shl | trunc =>
    exact NswNuwProperties.fromAttrDict attrDict
  case udiv | sdiv | lshr | ashr =>
    exact ExactProperties.fromAttrDict attrDict
  case intr__ctlz =>
    exact ZeroPoisonProperties.fromAttrDictFor "llvm.intr.ctlz" attrDict
  case intr__cttz =>
    exact ZeroPoisonProperties.fromAttrDictFor "llvm.intr.cttz" attrDict
  case intr__abs => exact IntMinPoisonProperties.fromAttrDict attrDict
  case intr__assume => exact LLVMAssumeProperties.fromAttrDict attrDict
  case or => exact DisjointProperties.fromAttrDict attrDict
  case zext | uitofp => exact NnegProperties.fromAttrDict attrDict
  case icmp => exact IcmpProperties.fromAttrDict attrDict
  case br => exact LLVMBrProperties.fromAttrDict attrDict
  case cond_br => exact LLVMCondBrProperties.fromAttrDict attrDict
  case switch => exact LLVMSwitchProperties.fromAttrDict attrDict
  case intr__memset =>
    exact LLVMMemIntrinsicProperties.fromAttrDictFor "llvm.intr.memset" attrDict
  case intr__memcpy =>
    exact LLVMMemIntrinsicProperties.fromAttrDictFor "llvm.intr.memcpy" attrDict
  case intr__memmove =>
    exact LLVMMemIntrinsicProperties.fromAttrDictFor "llvm.intr.memmove" attrDict
  case alloca => exact AllocaProperties.fromAttrDict attrDict
  case load => exact LoadProperties.fromAttrDict attrDict
  case store => exact StoreProperties.fromAttrDict attrDict
  case getelementptr => exact GetelementptrProperties.fromAttrDict attrDict
  case insertvalue => exact LLVMPositionProperties.fromAttrDictFor "llvm.insertvalue" attrDict
  case extractvalue => exact LLVMPositionProperties.fromAttrDictFor "llvm.extractvalue" attrDict
  case fence => exact LLVMFenceProperties.fromAttrDict attrDict
  case comdat => exact LLVMComdatProperties.fromAttrDict attrDict
  case comdat_selector => exact LLVMComdatSelectorProperties.fromAttrDict attrDict
  case fadd | fsub | fmul | fdiv | frem | fneg | intr__fmuladd | intr__fabs =>
    exact FastMathFlagsProperties.fromAttrDict attrDict
  case fcmp => exact FcmpProperties.fromAttrDict attrDict
  case func => exact LLVMFuncProperties.fromAttrDict attrDict
  case module_flags => exact LLVMModuleFlagsProperties.fromAttrDict attrDict
  case call => exact LLVMCallProperties.fromAttrDict attrDict
  case call_intrinsic => exact LLVMCallIntrinsicProperties.fromAttrDict attrDict
  case intr__sadd__with__overflow | intr__uadd__with__overflow
      | intr__ssub__with__overflow | intr__usub__with__overflow
      | intr__smul__with__overflow | intr__umul__with__overflow =>
    exact if attrDict.isEmpty then .ok ()
      else .error "LLVM overflow intrinsics have empty properties"
  all_goals exact .ok ()

@[single_eq]
def Llvm.toAttrDict
    (op : Llvm) (props : Llvm.propertiesOf op) :
    Std.HashMap ByteArray Attribute :=
  match op with
  | .mlir__constant =>
    match props.value with
    | .integer intAttr =>
      (Std.HashMap.emptyWithCapacity 1).insert
        "value".toUTF8 (Attribute.integerAttr intAttr)
    | .float floatAttr =>
      (Std.HashMap.emptyWithCapacity 1).insert
        "value".toUTF8 (Attribute.floatAttr floatAttr)
    | .dense denseAttr =>
      (Std.HashMap.emptyWithCapacity 1).insert
        "value".toUTF8 (Attribute.denseElementsAttr denseAttr)
    | .string stringAttr =>
      (Std.HashMap.emptyWithCapacity 1).insert
        "value".toUTF8 (Attribute.stringAttr stringAttr)
  | .mlir__global => Id.run do
    let mut dict := Std.HashMap.ofList props.extra.entries.toList
    dict := dict.insert "sym_name".toUTF8 (.stringAttr props.sym_name)
    dict := dict.insert "global_type".toUTF8 props.global_type
    if let some alignment := props.alignment then
      dict := dict.insert "alignment".toUTF8 (.integerAttr alignment)
    dict := dict.insert "addr_space".toUTF8 (.integerAttr props.addr_space)
    dict := dict.insert "linkage".toUTF8 (.linkageAttr props.linkage)
    if let some value := props.value then
      dict := dict.insert "value".toUTF8 value
    if props.constant then
      dict := dict.insert "constant".toUTF8 (.unitAttr UnitAttr.mk)
    dict
  | .mlir__addressof => Id.run do
    let mut dict := Std.HashMap.ofList props.extra.entries.toList
    dict := dict.insert "global_name".toUTF8 (.flatSymbolRefAttr props.global_name)
    dict
  | .mlir__alias => Id.run do
    let mut dict : Std.HashMap ByteArray Attribute := Std.HashMap.emptyWithCapacity 7
    dict := dict.insert "sym_name".toUTF8 (.stringAttr props.sym_name)
    if let some symVisibility := props.sym_visibility then
      dict := dict.insert "sym_visibility".toUTF8 (.stringAttr symVisibility)
    dict := dict.insert "alias_type".toUTF8 props.alias_type
    dict := dict.insert "linkage".toUTF8 (.linkageAttr props.linkage)
    if props.dso_local then
      dict := dict.insert "dso_local".toUTF8 (.unitAttr UnitAttr.mk)
    if props.thread_local_ then
      dict := dict.insert "thread_local_".toUTF8 (.unitAttr UnitAttr.mk)
    if let some tlsMode := props.tls_mode then
      dict := dict.insert "tls_mode".toUTF8 (.integerAttr tlsMode)
    if let some unnamedAddr := props.unnamed_addr then
      dict := dict.insert "unnamed_addr".toUTF8 (.integerAttr unnamedAddr)
    dict := dict.insert "visibility_".toUTF8 (.integerAttr props.visibility_)
    dict
  | .add | .sub | .mul | .shl | .trunc => props.toAttrDict
  | .fadd | .fsub | .fmul | .fdiv | .frem | .fneg | .intr__fmuladd | .intr__fabs =>
    (Std.HashMap.emptyWithCapacity 1).insert
      "fastmathFlags".toUTF8 (Attribute.fastMathFlagsAttr props.attr)
  | .fcmp => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 2
    dict := dict.insert "fastmathFlags".toUTF8 (Attribute.fastMathFlagsAttr props.fastmathFlags)
    let value := IntegerAttr.mk (Int.ofNat props.predicate.toNat) (IntegerType.signless 64)
    dict := dict.insert "predicate".toUTF8 (Attribute.integerAttr value)
    dict
  | .icmp => props.toAttrDict
  | .br => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 1
    if let some annotation := props.loop_annotation then
      dict := dict.insert "loop_annotation".toUTF8 (.loopAnnotationAttr annotation)
    dict
  | .cond_br => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 3
    if props.branch_weights.values.size ≠ 0 then
      dict := dict.insert
        "branch_weights".toUTF8 (Attribute.denseArrayAttr props.branch_weights)
    if let some annotation := props.loop_annotation then
      dict := dict.insert "loop_annotation".toUTF8 (.loopAnnotationAttr annotation)
    dict := dict.insert "operandSegmentSizes".toUTF8
      (Attribute.denseArrayAttr props.operandSegmentSizes)
    dict
  | .intr__memset | .intr__memcpy | .intr__memmove => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 6
    let volatileAttr := IntegerAttr.mk (if props.isVolatile then 1 else 0) (IntegerType.signless 1)
    dict := dict.insert "isVolatile".toUTF8 (.integerAttr volatileAttr)
    for (name, value) in [("arg_attrs", props.arg_attrs),
                          ("res_attrs", props.res_attrs),
                          ("access_groups", props.access_groups),
                          ("alias_scopes", props.alias_scopes),
                          ("noalias_scopes", props.noalias_scopes),
                          ("tbaa", props.tbaa)] do
      if let some value := value then
        dict := dict.insert name.toUTF8 (.arrayAttr value)
    dict
  | .switch => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 4
    if let some values := props.case_values then
      dict := dict.insert "case_values".toUTF8 (.denseElementsAttr values)
    dict := dict.insert "case_operand_segments".toUTF8
      (Attribute.denseArrayAttr props.case_operand_segments)
    if let some weights := props.branch_weights then
      dict := dict.insert "branch_weights".toUTF8 (Attribute.denseArrayAttr weights)
    dict := dict.insert "operandSegmentSizes".toUTF8
      (Attribute.denseArrayAttr props.operandSegmentSizes)
    dict
  | .udiv | .sdiv | .lshr | .ashr => props.toAttrDict
  | .or => props.toAttrDict
  | .zext | .uitofp => props.toAttrDict
  | .intr__ctlz | .intr__cttz =>
    let value := if props.is_zero_poison then 1 else 0
    let attr := IntegerAttr.mk value (IntegerType.signless 1)
    (Std.HashMap.emptyWithCapacity 1).insert
      "is_zero_poison".toUTF8 (Attribute.integerAttr attr)
  | .intr__abs =>
    let value := if props.is_int_min_poison then 1 else 0
    let attr := IntegerAttr.mk value (IntegerType.signless 1)
    (Std.HashMap.emptyWithCapacity 1).insert
      "is_int_min_poison".toUTF8 (Attribute.integerAttr attr)
  | .intr__assume => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 2
    dict := dict.insert "op_bundle_sizes".toUTF8 (Attribute.denseArrayAttr props.op_bundle_sizes)
    if let some tags := props.op_bundle_tags then
      dict := dict.insert "op_bundle_tags".toUTF8 (.arrayAttr tags)
    dict
  | .alloca => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 3
    dict := dict.insert "alignment".toUTF8 (Attribute.integerAttr props.alignment)
    dict := dict.insert "elem_type".toUTF8 props.elem_type
    if props.inalloca then
      dict := dict.insert "inalloca".toUTF8 (.unitAttr UnitAttr.mk)
    dict
  | .load => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 10
    dict := dict.insert "alignment".toUTF8 (.integerAttr props.alignment)
    if props.volatile_ then
      dict := dict.insert "volatile_".toUTF8 (.unitAttr UnitAttr.mk)
    if props.nontemporal then
      dict := dict.insert "nontemporal".toUTF8 (.unitAttr UnitAttr.mk)
    if props.invariant then
      dict := dict.insert "invariant".toUTF8 (.unitAttr UnitAttr.mk)
    if props.invariantGroup then
      dict := dict.insert "invariantGroup".toUTF8 (.unitAttr UnitAttr.mk)
    if props.ordering ≠ .not_atomic then
      let ordering := IntegerAttr.mk (Int.ofNat props.ordering.toNat) (IntegerType.signless 64)
      dict := dict.insert "ordering".toUTF8 (Attribute.integerAttr ordering)
    if let some syncscope := props.syncscope then
      dict := dict.insert "syncscope".toUTF8 (.stringAttr syncscope)
    if props.access_groups.value.size ≠ 0 then
      dict := dict.insert "access_groups".toUTF8 (.arrayAttr props.access_groups)
    if props.alias_scopes.value.size ≠ 0 then
      dict := dict.insert "alias_scopes".toUTF8 (.arrayAttr props.alias_scopes)
    if props.noalias_scopes.value.size ≠ 0 then
      dict := dict.insert "noalias_scopes".toUTF8 (.arrayAttr props.noalias_scopes)
    if props.tbaa.value.size ≠ 0 then
      dict := dict.insert "tbaa".toUTF8 (.arrayAttr props.tbaa)
    dict
  | .store => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 9
    dict := dict.insert "alignment".toUTF8 (.integerAttr props.alignment)
    if props.volatile_ then
      dict := dict.insert "volatile_".toUTF8 (.unitAttr UnitAttr.mk)
    if props.nontemporal then
      dict := dict.insert "nontemporal".toUTF8 (.unitAttr UnitAttr.mk)
    if props.invariantGroup then
      dict := dict.insert "invariantGroup".toUTF8 (.unitAttr UnitAttr.mk)
    if props.ordering ≠ .not_atomic then
      let ordering := IntegerAttr.mk (Int.ofNat props.ordering.toNat) (IntegerType.signless 64)
      dict := dict.insert "ordering".toUTF8 (Attribute.integerAttr ordering)
    if let some syncscope := props.syncscope then
      dict := dict.insert "syncscope".toUTF8 (.stringAttr syncscope)
    if props.access_groups.value.size ≠ 0 then
      dict := dict.insert "access_groups".toUTF8 (.arrayAttr props.access_groups)
    if props.alias_scopes.value.size ≠ 0 then
      dict := dict.insert "alias_scopes".toUTF8 (.arrayAttr props.alias_scopes)
    if props.noalias_scopes.value.size ≠ 0 then
      dict := dict.insert "noalias_scopes".toUTF8 (.arrayAttr props.noalias_scopes)
    if props.tbaa.value.size ≠ 0 then
      dict := dict.insert "tbaa".toUTF8 (.arrayAttr props.tbaa)
    dict
  | .insertvalue | .extractvalue =>
    (Std.HashMap.emptyWithCapacity 1).insert
      "position".toUTF8 (Attribute.denseArrayAttr props.position)
  | .comdat =>
    (Std.HashMap.emptyWithCapacity 1).insert "sym_name".toUTF8 (.stringAttr props.sym_name)
  | .comdat_selector => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 2
    dict := dict.insert "comdat".toUTF8
      (Attribute.integerAttr (IntegerAttr.mk (Int.ofNat props.comdat.toNat) (IntegerType.signless 64)))
    dict := dict.insert "sym_name".toUTF8 (.stringAttr props.sym_name)
    dict
  | .fence => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 2
    let ordering := IntegerAttr.mk (Int.ofNat props.ordering.toNat) (IntegerType.signless 64)
    dict := dict.insert "ordering".toUTF8 (Attribute.integerAttr ordering)
    if let some syncscope := props.syncscope then
      dict := dict.insert "syncscope".toUTF8 (.stringAttr syncscope)
    dict
  | .getelementptr => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 3
    dict := dict.insert
      "rawConstantIndices".toUTF8
      (Attribute.denseArrayAttr props.rawConstantIndices)
    dict := dict.insert "elem_type".toUTF8 props.elem_type
    dict := dict.insert "noWrapFlags".toUTF8 (.integerAttr props.noWrapFlags)
    dict
  | .func => Id.run do
    let mut dict := Std.HashMap.ofList props.extra.entries.toList
    dict := dict.insert "sym_name".toUTF8 (.stringAttr props.sym_name)
    dict := dict.insert "function_type".toUTF8 (.llvmFunctionType props.function_type)
    dict
  | .module_flags =>
    (Std.HashMap.emptyWithCapacity 3).insert
      "flags".toUTF8 (Attribute.arrayAttr props.flags)
  | .call => Id.run do
    let mut dict := Std.HashMap.ofList props.extra.entries.toList
    if let some callee := props.callee then
      dict := dict.insert "callee".toUTF8 (.flatSymbolRefAttr callee)
    dict
  | .call_intrinsic => Id.run do
    let mut dict := Std.HashMap.emptyWithCapacity 7
    dict := dict.insert "intrin".toUTF8 (.stringAttr props.intrin)
    dict := dict.insert "operandSegmentSizes".toUTF8
      (Attribute.denseArrayAttr props.operandSegmentSizes)
    dict := dict.insert "op_bundle_sizes".toUTF8
      (Attribute.denseArrayAttr props.op_bundle_sizes)
    dict := dict.insert "fastmathFlags".toUTF8 (Attribute.fastMathFlagsAttr props.fastmathFlags)
    for (name, value) in [("op_bundle_tags", props.op_bundle_tags),
                          ("arg_attrs", props.arg_attrs),
                          ("res_attrs", props.res_attrs)] do
      if let some value := value then
        dict := dict.insert name.toUTF8 (.arrayAttr value)
    dict
  | _ => Std.HashMap.emptyWithCapacity 0

@[single_eq, get_effects]
def Llvm.getEffects (op : Llvm) (props : Llvm.propertiesOf op) : MemoryEffects :=
  match op, props with
  | .alloca, _ => .allocate
  /- As in MLIR, a volatile access, or an atomic one that is `monotonic` or stronger, also counts
     as reading and writing other memory, so that it is neither removed nor reordered. -/
  | .load, props =>
    if props.volatile_ || props.ordering.isMonotonicOrStronger then .readWrite else .read
  | .store, props =>
    if props.volatile_ || props.ordering.isMonotonicOrStronger then .readWrite else .write
  | .mlir__constant, _ | .mlir__poison, _ | .mlir__undef, _ | .mlir__zero, _
  | .mlir__addressof, _
  | .and, _ | .or, _ | .xor, _
  | .add, _ | .sub, _ | .mul, _
  | .sdiv, _ | .udiv, _ | .srem, _ | .urem, _
  | .shl, _ | .lshr, _ | .ashr, _
  | .intr__ctlz, _ | .intr__cttz, _ | .intr__ctpop, _
  | .intr__bswap, _ | .intr__bitreverse, _
  | .intr__fshl, _ | .intr__fshr, _
  | .icmp, _ | .select, _
  | .trunc, _ | .sext, _ | .zext, _
  | .getelementptr, _ | .insertelement, _ | .insertvalue, _ | .extractvalue, _
  | .br, _ | .cond_br, _ | .switch, _ | .return, _
  | .freeze, _ | .bitcast, _ | .bitextract, _ | .bitinsert, _
  | .inttoptr, _ | .ptrtoint, _
  | .intr__smax, _ | .intr__smin, _ | .intr__umax, _ | .intr__umin, _
  | .intr__scmp, _ | .intr__ucmp, _
  | .intr__abs, _
  | .intr__vector__reduce__or, _
  | .intr__vscale, _
  | .intr__sadd__sat, _ | .intr__uadd__sat, _
  | .intr__ssub__sat, _ | .intr__usub__sat, _
  | .intr__sshl__sat, _ | .intr__ushl__sat, _
  | .intr__smulh, _ | .intr__umulh, _
  | .intr__sadd__with__overflow, _ | .intr__uadd__with__overflow, _
  | .intr__ssub__with__overflow, _ | .intr__usub__with__overflow, _
  | .intr__smul__with__overflow, _ | .intr__umul__with__overflow, _
  | .fadd, _ | .fsub, _ | .fmul, _ | .fdiv, _ | .frem, _
  | .fneg, _ | .fcmp, _ | .sitofp, _ | .uitofp, _ | .fptosi, _ | .fptoui, _
  | .fpext, _ | .intr__fmuladd, _ | .intr__fabs, _ => .none
  -- For everything else: be conservative!
  | _, _ => .unknown

@[single_eq]
def Llvm.isCommutative : Llvm → Bool
  | .add | .mul | .and | .or | .xor
  | .intr__smax | .intr__smin | .intr__umax | .intr__umin
  | .intr__sadd__sat | .intr__uadd__sat
  | .intr__smulh | .intr__umulh
  | .fadd | .fmul => true
  | _ => false

@[single_eq]
def Llvm.isConstantLike (op : Llvm) : Bool :=
  match op with
  | .mlir__constant | .mlir__poison | .mlir__undef | .mlir__zero | .mlir__addressof => true
  | _ => false

@[single_eq]
def Llvm.isIsolatedFromAbove (op : Llvm) : Bool :=
  match op with
  | .mlir__global | .mlir__alias | .func | .comdat => true
  | _ => false

/-- As in MLIR, a `llvm.comdat` is a symbol table for the selectors it lists. -/
@[single_eq]
def Llvm.isSymbolTable (op : Llvm) : Bool :=
  match op with
  | .comdat => true
  | _ => false

/-- A `llvm.comdat` body only lists selectors, so it ends without a terminator. -/
@[single_eq]
def Llvm.hasNoTerminator (op : Llvm) (_index : Nat) : Bool :=
  match op with
  | .comdat => true
  | _ => false

def Llvm.hasSSADominance (_op : Llvm) (_index : Nat) : Bool :=
  true

@[single_eq, is_terminator]
def Llvm.isTerminator (op : Llvm) : Bool :=
  match op with
  | .br | .cond_br | .switch | .return | .unreachable => true
  | _ => false

#generate_dialect Llvm

/-- Operations whose result is poison whenever any operand is poison. -/
@[single_eq]
def Llvm.propagatesPoison : Llvm → Bool
  | .and | .or | .xor | .add | .sub | .mul | .sdiv | .udiv | .srem | .urem
  | .shl | .lshr | .ashr | .icmp | .trunc | .sext | .zext | .bitcast
  | .inttoptr | .ptrtoint
  | .intr__ctlz | .intr__cttz | .intr__ctpop | .intr__bswap
  | .intr__bitreverse | .intr__fshl | .intr__fshr
  | .intr__smax | .intr__smin | .intr__umax | .intr__umin | .intr__abs
  | .intr__scmp | .intr__ucmp
  | .intr__vector__reduce__or
  | .intr__sadd__sat | .intr__uadd__sat | .intr__ssub__sat | .intr__usub__sat
  | .intr__sshl__sat | .intr__ushl__sat
  | .intr__smulh | .intr__umulh
  | .fadd | .fsub | .fmul | .fdiv | .frem
  | .fneg | .fcmp | .sitofp | .uitofp | .fptosi | .fptoui | .fpext
  | .intr__fmuladd | .intr__fabs => true
  -- Aggregate poison cannot yet be represented by `RuntimeValue`.
  | .intr__sadd__with__overflow | .intr__uadd__with__overflow
  | .intr__ssub__with__overflow | .intr__usub__with__overflow
  | .intr__smul__with__overflow | .intr__umul__with__overflow
  | .mlir__constant | .mlir__poison | .mlir__undef | .mlir__zero | .mlir__global | .mlir__alias
  | .mlir__addressof
  | .select | .br | .cond_br | .switch | .unreachable | .fence | .alloca | .load | .store
  | .intr__lifetime__start | .intr__lifetime__end | .intr__assume
  | .intr__vastart | .intr__vaend | .va_arg
  | .intr__memset | .intr__memcpy | .intr__memmove
  | .insertelement
  | .intr__vscale
  | .getelementptr | .insertvalue | .extractvalue | .call | .call_intrinsic | .return
  | .func
  | .module_flags
  | .comdat | .comdat_selector
  | .freeze | .bitextract | .bitinsert => false

@[single_eq]
def Llvm.tryFold (op : Llvm) (_properties : Llvm.propertiesOf op)
    (_resultTypes : Array TypeAttr) (constantOperands : Array (Option RuntimeValue)) :
    Option (Array FoldDecision) :=
  match op, constantOperands.toList with
  | .add, [_, some (.int _ (.val bits))] =>
    if bits = 0 then some #[.useOperand 0] else none
  | _, _ => none

instance : IsOpCode Llvm where
  fromName := Llvm.fromName
  name := Llvm.name
  propertiesOf := Llvm.propertiesOf
  fromAttrDict := Llvm.fromAttrDict
  toAttrDict := Llvm.toAttrDict

@[single_eq]
def Llvm.symbolInterface? (op : Llvm) : Option (SymbolOpInterface (Llvm.propertiesOf op)) :=
  match op with
  | .func | .mlir__global | .mlir__alias | .comdat | .comdat_selector =>
    some { getSymName := fun props => some props.sym_name }
  | _ => none

@[single_eq]
def Llvm.functionInterface? (op : Llvm) : Option (FunctionOpInterface (Llvm.propertiesOf op)) :=
  match op with
  | .func =>
    some
      { getFunctionType := fun props => props.function_type
        setFunctionType := fun props functionType =>
          { props with function_type := functionType } }
  | _ => none

/--
`llvm.call` calls the function it names, or else the one its first operand points to. The arguments
are the first operand segment, without the callee pointer of an indirect call; the rest are operand
bundle operands.
-/
def Llvm.callInterface : CallOpInterface LLVMCallProperties where
  getCallableForCallee? props operands :=
    match props.callee with
    | some callee => some (.symbol callee)
    | none => operands[0]?.map .value
  getArgOperands props operands :=
    let numOperands :=
      match props.extra.entries.find? (fun (k, _) => k == "operandSegmentSizes".toUTF8) with
      | some (_, .denseArrayAttr sizes) => sizes.values[0]?.map Int.toNat
      | _ => none
    let operands := operands.extract 0 (numOperands.getD operands.size)
    if props.callee.isSome then operands else operands.extract 1

@[single_eq]
def Llvm.callOpInterface? (op : Llvm) : Option (CallOpInterface (Llvm.propertiesOf op)) :=
  match op with
  | .call => some Llvm.callInterface
  | _ => none

/--
A switch forwards its operands as a segmented branch whose segments are its key, the operands of its
default destination, and the operands of each case.
-/
private def Llvm.getSwitchSuccessorOperands?
    (props : LLVMSwitchProperties) (operands : Array ValuePtr)
    (successorIndex : Nat) : Option SuccessorOperands := do
  let defaultCount ← props.operandSegmentSizes.values[1]?
  BranchOpInterface.getSegmentedSuccessorOperands? 1
    (#[1, defaultCount] ++ props.case_operand_segments.values) operands successorIndex

private def Llvm.getSwitchSuccessorIndexForOperands?
    (props : LLVMSwitchProperties) (operands : Array (Option RuntimeValue)) :
    Option Nat := do
  let some (.int bitwidth (.val value)) ← operands[0]? | none
  let caseValues ← props.caseValues? bitwidth
  let key := value.toNat
  for i in [0:caseValues.bits.size] do
    if key = caseValues.bits[i]! then
      return i + 1
  some 0

@[single_eq]
def Llvm.unconditionalBranch? (op : Llvm) (props : Llvm.propertiesOf op) :
    Option (OpKind Llvm) :=
  match op with
  | .br => some ⟨.br, props⟩
  -- Removing a successor can change loop structure; conservatively drop loop annotations.
  | .cond_br | .switch => some ⟨.br, { loop_annotation := none }⟩
  | _ => none

@[single_eq]
def Llvm.branchOpInterface? (op : Llvm) : Option (BranchOpInterface (Llvm.propertiesOf op)) :=
  match op with
  | .br =>
    some {
      getSuccessorOperandsImpl? := fun _ operands successorIndex => do
        guard (successorIndex = 0)
        some { forwardedOperands := operands }
      getSuccessorIndexForOperandsImpl? := fun _ _ => some 0
    }
  | .cond_br =>
    some {
      getSuccessorOperandsImpl? := fun props operands successorIndex =>
        BranchOpInterface.getSegmentedSuccessorOperands?
          1 props.operandSegmentSizes.values operands successorIndex
      getSuccessorIndexForOperandsImpl? := fun _ operands => do
        let some (.int _ (.val condition)) ← operands[0]? | none
        some (BranchOpInterface.getConditionalSuccessorIndex (condition ≠ 0))
    }
  | .switch =>
    some {
      getSuccessorOperandsImpl? := Llvm.getSwitchSuccessorOperands?
      getSuccessorIndexForOperandsImpl? := Llvm.getSwitchSuccessorIndexForOperands?
    }
  | _ => none

/--
  The alignment an `llvm.load` or `llvm.store` of a value of `type` requires:
  its `alignment` attribute, or, when the attribute is absent, which the parser
  records as `0`, the ABI alignment of `type` under `layout`, as in LLVM. A
  type the layout does not know requires none.
-/
def Llvm.accessAlignment (layout : DataLayout) (alignment : IntegerAttr) (type : Attribute) : Nat :=
  if alignment.value ≠ 0 then alignment.value.toNat
  else (layout.getTypeABIAlignment type).getD 1

/-- The type of a value an `llvm.store` can store, for the data layout. -/
def RuntimeValue.storedType : RuntimeValue → Option Attribute
  | .int bw _ => some (.integerType (IntegerType.signless bw))
  | .byte bw _ => some (.byteType ⟨bw⟩)
  | .addr _ => some (.llvmPointerType .mk)
  | .vec bw lanes =>
    some (.vectorType { shape := #[lanes.size], elementType := .integerType (IntegerType.signless bw) })
  | _ => none

/-- Whether `n` is a valid LLVM alignment: a strictly positive power of two. -/
def isValidLLVMAlignment (n : Int) : Bool :=
  decide (0 < n) && (n.toNat &&& (n.toNat - 1)) == 0

/-- The largest alignment LLVM accepts, its `Value::MaximumAlignment`. -/
def maximumLLVMAlignment : Int := 2 ^ 32

/-- Check an `llvm.return` against its enclosing `llvm.func`'s declared results. -/
def OperationPtr.verifyLLVMFuncReturnTypes {OpInfo : Type} [IsOpCode OpInfo]
    [HasDialect OpInfo Llvm] (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) (funcOp : OperationPtr) : Except String PUnit := do
  let props : Llvm.propertiesOf .func := funcOp.getProperties! ctx.raw Llvm.func
  let functionType := props.function_type
  -- A single `llvm.void` result corresponds to no return operands.
  let outputs := match functionType.outputs with
    | #[.llvmVoidType _] => #[]
    | outputs => outputs
  if op.getNumOperands ctx.raw opIn ≠ outputs.size then
    throw s!"Expected llvm.return to have {outputs.size} operand(s)"
  let opTypes := op.getOperandTypes! ctx.raw
  for i in [0:outputs.size] do
    if !Attribute.branchArgCompatible (opTypes[i]!).val outputs[i]! then
      throw s!"llvm.return operand {i} type does not match the function's declared result type"

/-- Check an `llvm.return` against its `llvm.mlir.global`'s `global_type`. -/
def OperationPtr.verifyLLVMGlobalReturnTypes {OpInfo : Type} [IsOpCode OpInfo]
    [HasDialect OpInfo Llvm] (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) (globalOp : OperationPtr) : Except String PUnit := do
  let globalType :=
    (globalOp.getProperties! ctx.raw Llvm.mlir__global).global_type
  if op.getNumOperands ctx.raw opIn ≠ 1 then
    throw "Expected llvm.return in llvm.mlir.global to have 1 operand"
  let opTypes := op.getOperandTypes! ctx.raw
  if (opTypes[0]!).val ≠ globalType.val then
    throw "llvm.return operand type does not match the global's declared global_type"

def OperationPtr.verifyLLVMAliasReturnTypes {OpInfo : Type} [IsOpCode OpInfo]
    (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  if op.getNumOperands ctx.raw opIn ≠ 1 then
    throw "Expected llvm.return in llvm.mlir.alias to have 1 operand"
  let .llvmPointerType _ := ((op.getOperandTypes! ctx.raw)[0]!).val
    | throw "llvm.mlir.alias initializer region must always return a pointer"

/--
Check an `llvm.return`'s operands against its enclosing `llvm.func`,
`llvm.mlir.global` or `llvm.mlir.alias`.
-/
def OperationPtr.verifyLLVMReturnTypes {OpInfo : Type} [IsOpCode OpInfo]
    [HasDialect OpInfo Llvm] (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  let enclosingOp ← op.getEnclosingFunctionOp ctx "llvm.return"
  let badEnclosure : Except String PUnit :=
    throw "Expected llvm.return to be enclosed by llvm.func, llvm.mlir.global or llvm.mlir.alias"
  match toDialect? Llvm (enclosingOp.getOpType! ctx.raw) with
  | some .func => op.verifyLLVMFuncReturnTypes ctx opIn enclosingOp
  | some .mlir__global => op.verifyLLVMGlobalReturnTypes ctx opIn enclosingOp
  | some .mlir__alias => op.verifyLLVMAliasReturnTypes ctx opIn
  | _ => badEnclosure

def OperationPtr.verifyLLVMShift {OpInfo : Type} [IsOpCode OpInfo]
    (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  op.verifyPlainOpCounts ctx opIn 2 1
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  ((op.getOperand! ctx.raw 0).getType! ctx.raw).verifyIntegerOrByteType
    s!"{instrName}: Expected operand 0 to have integer or byte type"
  ((op.getOperand! ctx.raw 1).getType! ctx.raw).verifyIntegerType
    s!"{instrName}: Expected operand 1 to have integer type"
  op.verifyResultTypeMatches ctx ((op.getOperand! ctx.raw 0).getType! ctx.raw)
    s!"{instrName}: Expected result type to match first operand type"

def OperationPtr.verifyLLVMICmp {OpInfo : Type} [IsOpCode OpInfo]
    (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  op.verifyPlainOpCounts ctx opIn 2 1
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  -- `llvm.icmp` also compares pointers.
  ((op.getOperand! ctx.raw 0).getType! ctx.raw).verifyIntegerOrPointerType
    s!"{instrName}: Expected operand 0 to have integer or pointer type"
  ((op.getOperand! ctx.raw 1).getType! ctx.raw).verifyIntegerOrPointerType
    s!"{instrName}: Expected operand 1 to have integer or pointer type"
  let _ ← op.verifyOperandTypesMatch ctx 0 1
    s!"{instrName}: Expected operands to have the same type"
  ((op.getResult 0).getType! ctx.raw).verifyI1 s!"{instrName}: Expected i1 result"

/--
`llvm.intr.scmp` and `llvm.intr.ucmp` compare two integers of the same type. The result is an
integer of any width that can hold `-1`, `0`, and `1`, so at least `i2`.
-/
def OperationPtr.verifyLLVMThreeWayCmp {OpInfo : Type} [IsOpCode OpInfo]
    (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  op.verifyPlainOpCounts ctx opIn 2 1
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  ((op.getOperand! ctx.raw 0).getType! ctx.raw).verifyIntegerType
    s!"{instrName}: Expected operand 0 to have integer type"
  ((op.getOperand! ctx.raw 1).getType! ctx.raw).verifyIntegerType
    s!"{instrName}: Expected operand 1 to have integer type"
  let _ ← op.verifyOperandTypesMatch ctx 0 1
    s!"{instrName}: Expected operands to have the same type"
  let .integerType resultType := ((op.getResult 0).getType! ctx.raw).val
    | throw s!"{instrName}: Expected integer result type"
  if resultType.bitwidth < 2 then
    throw s!"{instrName}: Expected result type to be at least i2"

/-- The properties of a memory intrinsic, whichever of the three it is. -/
@[single_eq]
private def memIntrinsicProperties {OpInfo : Type} [IsOpCode OpInfo]
    [HasDialect OpInfo Llvm] (opType : Llvm) (op : OperationPtr)
    (ctx : WfIRContext OpInfo) : Option LLVMMemIntrinsicProperties :=
  match opType with
  | .intr__memset => some (op.getProperties! ctx.raw Llvm.intr__memset)
  | .intr__memcpy => some (op.getProperties! ctx.raw Llvm.intr__memcpy)
  | .intr__memmove => some (op.getProperties! ctx.raw Llvm.intr__memmove)
  | _ => none

def TypeAttr.verifyLLVMVectorType (ty : TypeAttr) (errMsg : String) :
    Except String VectorType := do
  let .vectorType vectorType := ty.val
    | throw errMsg
  let #[_] := vectorType.shape
    | throw "Expected a one-dimensional vector"
  let validElementType := match vectorType.elementType with
    | .integerType _ | .llvmPointerType _ | .byteType _ => true
    | .floatType type => #[FloatType.bf16, FloatType.f16, FloatType.f32, FloatType.f64].contains type
    | _ => false
  if !validElementType then
    throw s!"Expected an LLVM-compatible vector element type, but got {vectorType.elementType}"
  return vectorType

def OperationPtr.verifyLLVMArithWithOverflow {OpInfo : Type} [IsOpCode OpInfo]
    (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  op.verifyPlainOpCounts ctx opIn 2 1
  for i in [0:2] do
    let type := ((op.getOperand! ctx.raw i).getType! ctx.raw).val
    let typeError := s!"operand #{i} must be a signless integer or a one-dimensional vector of signless integers"
    let elementType ← match type with
      | .vectorType vec => do
        let #[size] := vec.shape | throw typeError
        if size = 0 then
          throw s!"operand #{i} vector must have at least one element"
        pure vec.elementType
      | _ => pure type
    let .integerType intType := elementType
      | throw typeError
    if intType.signedness != .signless then
      throw typeError
    -- LangRef's integer type range also applies to vector elements.
    if intType.bitwidth = 0 ∨ intType.bitwidth > 2 ^ 23 then
      throw s!"operand #{i} integer bit width must be between 1 and 8388608"
  let operandType ← op.verifyOperandTypesMatch ctx 0 1
    "requires the same type for both operands"
  let i1 := Attribute.integerType (IntegerType.signless 1)
  let overflowType := match operandType.val with
    | .vectorType vec => Attribute.vectorType { vec with elementType := i1 }
    | _ => i1
  let resultType := Attribute.llvmStructType ⟨none, false, #[operandType.val, overflowType]⟩
  if ((op.getResult 0).getType! ctx.raw).val != resultType then
    throw s!"result #0 must be {resultType}"

/-- Whether the attribute represents an LLVM struct as text rather than parsed fields. -/
@[single_eq]
private def isOpaqueLLVMStruct : Attribute → Bool
  | .unregisteredAttr attr => attr.isType && attr.value.startsWith "!llvm.struct"
  | _ => false

/--
  Compare aggregate element types using their known structure. An opaque struct
  or unresolved reference may match another struct, but cannot match a scalar
  or array.
-/
private partial def aggregateElementTypesMatch : Attribute → Attribute → Bool
  | .llvmArrayType lhs, .llvmArrayType rhs =>
    lhs.size = rhs.size && aggregateElementTypesMatch lhs.type rhs.type
  | .llvmStructType lhs, .llvmStructType rhs =>
    lhs.name = rhs.name && lhs.packed = rhs.packed && lhs.body.size = rhs.body.size &&
      (lhs.body.zip rhs.body).all (fun (l, r) => aggregateElementTypesMatch l r)
  | lhs, rhs =>
    if isOpaqueLLVMStruct lhs then
      isOpaqueLLVMStruct rhs || (rhs matches .llvmStructType _)
    else if isOpaqueLLVMStruct rhs then
      lhs matches .llvmStructType _
    else
      lhs = rhs

/--
  Walk `position` through an aggregate type, as MLIR does for `insertvalue` and
  `extractvalue`, and return the element type it reaches. Arrays and structs with
  a body are modelled, so their indices and element types are checked. Opaque
  structs and references to identified structs are kept unregistered, so the walk
  stops at one with indices left and returns `none`. When the position is fully
  resolved, return the reached type even if it contains unresolved references;
  `aggregateElementTypesMatch` checks its known structure.
-/
def Llvm.verifyAggregatePosition (containerType : TypeAttr) (position : DenseArrayAttr) :
    Except String (Option Attribute) := do
  let isAggregate : Attribute → Bool
    | .llvmArrayType _ | .llvmStructType _ => true
    | attr => isOpaqueLLVMStruct attr
  if position.elementType.bitwidth ≠ 64 then
    throw "Expected 'position' to be an i64 dense array attribute"
  if !isAggregate containerType.val then
    throw s!"Expected an aggregate container, but got {containerType}"
  for index in position.values do
    if index < 0 then
      throw s!"position out of bounds: {index}"
  let mut current := containerType.val
  for index in position.values do
    match current with
    | .llvmArrayType arrType =>
      if index ≥ arrType.size then
        throw s!"position out of bounds: {index}"
      current := arrType.type
    | .llvmStructType structType =>
      let some field := structType.body[index.toNat]?
        | throw s!"position out of bounds: {index}"
      current := field
    | _ =>
      if isOpaqueLLVMStruct current then return none
      throw s!"Expected LLVM IR structure/array type, got: {current}"
  return some current

/--
  Check the type path of a GEP, requiring every struct index to be a constant
  within the field list. The first index steps over whole objects, and array
  and vector indices need not be in bounds. As with `verifyAggregatePosition`,
  stop when an opaque struct or unresolved reference hides the remaining path.
-/
private def Llvm.verifyGEPIndices (elemType : TypeAttr) (indices : DenseArrayAttr) :
    Except String PUnit := do
  let mut current := elemType.val
  for pos in [1:indices.values.size] do
    let index := indices.values[pos]!
    match current with
    | .llvmStructType structType =>
      if index = -2147483648 then
        throw s!"expected index {pos} indexing a struct to be constant"
      if index < 0 then
        throw s!"index {pos} indexing a struct is out of bounds"
      let some field := structType.body[index.toNat]?
        | throw s!"index {pos} indexing a struct is out of bounds"
      current := field
    | .llvmArrayType arrayType => current := arrayType.type
    | .vectorType vectorType => current := vectorType.elementType
    | _ =>
      if isOpaqueLLVMStruct current then return ()
      throw s!"type {current} cannot be indexed (index #{pos})"

/--
Checks the atomic part of an `llvm.load` or `llvm.store`, as MLIR does: an atomic access needs an
alignment, a value of an integer, floating-point or pointer type whose size is a power of two of at
least 8 bits, and an ordering other than those in `unsupported`; a non-atomic access cannot have a
`syncscope`. MLIR asks for an `alignment` attribute to be present, while here a missing one reads
as 0, so an alignment of 0 is rejected.
-/
def Llvm.verifyAtomicAccess (opName : String) (ordering : Data.LLVM.AtomicOrdering)
    (alignment : IntegerAttr) (syncscope : Option StringAttr) (valueType : TypeAttr)
    (unsupported : List Data.LLVM.AtomicOrdering) : Except String Unit := do
  if ordering = .not_atomic then
    if syncscope.isSome then
      throw s!"'{opName}' op expected syncscope to be null for non-atomic access"
    return
  let size? := match valueType.val with
    | .integerType _ | .floatType _ | .llvmPointerType _ => Attribute.bitwidthOfType valueType.val
    | _ => none
  let some size := size?
    | throw s!"'{opName}' op unsupported type {valueType} for atomic access"
  if size < 8 || size &&& (size - 1) ≠ 0 then  -- under 8 bits, or not a power of two
    throw s!"'{opName}' op unsupported type {valueType} for atomic access"
  if ordering ∈ unsupported then
    throw s!"'{opName}' op unsupported ordering '{ordering}'"
  if alignment.value = 0 then
    throw s!"'{opName}' op expected alignment for atomic access"

/--
  If `vscale_range` attribute is present, both bounds must be powers of two, 
  the minimum must be positive, and not greater than the maximum (`0` means unbounded).
    The bounds are unsigned.
-/
def Llvm.verifyVScaleRange (extra : DictionaryAttr) : Except String Unit := do
  let some (_, attr) := extra.entries.find? (fun (k, _) => k == "vscale_range".toUTF8)
    | pure ()
  let .vscaleRangeAttr range := attr
    | throw s!"llvm.func: expected 'vscale_range' to be a vscale range attribute, but got {attr}"
  let min := (BitVec.ofInt 32 range.minRange.value).toNat
  let max := (BitVec.ofInt 32 range.maxRange.value).toNat
  if min = 0 then
    throw "llvm.func: 'vscale_range' minimum must be greater than 0"
  if ¬ min.isPowerOfTwo then
    throw "llvm.func: 'vscale_range' minimum must be power-of-two value"
  if max ≠ 0 then
    if min > max then
      throw "llvm.func: 'vscale_range' minimum cannot be greater than maximum"
    if ¬ max.isPowerOfTwo then
      throw "llvm.func: 'vscale_range' maximum must be power-of-two value"

/--
Verify the local invariants of an `llvm` operation in any operation-info type
containing the `llvm` dialect.
-/
@[single_eq]
def Llvm.verifyLocalInvariants {OpInfo : Type} [IsOpCode OpInfo]
    [HasDialect OpInfo Llvm] (opType : Llvm) (op : OperationPtr)
    (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  match opType with
  | .mlir__constant => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 0 1
    let resultType := ((op.getResult 0).getType! ctx.raw).val
    match (op.getProperties! ctx.raw Llvm.mlir__constant).value with
    | .integer intAttr =>
      match resultType with
      | .integerType intType =>
        if intType ≠ intAttr.type then
          throw s!"llvm.mlir.constant: attribute and type have different integer types: i{intAttr.type.bitwidth} vs. i{intType.bitwidth}"
        op.verifyNormalizedIntegerAttr ctx opIn intAttr
      | _ => throw "llvm.mlir.constant: Expected integer result type for an integer constant"
    | .float floatAttr =>
      match resultType with
      | .floatType floatType =>
        if floatType.bitwidth ≠ floatAttr.type.bitwidth then
          throw s!"llvm.mlir.constant: Expected float result type with bitwidth {floatAttr.type.bitwidth}"
        /- MLIR checks only the width, but a constant of one type cannot be read as another. -/
        if floatType ≠ floatAttr.type then
          throw s!"llvm.mlir.constant: Expected float result type {floatAttr.type}"
      | .integerType intType =>
        if intType.bitwidth ≠ floatAttr.type.bitwidth then
          throw s!"llvm.mlir.constant: Expected integer result type with bitwidth {floatAttr.type.bitwidth}"
      | _ => throw "llvm.mlir.constant: Expected float or integer result type for a float constant"
    | .dense denseAttr =>
      match resultType with
      | .llvmArrayType { type := .llvmArrayType _, .. } => pure ()
      | .llvmArrayType arrType =>
        match denseElementsElementType? denseAttr.type with
        | some elemType =>
          let baseType := toString arrType.type
          if elemType ≠ baseType then
            throw s!"llvm.mlir.constant: dense elements type '{elemType}' does not match array element type '{baseType}'"
        | none => pure ()
      | .vectorType vecType =>
        match denseElementsElementType? denseAttr.type with
        | some elemType =>
          let baseType := toString vecType.elementType
          if elemType ≠ baseType then
            throw s!"llvm.mlir.constant: dense elements type '{elemType}' does not match vector element type '{baseType}'"
        | none => pure ()
      | _ =>
        throw "llvm.mlir.constant: Expected array or vector result type for a dense elements constant"
    | .string stringAttr =>
      match resultType with
      | .llvmArrayType arrType =>
        if arrType.type ≠ .integerType (IntegerType.signless 8) then
          throw "llvm.mlir.constant: Expected array<N x i8> result type for a string constant"
        if stringAttr.value.size ≠ arrType.size then
          throw s!"llvm.mlir.constant: string length {stringAttr.value.size} does not match declared array size {arrType.size}"
      | _ => throw "llvm.mlir.constant: Expected array result type for a string constant"
      pure ()
  | .mlir__poison | .mlir__undef => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 0 1
    pure ()
  | .mlir__global => do
    op.verifyOpCounts ctx opIn 0 0 1 0
    let properties := op.getProperties! ctx.raw Llvm.mlir__global
    if let some alignment := properties.alignment then
      if alignment.type.bitwidth ≠ 64 then
        throw "'alignment' must be a 64-bit integer attribute"
      if !isValidLLVMAlignment alignment.value then
        throw "alignment attribute is not a power of 2"
      if alignment.value > maximumLLVMAlignment then
        throw "alignment attribute exceeds the largest alignment LLVM supports, 2^32"
    if properties.addr_space.type.bitwidth ≠ 32 then
      throw "'addr_space' must be a 32-bit signless integer attribute"
    if let some value := properties.value then
      let body := op.getRegion! ctx.raw 0
      if (body.getFirstBlock! ctx.raw).isSome then
        throw "cannot have both initializer value and region"
      if properties.linkage.value == "common" && value.isKnownNonZero then
        throw "expected zero value for 'common' linkage"
    pure ()
  | .mlir__alias => do
    op.verifyOpCounts ctx opIn 0 0 1 0
    let properties := op.getProperties! ctx.raw Llvm.mlir__alias
    let isStorageType : Attribute → Bool
      | .llvmVoidType _ => false
      | .unregisteredAttr attr =>
        !["!llvm.token", "!llvm.metadata", "!llvm.label"].contains attr.value
      | _ => true
    if !properties.alias_type.val.isLLVMCompatibleType || !isStorageType properties.alias_type.val then
      throw "expects type to be a valid element type for an LLVM global alias"
    let block ← (op.getRegion! ctx.raw 0).getSingleBlock ctx
      "initializer region must have exactly one block"
    block.verifyImplicitTerminator ctx Llvm.return
    let allowed := ["private", "internal", "linkonce", "weak", "linkonce_odr", "weak_odr",
      "external", "available_externally"]
    if !allowed.contains properties.linkage.value then
      throw s!"'{properties.linkage.value}' linkage not supported in aliases, available options: \
        private, internal, linkonce, weak, linkonce_odr, weak_odr, external or available_externally"
  | .mlir__zero => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 0 1
    let resultType := (op.getResult 0).getType! ctx.raw
    match resultType.val with
    | .llvmVoidType _ | .llvmFunctionType _ =>
      throw "llvm.mlir.zero: Expected result to have a type with a zero value"
    | _ => pure ()
  | .intr__memset | .intr__memcpy | .intr__memmove => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 3 0
    let pointerOperands := if opType = .intr__memset then 1 else 2
    for i in [0:pointerOperands] do
      let operandType := (op.getOperand! ctx.raw i).getType! ctx.raw
      let .llvmPointerType _ := operandType.val
        | throw s!"Expected operand {i} to have !llvm.ptr type"
    if opType = .intr__memset then
      let byteType := (op.getOperand! ctx.raw 1).getType! ctx.raw
      let .integerType byteType := byteType.val
        | throw "operand #1 must be 8-bit signless integer"
      if byteType.bitwidth ≠ 8 then
        throw s!"operand #1 must be 8-bit signless integer, but got i{byteType.bitwidth}"
    let lengthType := (op.getOperand! ctx.raw 2).getType! ctx.raw
    let .integerType _ := lengthType.val
      | throw "Expected operand 2 to have integer type"
    /- One entry per operand and per result. MLIR accepts any length here. -/
    let some props := memIntrinsicProperties opType op ctx
      | throw "Expected a memory intrinsic"
    if let some argAttrs := props.arg_attrs then
      let expected := op.getNumOperands ctx.raw opIn
      if argAttrs.value.size ≠ expected then
        throw s!"Expected {expected} 'arg_attrs' entries, but got {argAttrs.value.size}"
    if let some resAttrs := props.res_attrs then
      let expected := op.getNumResults ctx.raw opIn
      if resAttrs.value.size ≠ expected then
        throw s!"Expected {expected} 'res_attrs' entries, but got {resAttrs.value.size}"
    pure ()
  | .intr__lifetime__start | .intr__lifetime__end => do
    op.verifyPlainOpCounts ctx opIn 1 0
    let operandType := (op.getOperand! ctx.raw 0).getType! ctx.raw
    let .llvmPointerType _ := operandType.val
      | throw "Expected operand 0 to have !llvm.ptr type"
    pure ()
  | .intr__vastart | .intr__vaend | .va_arg => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyLLVMCompatibleTypes ctx opIn
    let results := if opType = .va_arg then 1 else 0
    op.verifyPlainOpCounts ctx opIn 1 results
    let operandType := (op.getOperand! ctx.raw 0).getType! ctx.raw
    let .llvmPointerType _ := operandType.val
      | throw "Expected operand 0 to have !llvm.ptr type"
    pure ()
  | .intr__assume => do
    op.checkIsNonNullIntegerType ctx opIn
    let props := op.getProperties! ctx.raw Llvm.intr__assume
    let bundleOperands ← verifyOperandBundles props.op_bundle_sizes props.op_bundle_tags
    let numOperands := op.getNumOperands ctx.raw opIn
    if numOperands ≠ 1 + bundleOperands then
      throw s!"Expected 1 condition and {bundleOperands} operand bundle \
        operand(s) per 'op_bundle_sizes', but got {numOperands} operand(s)"
    op.verifyPlainOpCounts ctx opIn numOperands 0
    ((op.getOperand! ctx.raw 0).getType! ctx.raw).verifyI1 "Expected i1 condition"
  | .inttoptr | .ptrtoint => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 1 1
    let operandType := (op.getOperand! ctx.raw 0).getType! ctx.raw
    let resultType := (op.getResult 0).getType! ctx.raw
    let (fromType, toType) := if opType = .ptrtoint then
      (operandType, resultType)
    else
      (resultType, operandType)
    let .llvmPointerType _ := fromType.val
      | throw s!"llvm.{if opType = .ptrtoint then "ptrtoint" else "inttoptr"}: \
        Expected the pointer side to have !llvm.ptr type"
    let .integerType _ := toType.val
      | throw s!"llvm.{if opType = .ptrtoint then "ptrtoint" else "inttoptr"}: \
        Expected the integer side to have integer type"
    pure ()
  | .mlir__addressof => do
    op.verifyPlainOpCounts ctx opIn 0 1
    let resultType := (op.getResult 0).getType! ctx.raw
    let .llvmPointerType _ := resultType.val
      | throw "Expected result to have !llvm.ptr type"
    pure ()
  | .and | .or | .xor | .intr__smax | .intr__smin
  | .intr__umax | .intr__umin | .add | .sub | .ashr | .mul | .sdiv | .udiv
  | .srem | .urem | .intr__sadd__sat | .intr__uadd__sat
  | .intr__ssub__sat | .intr__usub__sat | .intr__sshl__sat | .intr__ushl__sat
  | .intr__smulh | .intr__umulh => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyIntegerBinop ctx opIn
    pure ()
  | .intr__sadd__with__overflow | .intr__uadd__with__overflow
  | .intr__ssub__with__overflow | .intr__usub__with__overflow
  | .intr__smul__with__overflow | .intr__umul__with__overflow =>
    op.verifyLLVMArithWithOverflow ctx opIn
  | .intr__scmp | .intr__ucmp => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyLLVMThreeWayCmp ctx opIn
  | .lshr | .shl => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyLLVMShift ctx opIn
    pure ()
  | .intr__abs => do
    op.checkIsNonNullIntegerType ctx opIn
    let _ ← op.verifyIntegerUnop ctx opIn
    pure ()
  | .intr__fshl | .intr__fshr => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyIntegerTernop ctx opIn
    pure ()
  | .intr__ctlz | .intr__cttz | .intr__ctpop | .intr__bitreverse => do
    op.checkIsNonNullIntegerType ctx opIn
    let _ ← op.verifyIntegerUnop ctx opIn
    pure ()
  | .intr__bswap => do
    op.checkIsNonNullIntegerType ctx opIn
    let operandType ← op.verifyIntegerUnop ctx opIn
    let .integerType intType := operandType.val
      | throw "llvm.intr.bswap: Expected operand 0 to have integer type"
    if intType.bitwidth ∉ [16, 32, 64] then
      throw "llvm.intr.bswap: bitwidth must be 16, 32, or 64"
    pure ()
  | .icmp => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyLLVMICmp ctx opIn
    pure ()
  | .select => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifySelectTypes ctx opIn
    pure ()
  | .trunc => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyTruncTypes ctx opIn true
    pure ()
  | .sext | .zext => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyIntegerExtTypes ctx opIn
    pure ()
  | .return => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyTerminatorCounts ctx opIn 0
    op.verifyLLVMReturnTypes ctx opIn
  | .unreachable => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 0 0
    pure ()
  | .br => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyUnconditionalBranch ctx opIn
  | .switch => do
    op.checkIsNonNullIntegerType ctx opIn
    let props := op.getProperties! ctx.raw Llvm.switch
    let caseSegments := props.case_operand_segments.values
    op.verifyTerminatorCounts ctx opIn (caseSegments.size + 1)
    let sizes ← op.verifyOperandSegmentSizes ctx opIn props.operandSegmentSizes 3
    if sizes[0]! ≠ 1 then
      throw s!"llvm.switch: expected a single value operand, got {sizes[0]!}"
    /- The default destination takes the second operand segment. -/
    let defaultDest := op.getSuccessor! ctx.raw 0
    if sizes[1]! ≠ defaultDest.getNumArguments! ctx.raw then
      throw s!"llvm.switch: default operand segment expected operand count \
        {defaultDest.getNumArguments! ctx.raw}, got {sizes[1]!}"
    op.verifyBranchSuccessorArgTypes ctx (1 : Nat) defaultDest "llvm.switch: default successor"
    /- `case_operand_segments` splits the third segment one group per case. -/
    let mut base := 1 + sizes[1]!
    for i in [0:caseSegments.size] do
      let count := caseSegments[i]!
      if count < 0 then
        throw s!"llvm.switch: case_operand_segments contains negative size {count}"
      let dest := op.getSuccessor! ctx.raw (i + 1)
      if count.toNat ≠ dest.getNumArguments! ctx.raw then
        throw s!"llvm.switch: case {i} operand segment expected operand count \
          {dest.getNumArguments! ctx.raw}, got {count.toNat}"
      op.verifyBranchSuccessorArgTypes ctx base dest s!"llvm.switch: case {i} successor"
      base := base + count.toNat
    if base ≠ 1 + sizes[1]! + sizes[2]! then
      throw s!"llvm.switch: case_operand_segments describes {base - 1 - sizes[1]!} case \
        operands, but operandSegmentSizes reserves {sizes[2]!}"
    let conditionType := (op.getOperandTypes! ctx.raw)[0]!
    let .integerType intType := conditionType.val
      | throw s!"llvm.switch: condition must be a signless integer, but got {conditionType}"
    /- One value per case, of the condition's type. -/
    let some caseValues := props.caseValues? intType.bitwidth
      | match props.case_values with
        | none => throw s!"llvm.switch: missing case_values for {caseSegments.size} case(s)"
        | some attr => throw s!"llvm.switch: expected case_values to be a tensor or vector of \
            {caseSegments.size} {intType} value(s), but got {attr}"
    /- Case values must be distinct at the condition's width, as in LLVM IR. Upstream MLIR
       accepts duplicates, but such a switch cannot be translated to LLVM IR. -/
    let mut seen : Std.HashSet Nat := {}
    for key in caseValues.bits do
      if seen.contains key then
        throw s!"llvm.switch: duplicate case value {(BitVec.ofNat caseValues.width key).toInt}"
      seen := seen.insert key
    if let some weights := props.branch_weights then
      if weights.values.size ≠ caseSegments.size + 1 then
        throw s!"llvm.switch: expected {caseSegments.size + 1} branch weight(s), one per \
          successor, but got {weights.values.size}"
  | .cond_br => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyTerminatorCounts ctx opIn 2
    let condType := (op.getOperandTypes! ctx.raw)[0]!
    if let .integerType intType := condType.val then
      if intType.bitwidth ≠ 1 then
        throw s!"'llvm.cond_br' op operand #0 must be of type i1, but got '{intType}'"
    else
      throw "'llvm.cond_br' op operand #0 must be of type i1"
    let weights := (op.getProperties! ctx.raw Llvm.cond_br).branch_weights
    if weights.values.size ≠ 2 && weights.values.size ≠ 0 then
      throw "Expected 0 or 2 branch weights"
    let sizes := (op.getProperties! ctx.raw Llvm.cond_br).operandSegmentSizes
    op.verifyCondBranchOperandSegmentSizes ctx opIn sizes 1
  | .alloca => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 1 1
    ((op.getResult 0).getType! ctx.raw).verifyLlvmPointerType
      "Expected the result to have !llvm.ptr type"
    let properties := op.getProperties! ctx.raw Llvm.alloca
    if properties.alignment.type.bitwidth ≠ 64 then
      throw "'llvm.alloca' op attribute 'alignment' failed to satisfy constraint: 64-bit integer attribute"
    pure ()
  | .load => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 1 1
    ((op.getOperand! ctx.raw 0).getType! ctx.raw).verifyLlvmPointerType
      "llvm.load: Expected operand 0 to have !llvm.ptr type"
    let properties := op.getProperties! ctx.raw Llvm.load
    if properties.alignment.type.bitwidth ≠ 64 then
      throw "'llvm.load' op attribute 'alignment' failed to satisfy constraint: 64-bit integer attribute"
    if properties.alignment.value ≠ 0 ∧ !isValidLLVMAlignment properties.alignment.value then
      throw "alignment attribute is not a power of 2"
    if properties.alignment.value > maximumLLVMAlignment then
      throw "alignment attribute exceeds the largest alignment LLVM supports, 2^32"
    let valueType := (op.getResult 0).getType! ctx.raw
    Llvm.verifyAtomicAccess "llvm.load" properties.ordering properties.alignment
      properties.syncscope valueType [.release, .acq_rel]
  | .store => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 2 0
    ((op.getOperand! ctx.raw 1).getType! ctx.raw).verifyLlvmPointerType
      "llvm.store: Expected operand 1 to have !llvm.ptr type"
    let properties := op.getProperties! ctx.raw Llvm.store
    if properties.alignment.type.bitwidth ≠ 64 then
      throw "'llvm.store' op attribute 'alignment' failed to satisfy constraint: 64-bit integer attribute"
    if properties.alignment.value ≠ 0 ∧ !isValidLLVMAlignment properties.alignment.value then
      throw "alignment attribute is not a power of 2"
    if properties.alignment.value > maximumLLVMAlignment then
      throw "alignment attribute exceeds the largest alignment LLVM supports, 2^32"
    let valueType := (op.getOperand! ctx.raw 0).getType! ctx.raw
    Llvm.verifyAtomicAccess "llvm.store" properties.ordering properties.alignment
      properties.syncscope valueType [.acquire, .acq_rel]
  | .insertelement => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 3 1
    let containerType := (op.getOperand! ctx.raw 0).getType! ctx.raw
    let vectorType ← containerType.verifyLLVMVectorType
      "Expected operand 0 to have an LLVM-compatible vector type"
    let valueType := (op.getOperand! ctx.raw 1).getType! ctx.raw
    if valueType.val != vectorType.elementType then
      throw s!"Expected operand 1 to have vector element type {vectorType.elementType}, but got {valueType}"
    ((op.getOperand! ctx.raw 2).getType! ctx.raw).verifyIntegerType
      "Expected operand 2 to have integer type"
    op.verifyResultTypeMatches ctx containerType "Expected the result to have the vector type"
  | .insertvalue => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 2 1
    let props := op.getProperties! ctx.raw Llvm.insertvalue
    let containerType := (op.getOperand! ctx.raw 0).getType! ctx.raw
    let valueType := (op.getOperand! ctx.raw 1).getType! ctx.raw
    op.verifyResultTypeMatches ctx containerType "Expected the result to have the container type"
    let elementType? ← Llvm.verifyAggregatePosition containerType props.position
    if let some elementType := elementType? then
      if !aggregateElementTypesMatch elementType valueType.val then
        throw s!"Type mismatch: cannot insert {valueType} into {containerType}"
  | .extractvalue => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 1 1
    let props := op.getProperties! ctx.raw Llvm.extractvalue
    let containerType := (op.getOperand! ctx.raw 0).getType! ctx.raw
    let resultType := (op.getResult 0).getType! ctx.raw
    let elementType? ← Llvm.verifyAggregatePosition containerType props.position
    if let some elementType := elementType? then
      if !aggregateElementTypesMatch elementType resultType.val then
        throw s!"Type mismatch: extracting from {containerType} should produce {elementType} \
          but this op returns {resultType}"
  | .comdat => do
    op.verifyOpCounts ctx opIn 0 0 1 0
    let block ← (op.getRegion! ctx.raw 0).getSingleBlock ctx
      "region should have exactly one block"
    if block.getNumArguments! ctx.raw ≠ 0 then
      throw "region should have no arguments"
  | .comdat_selector => do
    op.verifyPlainOpCounts ctx opIn 0 0
  | .fence => do
    op.verifyPlainOpCounts ctx opIn 0 0
    /- A fence orders other accesses, so the weaker orderings say nothing. -/
    let props := op.getProperties! ctx.raw Llvm.fence
    match props.ordering with
    | .acquire | .release | .acq_rel | .seq_cst => pure ()
    | _ => throw "llvm.fence: can be given only acquire, release, acq_rel and seq_cst orderings"
  | .intr__vector__reduce__or => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 1 1
    let operandType := (op.getOperand! ctx.raw 0).getType! ctx.raw
    let .vectorType vecType := operandType.val
      | throw "Expected operand 0 to have vector type"
    if vecType.shape.size ≠ 1 || vecType.shape[0]! = 0 then
      throw "Expected a nonempty one-dimensional vector"
    let .integerType _ := vecType.elementType
      | throw "Expected vector elements to have integer type"
    let resultType := (op.getResult 0).getType! ctx.raw
    if resultType.val ≠ vecType.elementType then
      throw "Expected result type to match vector element type"
    pure ()
  | .intr__vscale => do
    /- `llvm.vscale()` returns the `vscale` the program runs with, as any integer type. -/
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 0 1
    ((op.getResult 0).getType! ctx.raw).verifyIntegerType
      "Expected result to have integer type"
  | .getelementptr => do
    op.checkIsNonNullIntegerType ctx opIn
    let props := op.getProperties! ctx.raw Llvm.getelementptr
    let dynamicCount := props.rawConstantIndices.values.filter (· == -2147483648) |>.size
    if op.getNumOperands ctx.raw opIn ≠ 1 + dynamicCount then
      throw s!"Expected {1 + dynamicCount} operands"
    if op.getNumResults ctx.raw opIn ≠ 1 then
      throw "Expected 1 result"
    if op.getNumRegions ctx.raw opIn ≠ 0 then
      throw "Expected 0 regions"
    if op.getNumSuccessors ctx.raw opIn ≠ 0 then
      throw "Expected 0 successors"
    ((op.getOperand! ctx.raw 0).getType! ctx.raw).verifyLlvmPointerType
      "llvm.getelementptr: Expected operand 0 to have !llvm.ptr type"
    for i in [1:op.getNumOperands ctx.raw opIn] do
      ((op.getOperand! ctx.raw i).getType! ctx.raw).verifyIntegerType
        s!"llvm.getelementptr: Expected operand {i} to have integer type"
    (op.getResult 0).getType! ctx.raw |>.verifyLlvmPointerType
      "llvm.getelementptr: Expected result to have !llvm.ptr type"
    Llvm.verifyGEPIndices props.elem_type props.rawConstantIndices
  | .call_intrinsic => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyLLVMCompatibleTypes ctx opIn
    let props := op.getProperties! ctx.raw Llvm.call_intrinsic
    if !(String.fromUTF8? props.intrin.value).any (·.startsWith "llvm.") then
      throw "intrinsic name must start with 'llvm.'"
    if op.getNumResults ctx.raw opIn > 1 then
      throw "Expected at most 1 result"
    let sizes ← op.verifyOperandSegmentSizes ctx opIn props.operandSegmentSizes 2
    op.verifyPlainOpCounts ctx opIn (op.getNumOperands ctx.raw opIn) (op.getNumResults ctx.raw opIn)
    /- The second segment holds the operands of the bundles, which
       `op_bundle_sizes` splits again, one entry per bundle. -/
    let bundleOperands ← verifyOperandBundles props.op_bundle_sizes props.op_bundle_tags
    if bundleOperands ≠ sizes[1]! then
      throw s!"op_bundle_sizes describes {bundleOperands} operand(s), but \
        operandSegmentSizes reserves {sizes[1]!}"
  | .call => do
    op.checkIsNonNullIntegerType ctx opIn
    if op.getNumResults ctx.raw opIn > 1 then
      throw "Expected at most 1 result"
    if op.getNumRegions ctx.raw opIn ≠ 0 then
      throw "Expected 0 regions"
    if op.getNumSuccessors ctx.raw opIn ≠ 0 then
      throw "Expected 0 successors"
    pure ()
  | .func => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyOpCounts ctx opIn 0 0 1 0
    Llvm.verifyVScaleRange (op.getProperties! ctx.raw Llvm.func).extra
  | .fadd | .fsub | .fmul | .fdiv | .frem => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyFloatBinop ctx opIn
  | .fneg | .intr__fabs => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyFloatUnop ctx opIn
  | .intr__fmuladd => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyFloatTernop ctx opIn
  | .fcmp => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyFCmp ctx opIn
  | .sitofp | .uitofp => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyIntToFloatTypes ctx opIn
  | .fptosi | .fptoui => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyFloatToIntTypes ctx opIn
  | .fpext => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyFloatExtTypes ctx opIn
  | .module_flags => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 0 0
    pure ()
  | .freeze => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 1 1
    op.verifyResultTypeMatches ctx ((op.getOperand! ctx.raw 0).getType! ctx.raw)
      "llvm.freeze: Expected result type to match operand type"
    pure ()
  | .bitextract => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 2 1
    let srcType := (op.getOperand! ctx.raw 0).getType! ctx.raw
    let .byteType _ := srcType.val
      | throw "llvm.bitextract: Expected operand 0 to have byte type"
    let offsetType := (op.getOperand! ctx.raw 1).getType! ctx.raw
    if offsetType.val ≠ .integerType (.signless 32) then
      throw s!"llvm.bitextract: Expected operand 1 to have type i32, but got {offsetType}"
    let resType := (op.getResult 0).getType! ctx.raw
    match resType.val with
    | .integerType _ | .byteType _ => pure ()
    | _ => throw "llvm.bitextract: Expected integer or byte result type"
    match Attribute.bitwidthOfType resType.val, Attribute.bitwidthOfType srcType.val with
    | some resBits, some srcBits =>
      if resBits > srcBits then
        throw "llvm.bitextract: Expected result type to be no wider than operand 0 type"
    | _, _ => pure ()
  | .bitinsert => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 3 1
    let baseType := (op.getOperand! ctx.raw 0).getType! ctx.raw
    let .byteType _ := baseType.val
      | throw "llvm.bitinsert: Expected operand 0 to have byte type"
    let valType := (op.getOperand! ctx.raw 1).getType! ctx.raw
    match valType.val with
    | .integerType _ | .byteType _ => pure ()
    | _ => throw "llvm.bitinsert: Expected operand 1 to have integer or byte type"
    let offsetType := (op.getOperand! ctx.raw 2).getType! ctx.raw
    if offsetType.val ≠ .integerType (.signless 32) then
      throw s!"llvm.bitinsert: Expected operand 2 to have type i32, but got {offsetType}"
    match Attribute.bitwidthOfType valType.val, Attribute.bitwidthOfType baseType.val with
    | some valBits, some baseBits =>
      if valBits > baseBits then
        throw "llvm.bitinsert: Expected operand 1 type to be no wider than operand 0 type"
    | _, _ => pure ()
    op.verifyResultTypeMatches ctx baseType
      "llvm.bitinsert: Expected result type to match operand 0 type"
  | .bitcast => do
    op.checkIsNonNullIntegerType ctx opIn
    op.verifyPlainOpCounts ctx opIn 1 1
    match ((op.getOperand! ctx.raw 0).getType! ctx.raw).val,
        ((op.getResultTypes! ctx.raw)[0]!).val with
    | .llvmPointerType _, .llvmPointerType _
    | .llvmPointerType _, .byteType _ | .byteType _, .llvmPointerType _ => pure ()
    | .llvmPointerType _, _ | _, .llvmPointerType _ =>
      throw "llvm.bitcast: Expected a pointer to bitcast to a pointer or a byte"
    | _, _ => pure ()
    if Attribute.bitwidthOfType ((op.getOperand! ctx.raw 0).getType! ctx.raw) ≠
        Attribute.bitwidthOfType (op.getResultTypes! ctx.raw)[0]! then
      throw "llvm.bitcast: Expected types of the same bitwidth"
    pure ()

/-- Materialize constants produced by folding LLVM dialect operations. -/
@[single_eq]
def Llvm.materializeConstant {OpInfo : Type} [HasOpInfo OpInfo] [HasDialect OpInfo Llvm]
    (_op : Llvm) (value : RuntimeValue) (type : TypeAttr) : Option (Materialized OpInfo) :=
  match value, type.val with
  | .int bw (.val value), .integerType intType =>
    if bw = intType.bitwidth then
      some (.of Llvm.mlir__constant
        (LLVMConstantProperties.mk (.integer (IntegerAttr.ofInt value.toInt intType))))
    else none
  | .int bw .poison, .integerType intType =>
    if bw = intType.bitwidth then some (.of Llvm.mlir__poison ()) else none
  | .addr (.val pointer), .llvmPointerType _ =>
    if pointer = Pointer.null then some (.of Llvm.mlir__zero ()) else none
  | .addr .poison, .llvmPointerType _ =>
    some (.of Llvm.mlir__poison ())
  | .float type (.val value), .floatType floatType =>
    -- Materialize the constant as long as the runtime float type matches the result type.
    if type = floatType then
      some (.of Llvm.mlir__constant
        (LLVMConstantProperties.mk (.float (FloatAttr.mk type value))))
    else none
  | .float type .poison, .floatType floatType =>
    if type = floatType then some (.of Llvm.mlir__poison ()) else none
  | _, _ => none

/-- `llvm.bitcast` of `val` to `type`, which reinterprets its bits. -/
@[single_eq]
def Llvm.bitcastValue (mem : MemoryState) (val : RuntimeValue) (type : Attribute) :
    Interp RuntimeValue :=
  match val, type with
  | .int bw1 _, .integerType ⟨bw2, _⟩ =>
      if bw1 ≠ bw2 then .fail none else .ok (val)
  | .int bw1 val', .byteType ⟨bw2⟩ =>
      if bw1 ≠ bw2 then .fail none else .ok ((.byte bw1 $ LLVM.Byte.fromInt val'))
  | .byte bw1 _, .byteType ⟨bw2⟩ =>
      if bw1 ≠ bw2 then .fail none else .ok (val)
  | .byte bw1 val', .integerType ⟨bw2, _⟩ =>
      if bw1 ≠ bw2 then .fail none else .ok ((.int bw1 $ val'.toInt))
  | .byte bw val', .llvmPointerType _ =>
      if h : bw = 64 then .ok (.addr (mem.ptrFromInt (val'.cast h).toInt)) else .fail none
  | .addr _, .llvmPointerType _ => .ok (val)
  | .addr val', .byteType ⟨bw⟩ =>
      if bw = 64 then .ok (.byte 64 val'.toByte) else .fail none
  | _, _ => none

/--
  The operand of `llvm.getelementptr` at `position` among its dynamic indices, or `none` if the
  operation has no operand there. `GEPIndex.decode` marks a position it has no operand for with
  `none`, which a `getelementptr` with fewer operands than dynamic indices reaches.
-/
def Llvm.gepOperand (operands : Array RuntimeValue) : Option Nat → Option RuntimeValue
  | some i => (operands.extract 1)[i]?
  | none => none

/--
  A dynamic index of `llvm.getelementptr`, at its position, with its stride: its signed value,
  sign-extended to the pointer width, or `none` if it is poison. An index that is missing or is
  not an integer cannot be read.
-/
def Llvm.gepIndex (operands : Array RuntimeValue) (entry : Option Nat × Nat) :
    Option (Option Int × Nat) :=
  match Llvm.gepOperand operands entry.1 with
  | some (.int _ (.val idx)) => some (some idx.toInt, entry.2)
  | some (.int _ .poison) => some (none, entry.2)
  | _ => none

@[expose, single_eq]
def Llvm.interpretOp' (opType : Veir.Llvm) (properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (blockOperands : Array BlockPtr)
    (mem : MemoryState) (layout : DataLayout)
    : Interp ((Array RuntimeValue) × MemoryState × Option ControlFlowAction) :=
  match opType with
  | .mlir__constant => do
    let some resType := resultTypes[0]? | none
    match properties.value with
    | .integer intAttr =>
      let .integerType bw := resType.val
        | none
      let value := BitVec.ofInt bw.bitwidth intAttr.value
      return (#[.int bw.bitwidth (LLVM.Int.val value)], mem, none)
    | .float floatAttr =>
      let .floatType bw := resType.val
        | none
      return (#[.float floatAttr.type (.val floatAttr.value)], mem, none)
    | .dense denseAttr =>
      none
    | .string _ =>
      none
  | .mlir__poison => do
    let some resType := resultTypes[0]? | none
    match resType.val with
    | .integerType bw => return (#[.int bw.bitwidth (LLVM.Int.mlir_poison bw.bitwidth)], mem, none)
    | .llvmPointerType _ => return (#[.addr .poison], mem, none)
    | .byteType bw => return (#[.byte bw.bitwidth LLVM.Byte.allPoison], mem, none)
    | .vectorType _ =>
      let some poison := RuntimeValue.getPoisonForType resType | none
      return (#[poison], mem, none)
    | .floatType ty => return (#[.float ty .poison], mem, none)
    | _ => none
  | .mlir__zero => do
    let some resType := resultTypes[0]? | none
    match resType.val with
    | .integerType bw =>
      return (#[.int bw.bitwidth (LLVM.Int.val (BitVec.ofNat bw.bitwidth 0))], mem, none)
    | .llvmPointerType _ => return (#[.addr LLVM.Ptr.null], mem, none)
    | _ => none
  | .add => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.add lhs rhs properties.nsw properties.nuw)], mem, none)
  | .sub => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.sub lhs rhs properties.nsw properties.nuw)], mem, none)
  | .mul => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.mul lhs rhs properties.nsw properties.nuw)], mem, none)
  | .sdiv => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    if LLVM.Int.isSignedDivisionUB lhs rhs then Interp.ub none
    return (#[.int bw (LLVM.Int.sdiv lhs rhs properties.exact)], mem, none)
  | .udiv => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    if LLVM.Int.isUnsignedDivisionUB rhs then Interp.ub none
    return (#[.int bw (LLVM.Int.udiv lhs rhs properties.exact)], mem, none)
  | .srem => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    if LLVM.Int.isSignedDivisionUB lhs rhs then Interp.ub none
    return (#[.int bw (LLVM.Int.srem lhs rhs)], mem, none)
  | .urem => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    if LLVM.Int.isUnsignedDivisionUB rhs then Interp.ub none
    return (#[.int bw (LLVM.Int.urem lhs rhs)], mem, none)
  | .shl => do
    let [lhs, .int bw' rhs] := operands.toList | none
    match lhs with
    | .int bw lhs =>
      if h: bw' ≠ bw then none else
      let rhs := rhs.cast (by simp at h; exact h)
      return (#[.int bw (LLVM.Int.shl lhs rhs properties.nsw properties.nuw)], mem, none)
    | .byte bw lhs =>
      if h: bw' ≠ bw then none else
      if properties.nsw then none else
      let rhs := rhs.cast (by simp at h; exact h)
      return (#[.byte bw (LLVM.Byte.shl lhs rhs properties.nuw)], mem, none)
    | _ => none
  | .lshr => do
    let [lhs, .int bw' rhs] := operands.toList | none
    match lhs with
    | .int bw lhs =>
      if h: bw' ≠ bw then none else
      let rhs := rhs.cast (by simp at h; exact h)
      return (#[.int bw (LLVM.Int.lshr lhs rhs properties.exact)], mem, none)
    | .byte bw lhs =>
      if h: bw' ≠ bw then none else
      let rhs := rhs.cast (by simp at h; exact h)
      return (#[.byte bw (LLVM.Byte.lshr lhs rhs properties.exact)], mem, none)
    | _ => none
  | .ashr => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.ashr lhs rhs properties.exact)], mem, none)
  | .intr__fshl => do
    let [.int bw a, .int bw' b, .int bw'' c] := operands.toList | none
    if h: bw' ≠ bw then none else
    if h'': bw'' ≠ bw then none else
    let b := b.cast (by simp at h; exact h)
    let c := c.cast (by simp at h''; exact h'')
    return (#[.int bw (LLVM.Int.fshl a b c)], mem, none)
  | .intr__fshr => do
    let [.int bw a, .int bw' b, .int bw'' c] := operands.toList | none
    if h: bw' ≠ bw then none else
    if h'': bw'' ≠ bw then none else
    let b := b.cast (by simp at h; exact h)
    let c := c.cast (by simp at h''; exact h'')
    return (#[.int bw (LLVM.Int.fshr a b c)], mem, none)
  | .intr__ctlz => do
    let [.int bw x] := operands.toList | none
    return (#[.int bw (LLVM.Int.ctlz x properties.is_zero_poison)], mem, none)
  | .intr__cttz => do
    let [.int bw x] := operands.toList | none
    return (#[.int bw (LLVM.Int.cttz x properties.is_zero_poison)], mem, none)
  | .intr__ctpop => do
    let [.int bw x] := operands.toList | none
    return (#[.int bw (LLVM.Int.ctpop x)], mem, none)
  | .intr__bswap => do
    let [.int bw x] := operands.toList | none
    return (#[.int bw (LLVM.Int.bswap x)], mem, none)
  | .intr__bitreverse => do
    let [.int bw x] := operands.toList | none
    return (#[.int bw (LLVM.Int.bitreverse x)], mem, none)
  | .and => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.and lhs rhs)], mem, none)
  | .or => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.or lhs rhs properties.disjoint)], mem, none)
  | .xor => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.xor lhs rhs)], mem, none)
  | .intr__smax => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.smax lhs rhs)], mem, none)
  | .intr__smin => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.smin lhs rhs)], mem, none)
  | .intr__umax => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.umax lhs rhs)], mem, none)
  | .intr__umin => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.umin lhs rhs)], mem, none)
  | .intr__scmp => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    let [type] := resultTypes.toList | none
    let .integerType resType := type.val | none
    return (#[.int resType.bitwidth (LLVM.Int.scmp lhs rhs resType.bitwidth)], mem, none)
  | .intr__ucmp => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    let [type] := resultTypes.toList | none
    let .integerType resType := type.val | none
    return (#[.int resType.bitwidth (LLVM.Int.ucmp lhs rhs resType.bitwidth)], mem, none)
  | .intr__abs => do
    let [.int bw x] := operands.toList | none
    return (#[.int bw (LLVM.Int.abs x properties.is_int_min_poison)], mem, none)
  | .intr__sadd__sat => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.saddSat lhs rhs)], mem, none)
  | .intr__uadd__sat => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.uaddSat lhs rhs)], mem, none)
  | .intr__ssub__sat => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.ssubSat lhs rhs)], mem, none)
  | .intr__usub__sat => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.usubSat lhs rhs)], mem, none)
  | .intr__sshl__sat => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.sshlSat lhs rhs)], mem, none)
  | .intr__ushl__sat => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.ushlSat lhs rhs)], mem, none)
  | .intr__smulh => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.smulHigh lhs rhs)], mem, none)
  | .intr__umulh => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simp at h; exact h)
    return (#[.int bw (LLVM.Int.umulHigh lhs rhs)], mem, none)
  | .trunc => do
    let [val] := operands.toList | none
    let some resType := resultTypes[0]? | none
    match val with
    | .int w val =>
        let .integerType resBw := resType.val | none
        if h: resBw.bitwidth >= w then none else
        return (#[.int resBw.bitwidth (LLVM.Int.trunc val resBw.bitwidth properties.nsw properties.nuw (by omega))], mem, none)
    | .byte w val =>
        let .byteType resBw := resType.val | none
        if h: resBw.bitwidth >= w then none else
        return (#[.byte resBw.bitwidth (LLVM.Byte.trunc val resBw.bitwidth)], mem, none)
    | _ => none
  | .zext => do
    let [.int w val] := operands.toList | none
    let some resType := resultTypes[0]? | none
    let .integerType resBw := resType.val | none
    if h: resBw.bitwidth <= w then none else
    return (#[.int resBw.bitwidth (LLVM.Int.zext val resBw.bitwidth properties.nneg (by omega))], mem, none)
  | .sext => do
    let [.int w val] := operands.toList | none
    let some resType := resultTypes[0]? | none
    let .integerType resBw := resType.val | none
    if h: resBw.bitwidth <= w then none else
    return (#[.int resBw.bitwidth (LLVM.Int.sext val resBw.bitwidth (by omega))], mem, none)
  | .sitofp => do
    let [.int _ val] := operands.toList | none
    let some resType := resultTypes[0]? | none
    let .floatType ty := resType.val | none
    if _ : ty.format.IsIEEE then return (#[.float ty (LLVM.Float.sitofp val)], mem, none)
    else none
  | .uitofp => do
    let [.int _ val] := operands.toList | none
    let some resType := resultTypes[0]? | none
    let .floatType ty := resType.val | none
    if _ : ty.format.IsIEEE then
      return (#[.float ty (LLVM.Float.uitofp val properties.nneg)], mem, none)
    else none
  | .icmp => do
    let [.int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simpa using h)
    return (#[.int 1 (LLVM.Int.icmp lhs rhs properties.predicate)], mem, none)
  | .select => do
    let [.int 1 cond, .int bw lhs, .int bw' rhs] := operands.toList | none
    if h: bw' ≠ bw then none else
    let rhs := rhs.cast (by simpa using h)
    return (#[.int bw (LLVM.Int.select cond lhs rhs)], mem, none)
  | .fcmp => do
    let [.float ty lhs, .float ty' rhs] := operands.toList | none
    if h : ty' ≠ ty then none else
    let rhs := (by simpa using h : ty' = ty) ▸ rhs
    if _ : ty.format.IsIEEE then
      let flags := properties.fastmathFlags
      let result := LLVM.Float.fcmp lhs rhs properties.predicate flags.nnan flags.ninf
      return (#[.int 1 result], mem, none)
    else none
  | .return => do
    return (#[], mem, some (.return operands))
  | .unreachable =>
    Interp.ub none
  | .br => do
    let [dest] := blockOperands.toList | none
    return (#[], mem, some (.branch operands dest))
  | .cond_br => do
    let [destTrue, destFalse] := blockOperands.toList | none
    let some condVal := operands[0]? | none
    let some (trueSizeInt : Int) := properties.operandSegmentSizes.values[1]? | none
    let trueSize := trueSizeInt.toNat
    match condVal with
    | .int 1 (.val cond) =>
      if cond = 1#1 then
        return (#[], mem, some (.branch (operands.extract 1 (trueSize + 1)) destTrue))
      else
        return (#[], mem, some (.branch (operands.extract (trueSize + 1) operands.size) destFalse))
    | .int 1 .poison => Interp.ub none
    | _ => none
  | .switch => do
    let some destDefault := blockOperands[0]? | none
    let some value := operands[0]? | none
    let some (defaultSizeInt : Int) := properties.operandSegmentSizes.values[1]? | none
    let defaultSize := defaultSizeInt.toNat
    let caseSegments := properties.case_operand_segments.values
    match value with
    | .int bw (.val v) =>
      /- A case value per case, or the switch cannot be read. -/
      let some caseValues := properties.caseValues? bw | none
      let key := v.toNat
      let mut base := 1 + defaultSize
      for i in [0:caseSegments.size] do
        let some (countInt : Int) := caseSegments[i]? | none
        let count := countInt.toNat
        if key = caseValues.bits[i]! then
          let some dest := blockOperands[i + 1]? | none
          return (#[], mem, some (.branch (operands.extract base (base + count)) dest))
        base := base + count
      return (#[], mem, some (.branch (operands.extract 1 (1 + defaultSize)) destDefault))
    | .int _ .poison => Interp.ub none
    | _ => none
  | .mlir__addressof => do
    let some p := mem.pointerToGlobalRef properties.global_name | none
    return (#[.addr (.val p)], mem, none)
  | .alloca => do
    let [.int _ (.val count)] := operands.toList | none
    /- `alloca T, N` reserves `N` strides of `T`, as in LLVM. -/
    let size ← layout.getTypeAllocSize properties.elem_type.val
    let (mem, addr) ← mem.alloc (← memorySize (size * count.toNat))
    return (#[.addr (.val addr)], mem, none)
  | .load => do
    let [.addr addr] := operands.toList | none
    let .val addr := addr | Interp.ub none
    let [type] := resultTypes.toList | none
    addr.checkAlignment (Llvm.accessAlignment layout properties.alignment type.val)
    let val ← mem.llvmLoad addr type
    return (#[val], mem, none)
  | .store => do
    let [val, .addr addr] := operands.toList | none
    let .val addr := addr | Interp.ub none
    if let some type := val.storedType then
      addr.checkAlignment (Llvm.accessAlignment layout properties.alignment type)
    let mem ← mem.llvmStore addr val
    return (#[], mem, none)
  | .intr__memset => do
    let [.addr dst, val, .int _ len] := operands.toList | none
    let .val len := len | Interp.ub none
    if len.toNat = 0 then return (#[], mem, none)
    let .val dst := dst | Interp.ub none
    let mem ← mem.memset dst val len.toNat
    return (#[], mem, none)
  | .intr__memcpy | .intr__memmove => do
    let [.addr dst, .addr src, .int _ len] := operands.toList | none
    let .val len := len | Interp.ub none
    if len.toNat = 0 then return (#[], mem, none)
    let .val dst := dst | Interp.ub none
    let .val src := src | Interp.ub none
    let mem ← if opType = .intr__memcpy then mem.memcpy dst src len.toNat
      else mem.memmove dst src len.toNat
    return (#[], mem, none)
  | .getelementptr => do
    let .addr ptr :: _ := operands.toList | none
    /- Decompose the address into a constant offset and scaled dynamic indices. -/
    let positions := GEPIndex.decode properties.rawConstantIndices.values
      ((Array.range (operands.size - 1)).map some)
    let (offset, dynamic) ← layout.gepOffsets properties.elem_type.val positions
    let some indices := dynamic.mapM (Llvm.gepIndex operands) | none
    let .val ptr := ptr | return (#[.addr .poison], mem, none)
    let some scaled := indices.mapM (fun (idx, stride) => idx.map (· * (stride : Int)))
      | return (#[.addr .poison], mem, none)
    let addr := (ptr.address.toNat : Int) + offset + scaled.foldl (· + ·) 0
    return (#[.addr (.val ⟨UInt64.ofInt addr⟩)], mem, none)
  | .freeze => do
    let [val] := operands.toList | none
    match val with
    | .int w val =>
        return (#[.int w val.freeze], mem, none)
    | .byte w val =>
        return (#[.byte w val.freeze], mem, none)
    | .addr .poison => return (#[.addr LLVM.Ptr.null], mem, none)
    | .addr (.val p) => return (#[.addr (.val p)], mem, none)
    | _ => none
  | .bitcast => do
    let [val] := operands.toList | none
    let [⟨type, _⟩] := resultTypes.toList | none
    let result ← Llvm.bitcastValue mem val type
    return (#[result], mem, none)
  | .bitextract => do
    let [.byte _ x, .int bw off] := operands.toList | none
    if h : bw ≠ 32 then none else
    let off := off.cast (by simp at h; exact h)
    let [type] := resultTypes.toList | none
    match type.val with
    | .integerType resType =>
      return (#[.int resType.bitwidth (LLVM.Byte.bitextract x off resType.bitwidth).toInt], mem, none)
    | .byteType resType =>
      return (#[.byte resType.bitwidth (LLVM.Byte.bitextract x off resType.bitwidth)], mem, none)
    | _ => none
  | .bitinsert => do
    let [.byte w base, v, .int bw off] := operands.toList | none
    if h : bw ≠ 32 then none else
    let off := off.cast (by simp at h; exact h)
    match v with
    | .int _ i => return (#[.byte w (LLVM.Byte.bitinsert base (LLVM.Byte.fromInt i) off)], mem, none)
    | .byte _ b => return (#[.byte w (LLVM.Byte.bitinsert base b off)], mem, none)
    | _ => none
  | .inttoptr => do
    let [.int bw val] := operands.toList | none
    let [type] := resultTypes.toList | none
    let .llvmPointerType _ := type.val | none
    if h : bw = 64 then return (#[.addr (mem.ptrFromInt (val.cast h))], mem, none) else .fail none
  | .ptrtoint => do
    let [.addr val] := operands.toList | none
    let [type] := resultTypes.toList | none
    let .integerType bw := type.val | none
    if bw.bitwidth = 64 then return (#[.int 64 val.toInt], mem, none) else .fail none
  | _ => none

instance : HasOpInfo Llvm where
  verifyLocalInvariants := Llvm.verifyLocalInvariants
  tryFold := Llvm.tryFold
  propagatesPoison := Llvm.propagatesPoison
  getEffects := Llvm.getEffects
  isConstantLike := Llvm.isConstantLike
  isCommutative := Llvm.isCommutative
  symbolInterface? := Llvm.symbolInterface?
  functionInterface? := Llvm.functionInterface?
  callOpInterface? := Llvm.callOpInterface?
  branchOpInterface? := Llvm.branchOpInterface?
  unconditionalBranch? := Llvm.unconditionalBranch?
  hasSSADominance := Llvm.hasSSADominance
  isTerminator := Llvm.isTerminator
  isIsolatedFromAbove := Llvm.isIsolatedFromAbove
  isSymbolTable := Llvm.isSymbolTable
  hasNoTerminator := Llvm.hasNoTerminator

end

end Veir
