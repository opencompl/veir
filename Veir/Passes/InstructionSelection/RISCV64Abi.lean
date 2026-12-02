module

public import Veir.Pass
import Veir.Interfaces.CallInterfaces
import Veir.Passes.FunctionBoundaryCoercion.Coercion
import Veir.Passes.InstructionSelection.Common
import Veir.Passes.InstructionSelection.LocalEmission
import Veir.Passes.Matching
import Veir.PatternRewriter.Basic

namespace Veir

/-!
  # Lowering to the RISC-V calling convention

  This pass runs right after `llvm-to-gmir`, like LLVM's `RISCVCallLowering`. A register
  holds an `i64`, so narrower values are copied into it with a gMIR extension and out of it
  with a `g_trunc`. These are legalization artifacts: the legalizer folds a `g_trunc` into
  the `g_anyext` or `g_trunc` that uses it, but not yet into a `g_sext` or `g_zext`.

  1. LLVM function boundaries are coerced to `!riscv.reg`
     (`coerceFunctionBoundaries .riscvReg`), and the arguments are copied out of
     their registers.
  2. Every `llvm.return` of a function whose operands are now registers
     becomes a `riscv_cf.return`.
  3. Every `llvm.call` whose arguments and results are passed in a single
     integer register becomes a `riscv_cf.call`, with its operands copied to registers in
     front of it and its results copied out of registers after it.
-/

/-- ABI requirements and call semantics that we do not lower yet. -/
private def isUnsupportedAbiAttr (entry : ByteArray × Attribute) : Bool :=
  let (name, attr) := entry
  if name == "CConv".toUTF8 then
    match attr with
    | .cconvAttr cc =>
      let cc := cc.value.trimAscii.toString
      cc != "ccc" && cc != "fastcc"
    | _ => true
  -- MIR must record exposesReturnsTwice before these calls can be lowered safely.
  else if name == "returns_twice".toUTF8 then true
  else if name == "passthrough".toUTF8 then
    match attr with
    | .arrayAttr attrs => attrs.value.any fun
      | .stringAttr name => name.value == "returns_twice".toUTF8
      -- Passthrough entries may also be [name, value] pairs.
      | .arrayAttr pair =>
        match (pair.value[0]? : Option Attribute) with
        | some (.stringAttr name) => name.value == "returns_twice".toUTF8
        | _ => false
      | _ => false
    | _ => false
  else if name == "arg_attrs".toUTF8 || name == "res_attrs".toUTF8 then
    match attr with
    | .arrayAttr attrs => attrs.value.any fun attr =>
      match attr with
      | .dictionaryAttr dict => dict.entries.any fun (name, _) =>
        name == "llvm.byval".toUTF8 || name == "llvm.inalloca".toUTF8 ||
          name == "llvm.nest".toUTF8
      | _ => false
    | _ => false
  else false

/-- Required tail calls and bundles (even with zero operands) also need separate support. -/
private def isUnsupportedCallAttr (entry : ByteArray × Attribute) : Bool :=
  let (name, attr) := entry
  isUnsupportedAbiAttr entry ||
    if name == "TailCallKind".toUTF8 then
      match attr with
      | .tailCallKindAttr kind => kind.value.trimAscii.toString == "musttail"
      | _ => true
    else if name == "op_bundle_sizes".toUTF8 then
      match attr with
      | .denseArrayAttr sizes => !sizes.values.isEmpty
      | _ => true
    else if name == "op_bundle_tags".toUTF8 then
      match attr with
      | .arrayAttr tags => !tags.value.isEmpty
      | _ => true
    else false

/-- Check properties and discardable attributes with the same predicate. -/
private def hasUnsupportedAttrs (properties attrs : Array (ByteArray × Attribute))
    (unsupported : ByteArray × Attribute → Bool) : Bool :=
  properties.any unsupported || attrs.any unsupported

/-- How a boundary value is extended to a full register (`llvm.signext`/`llvm.zeroext`). -/
inductive AbiExt where
  | none
  | sext
  | zext
deriving DecidableEq

/-- The extension requested by entry `i` of the `arg_attrs` or `res_attrs` (`key`) array. -/
def abiExtOf (entries : Array (ByteArray × Attribute)) (key : String) (i : Nat) : AbiExt := Id.run do
  let some (_, .arrayAttr attrs) := entries.find? (·.1 == key.toUTF8) | return .none
  let some (.dictionaryAttr dict) := attrs.value[i]? | return .none
  if dict.entries.any (·.1 == "llvm.signext".toUTF8) then return .sext
  if dict.entries.any (·.1 == "llvm.zeroext".toUTF8) then return .zext
  return .none

/-- The properties and discardable attributes of `op`, where its `arg_attrs` and `res_attrs` live. -/
private def abiAttrEntries (ctx : IRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx := by grind) :
    Array (ByteArray × Attribute) :=
  let opType := op.getOpType ctx
  (Properties.toAttrDict opType (op.getProperties ctx opType)).toArray ++ (op.getAttributes ctx).entries

/-- Whether a value of type `t` is passed in a single integer register. -/
def isRegPassed (t : TypeAttr) : Bool :=
  (BoundaryCoercion.riscvReg.target t).isSome

/--
  Whether every argument and result of the function `op` is passed in a single integer
  register, or already is one. Otherwise its boundary would only be partly coerced, so
  the whole function is left unlowered. A variadic function is left unlowered too: its
  variadic arguments are not modeled. Calls to one are lowered (`allowVarArg`): an integer
  or pointer variadic argument in a0-a7 is passed exactly like a fixed one.
-/
private def hasRegBoundary (ctx : IRContext OpCode) (op : OperationPtr)
    (allowVarArg : Bool) (hop : op.InBounds ctx) : Bool := Id.run do
  let some funcOp := FunctionOp.of? op ctx hop | return false
  if !allowVarArg && funcOp.getFunctionType.isVarArg then return false
  let regPassed (t : Attribute) : Bool :=
    (t matches .registerType _) || (if h : t.isType then isRegPassed (t.asType h) else false)
  return funcOp.getArgumentTypes.all regPassed &&
    funcOp.getResultTypes.all fun t => (t matches .llvmVoidType _) || regPassed t

private def supportsFunctionAbi (ctx : IRContext OpCode) (op : OperationPtr)
    (allowVarArg : Bool := false) (hop : op.InBounds ctx := by grind) : Bool :=
  !(abiAttrEntries ctx op hop).any isUnsupportedAbiAttr && hasRegBoundary ctx op allowVarArg hop

/--
  Extend `v` to `i64` as `ext` requests, with the gMIR extension of LLVM's
  `extendOpFromFlags`. An `i32` is sign-extended, as the psABI requires, unless
  it is `zeroext`.
-/
def extendForAbi {initial : WfIRContext OpCode} (state : LocalEmission initial 1)
    (ext : AbiExt) : Option (LocalEmission initial 1) := do
  let .integerType t := ((state.value 0).getType state.ctx.raw).val | return state
  if 64 ≤ t.bitwidth then return state
  let extOp := match ext, t.bitwidth with
    | .sext, _ | .none, 32 => GMIR.g_sext
    | .zext, _ => GMIR.g_zext
    | .none, _ => GMIR.g_anyext
  state.emitValue 0 (.gmir extOp) (IntegerType.signless 64) #[state.value 0] default

/-- Copy `v` to a register, extended as `extendForAbi` describes, like LLVM's `buildCopyToRegs`. -/
def copyToReg (ctx : WfIRContext OpCode) (ext : AbiExt) (v : ValuePtr)
    (hVIn : v.InBounds ctx.raw := by grind) : Option (LocalValueResult ctx) := do
  let state := LocalEmission.start ctx (Vector.replicate 1 v) (by intro i; simpa using hVIn)
  let state ← extendForAbi state ext
  let state ← state.castReg 0 (state.value 0)
  return state.finishValue 0

/--
  Copy the register `reg` out to a value of type `type`, like LLVM's `buildCopyFromRegs`.
  A narrower integer is a `g_trunc` of the register's `i64`.
-/
def copyFromReg (ctx : WfIRContext OpCode) (type : TypeAttr) (reg : ValuePtr)
    (hRegIn : reg.InBounds ctx.raw := by grind) : Option (LocalValueResult ctx) := do
  let narrow : Bool := match type.val with
    | .integerType t => t.bitwidth < 64
    | _ => false
  let wideType : TypeAttr := if narrow then IntegerType.signless 64 else type
  let mut state := LocalEmission.start ctx (Vector.replicate 1 reg) (by intro i; simpa using hRegIn)
  state ← state.emitValue 0 (.builtin .unrealized_conversion_cast) wideType #[state.value 0] ()
  if narrow then
    state ← state.emitValue 0 (.gmir .g_trunc) type #[state.value 0] default
  return state.finishValue 0

/--
  Copy a narrow argument out of its register, like LLVM's `RISCVCallLowering::lowerFormalArguments`.
  `op` is the cast of a register argument that the boundary coercion inserts at the entry.
  Arguments of other blocks are left alone.
-/
def lowerFormalArgument : LocalRewritePattern OpCode := fun ctx op hop => do
  rlet some reg := matchCastOp op ctx.raw | return { ctx := ctx, replacements := none }
  have hreg : reg.InBounds ctx.raw := by
    have hmatch := matchCastOp_implies (hop := hop) (by assumption)
    apply OperationPtr.getOperands!_inBounds ctx.wellFormed.inBounds hop
    rw [hmatch.2.2]
    simp
  rlet .blockArgument arg := reg | return { ctx := ctx, replacements := none }
  rlet true := decide (op.getNumResults ctx.raw hop = 1) | return { ctx := ctx, replacements := none }
  if !(reg.getType ctx.raw).isa RegisterType then return { ctx := ctx, replacements := none }
  rlet some region := arg.block.getParent ctx.raw | return { ctx := ctx, replacements := none }
  if region.getFirstBlock ctx.raw != some arg.block then return { ctx := ctx, replacements := none }
  rlet some func := region.getParent ctx.raw | return { ctx := ctx, replacements := none }
  if func.getOpType ctx.raw != .llvm .func || !supportsFunctionAbi ctx.raw func then
    return { ctx := ctx, replacements := none }
  let type := (op.getResult 0).getType ctx.raw
  -- A full-width argument is already copied by the cast.
  let .integerType t := type.val | return { ctx := ctx, replacements := none }
  if 64 ≤ t.bitwidth then return { ctx := ctx, replacements := none }
  let result ← copyFromReg ctx type reg
  return result.finish

/--
  Replace `op` by a `riscv_cf.return` if it returns registers from a function. Each
  value that the boundary coercion casts to a register is copied to it as `copyToReg` describes.
-/
def lowerReturn : LocalRewritePattern OpCode := fun ctx op hop => do
  let some parent := op.getParentOp ctx.raw hop (by grind) | return { ctx := ctx, replacements := none }
  if parent.val.getOpType ctx.raw parent.property != .llvm .func ||
      !supportsFunctionAbi ctx.raw parent.val (hop := parent.property) then
    return { ctx := ctx, replacements := none }
  let operands := op.getOperands ctx.raw
  if !operands.attach.all (fun v => (v.val.getType ctx.raw
      (OperationPtr.getOperands_inBounds (by grind) hop v.property)).isa RegisterType) then
    return { ctx := ctx, replacements := none }
  let entries := abiAttrEntries ctx.raw parent.val parent.property
  let mut state := LocalConstruction.start ctx
  for ⟨(v, i), hmem⟩ in operands.zipIdx.attach do
    have hvalue : v.InBounds ctx.raw :=
      OperationPtr.getOperands_inBounds (operation := op) (by grind) hop (Array.fst_mem_of_mem_zipIdx hmem)
    state ← LocalConstructionOf.appendM state fun ctx _ _ preserves => do
      have hv : v.InBounds ctx.raw := by
        have h := preserves (.value v) (by simpa using hvalue)
        simpa using h
      match matchCastValue v ctx.raw hv (by grind) with
      | some input => copyToReg ctx (abiExtOf entries "res_attrs" i) input.val input.property
      | none => pure (LocalValueResult.refl ctx v hv)
  state ← state.emitVoid (.riscv_cf .return) state.values () state.valuesIn
  return state.finish #[]

/--
  Replace the call `op` to `callee` by a `riscv_cf.call` if all of its arguments and
  results are passed in a single integer register and there are at most eight
  arguments. An indirect `llvm.call`'s first operand is its target pointer, which
  `riscv_cf.call` also takes first and does not count toward the argument limit.
  Direct calls must also satisfy the ABI attributes on the callee, even when
  those attributes are not repeated on the call. The callee may be variadic: the
  variadic arguments are checked and passed like the fixed ones.
-/
def lowerCall (callee : Option FlatSymbolRefAttr) (extra : DictionaryAttr) :
    LocalRewritePattern OpCode := fun ctx op hop => do
  if hasUnsupportedAttrs extra.entries (op.getAttributes ctx.raw).entries isUnsupportedCallAttr then
    return { ctx := ctx, replacements := none }
  let mut calleeEntries := #[]
  if callee.isSome then
    let some callOp := CallOp.of? op ctx.raw | none
    let some target := callOp.resolveCallable? | return { ctx := ctx, replacements := none }
    if !supportsFunctionAbi ctx.raw target.val (allowVarArg := true) (hop := target.property) then
      return { ctx := ctx, replacements := none }
    calleeEntries := abiAttrEntries ctx.raw target.val target.property
  let operands := op.getOperands ctx.raw
  let numTargets := if callee.isSome then 0 else 1
  if operands.size - numTargets > 8 then return { ctx := ctx, replacements := none }
  let resultTypes := op.getResultTypes ctx.raw
  if !operands.attach.all (fun v => isRegPassed (v.val.getType ctx.raw
      (OperationPtr.getOperands_inBounds (by grind) hop v.property))) ||
      !resultTypes.all isRegPassed || resultTypes.size > 1 then
    return { ctx := ctx, replacements := none }
  let callEntries := extra.entries ++ (op.getAttributes ctx.raw).entries
  let argExt (i : Nat) : AbiExt :=
    if i < numTargets then .none else
    match abiExtOf callEntries "arg_attrs" (i - numTargets) with
    | .none => abiExtOf calleeEntries "arg_attrs" (i - numTargets)
    | ext => ext
  let mut state := LocalConstruction.start ctx
  for ⟨(v, i), hmem⟩ in operands.zipIdx.attach do
    have hvalue : v.InBounds ctx.raw :=
      OperationPtr.getOperands_inBounds (operation := op) (by grind) hop (Array.fst_mem_of_mem_zipIdx hmem)
    state ← LocalConstructionOf.appendM state fun ctx _ _ preserves =>
      copyToReg ctx (argExt i) v (by
        have h := preserves (.value v) (by simpa using hvalue)
        simpa using h)
  let props : propertiesOf (OpCode.riscv_cf .call) := { callee }
  if hempty : resultTypes.isEmpty then
    let finished ← state.emitVoid (.riscv_cf .call) state.values props state.valuesIn
    return finished.finish #[]
  else
    let result ← LocalConstructionOf.buildValueM state fun ctx registers hregs _ => do
      let call ← createDetachedValue ctx (.riscv_cf .call) RegisterType.mk registers props hregs
      LocalValueResultOf.bind call fun ctx value hv => copyFromReg ctx (resultTypes[0]'(by grind)) value hv
    return result.finish

/-- Lower `op` if it is an argument cast, or an LLVM return or call. -/
def lowerOp : LocalRewritePattern OpCode := fun ctx op hop =>
  match hcode : op.getOpType ctx.raw with
  | .builtin .unrealized_conversion_cast => lowerFormalArgument ctx op hop
  | .llvm .return => lowerReturn ctx op hop
  | .llvm .call =>
    let props : LLVMCallProperties := op.getProperties ctx.raw (OpCode.llvm .call)
    lowerCall props.callee props.extra ctx op hop
  | _ => pure { ctx := ctx, replacements := none }

/-! # Pass implementation -/

def CallLoweringRISCV64.impl (ctx : WfIRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx.raw) : ExceptT String IO {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := do
  let extension ← coerceFunctionBoundaries .riscvReg ctx fun ctx op hop =>
    op.getOpType ctx hop == .llvm .func && supportsFunctionAbi ctx op (hop := hop)
  -- The rewrite driver inserts the new operations, replaces results, and removes dead casts.
  match RewritePattern.applyToFunctions (.fromLocalRewrite lowerOp) extension.ctx op
      (hroot := extension.operation_inBounds hop) with
  | none => throw "Error while applying call-lowering-riscv64"
  | some ctx => pure ctx

public def CallLoweringRISCV64 : Pass OpCode :=
  { name := "call-lowering-riscv64"
    description :=
      "Lower LLVM function boundaries, returns and calls to the RISC-V calling convention."
    run := fun _ => CallLoweringRISCV64.impl }
