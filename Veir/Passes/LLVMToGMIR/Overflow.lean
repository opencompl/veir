module

public import Veir.Pass

namespace Veir

/-!
  # Translating the LLVM overflow intrinsics to gMIR

  The overflow step of the `llvm-to-gmir` pass replaces every
  `llvm.intr.{s,u}{add,sub,mul}.with.overflow` by the gMIR operation with two
  results, the value and the `i1` overflow bit, as LLVM's
  `IRTranslator::translateOverflowIntrinsic`.

  In LLVM IR these intrinsics return a struct `{iN, i1}`, whose fields are read
  with `extractvalue`. The IRTranslator unfolds a struct value into one virtual
  register per field, so `IRTranslator::translateExtractValue` emits no
  instruction: the `extractvalue` *is* the register of the field it reads. We do
  the same, and replace each `llvm.extractvalue` of the struct by the matching
  result of the gMIR operation.

  Only this unfolding is supported: a struct that is used by anything other than
  an `llvm.extractvalue` of one of its two fields is rejected.

  The LLVM operations have no semantics yet, because a `RuntimeValue` cannot be
  a struct, so this step is not proved to refine the module.
-/

/-- The gMIR operation that computes the two fields of an LLVM overflow intrinsic. -/
public def Llvm.overflowOpcode? : Llvm → Option GMIR
  | .intr__sadd__with__overflow => some .g_saddo
  | .intr__uadd__with__overflow => some .g_uaddo
  | .intr__ssub__with__overflow => some .g_ssubo
  | .intr__usub__with__overflow => some .g_usubo
  | .intr__smul__with__overflow => some .g_smulo
  | .intr__umul__with__overflow => some .g_umulo
  | _ => none

/-- The gMIR operation that replaces `op`, if `op` is an LLVM overflow intrinsic. -/
public def OperationPtr.overflowOpcode? (op : OperationPtr) (ctx : IRContext OpCode) : Option GMIR :=
  match op.getOpType! ctx with
  | .llvm opcode => opcode.overflowOpcode?
  | _ => none

/--
  Replace every use of `struct`, the result of an overflow intrinsic, by the
  result of `newOp` for the field it reads. Each use must be an
  `llvm.extractvalue` of field `0` or `1`, which is erased. Every step erases an
  operation, so `fuel` is bounded by the number of operations.
-/
def unfoldOverflowStruct (fuel : Nat) (ctx : WfIRContext OpCode) (struct : ValuePtr)
    (newOp : OperationPtr) : Except String (WfIRContext OpCode) :=
  match fuel with
  | 0 => throw "llvm-to-gmir: cannot unfold a with.overflow result"
  | fuel + 1 =>
    match struct.getFirstUse! ctx.raw with
    | none => return ctx
    | some use => do
      let user := use.op
      if user.getOpType! ctx.raw ≠ .llvm .extractvalue then
        throw "llvm-to-gmir: unsupported use of a with.overflow result"
      let props : LLVMPositionProperties := user.getProperties! ctx.raw (OpCode.llvm .extractvalue)
      let field ← match props.position.values with
        | #[0] => pure 0
        | #[1] => pure 1
        | _ => throw "llvm-to-gmir: unsupported position in a with.overflow result"
      let ctx := WfRewriter.replaceValue! ctx (user.getResult 0) (newOp.getResult field)
      unfoldOverflowStruct fuel (WfRewriter.eraseOp! ctx user) struct newOp

/--
  Replace `op` by a gMIR overflow operation if it is an LLVM overflow intrinsic
  on scalar integers, and leave any other operation alone. The operations that
  an earlier step erased are skipped.
-/
public def convertLLVMOverflowIntrinsic (ctx : WfIRContext OpCode) (op : OperationPtr) :
    Except String (WfIRContext OpCode) := do
  if ¬ op.InBounds ctx.raw then
    return ctx
  let some opcode := op.overflowOpcode? ctx.raw
    | return ctx
  if op.getNumOperands! ctx.raw ≠ 2 ∨ op.getNumResults! ctx.raw ≠ 1 then
    throw "llvm-to-gmir: an overflow intrinsic must have two operands and one result"
  let operands := op.getOperands! ctx.raw
  let type := operands[0]!.getType! ctx.raw
  let .integerType _ := type.val
    | throw "llvm-to-gmir: overflow intrinsics are only supported on scalar integers"
  let fuel := ctx.raw.operations.size
  -- The properties of the six gMIR operations are all `Unit`, which the match shows.
  let created := match opcode with
    | .g_saddo => WfRewriter.createOp! ctx GMIR.g_saddo #[type, IntegerType.signless 1]
        operands #[] #[] () (some (.before op))
    | .g_uaddo => WfRewriter.createOp! ctx GMIR.g_uaddo #[type, IntegerType.signless 1]
        operands #[] #[] () (some (.before op))
    | .g_ssubo => WfRewriter.createOp! ctx GMIR.g_ssubo #[type, IntegerType.signless 1]
        operands #[] #[] () (some (.before op))
    | .g_usubo => WfRewriter.createOp! ctx GMIR.g_usubo #[type, IntegerType.signless 1]
        operands #[] #[] () (some (.before op))
    | .g_smulo => WfRewriter.createOp! ctx GMIR.g_smulo #[type, IntegerType.signless 1]
        operands #[] #[] () (some (.before op))
    | .g_umulo => WfRewriter.createOp! ctx GMIR.g_umulo #[type, IntegerType.signless 1]
        operands #[] #[] () (some (.before op))
    | _ => none
  let some (ctx, newOp) := created
    | throw "llvm-to-gmir: cannot create a gMIR overflow operation"
  let ctx ← unfoldOverflowStruct fuel ctx (op.getResult 0) newOp
  return WfRewriter.eraseOp! ctx op

/--
  Replace every LLVM overflow intrinsic of the module by a gMIR overflow
  operation. The operations to visit are fixed up front, so the operations the
  step creates are not visited.
-/
public def convertLLVMOverflowIntrinsics (ctx : WfIRContext OpCode) :
    Except String (WfIRContext OpCode) :=
  ctx.raw.operations.keys.foldlM convertLLVMOverflowIntrinsic ctx

end Veir
