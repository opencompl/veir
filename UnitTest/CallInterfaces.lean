import Veir.Interfaces.CallInterfaces
import Veir.Input
import UnitTest.Helpers

open Veir
open Veir.Input

/-! ## Callees -/

/-- The callee of the operation in `s`. -/
private def parseCallee? (s : String) : Option (CallInterfaceCallable ValuePtr) := do
  let parsed ← (parseSourceStringWithBounds s.toUTF8 (verifyAfterParse := false)).toOption
  let some call := CallOp.of? parsed.op parsed.ctx.raw parsed.opIn | none
  match ← call.getCallableForCallee? parsed.ctx.wellFormed.inBounds with
  | .symbol ref => return .symbol ref
  | .value value => return .value value.val

-- A direct call names its callee with a symbol.

#guard parseCallee? r#""func.call"() <{callee = @f}> : () -> ()"# = some (.symbol ⟨"@f"⟩)
#guard parseCallee? r#""llvm.call"() <{callee = @f}> : () -> ()"# = some (.symbol ⟨"@f"⟩)

-- An operation which is not a call.

#guard parseCallee? r#""func.return"() : () -> ()"# = none

/-! ## Resolving Callees -/

/-- A function `f` calling itself directly, and indirectly through its address. -/
private def parsedResult := parseSourceStringWithBounds r#""builtin.module"() ({
  "llvm.func"() <{sym_name = "f", function_type = !llvm.func<void ()>}> ({
    %0 = "llvm.mlir.addressof"() <{global_name = @f}> : () -> !llvm.ptr
    "llvm.call"() <{callee = @f}> : () -> ()
    "llvm.call"(%0) : (!llvm.ptr) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()"#.toUTF8

private def parsed := parsedResult.toOption.get (by native_decide)
private def ctx := parsed.ctx.raw

private def func := (parsed.op.body parsed.ctx parsed.opIn).get (by native_decide)
private def addressOf := (func.val.body parsed.ctx func.property).get (by native_decide)
private def directCall := (addressOf.val.next parsed.ctx addressOf.property).get (by native_decide)
private def indirectCall := (directCall.val.next parsed.ctx directCall.property).get (by native_decide)

private def resolve (op : {op : OperationPtr // op.InBounds ctx}) : Option OperationPtr :=
  ((CallOp.of? op.val ctx op.property).bind fun view =>
    view.resolveCallable? op.property parsed.ctx.wellFormed.inBounds).map (·.val)

/- A direct call resolves to the symbol it names, and an indirect call to the operation defining
   its callee. -/

#guard resolve directCall = some func.val
#guard resolve indirectCall = some addressOf.val

/-! ## Argument Operands -/

/-- The names of the arguments passed by the call in `s`, which may use `%a`, `%b` and `%p`. -/
private def parseArgOperands? (s : String) : Option (Array String) := do
  let parsed ← (parseSourceStringWithBounds (verifyAfterParse := false) (r#""builtin.module"() ({
  ^bb0(%a: i32, %b: i32, %p: !llvm.ptr):
    "# ++ s ++ r#"
  }) : () -> ()"#).toUTF8).toOption
  let child ← parsed.op.body parsed.ctx parsed.opIn
  let some callOp := CallOp.of? child.val parsed.ctx.raw child.property | none
  (callOp.getArgOperands parsed.ctx.wellFormed.inBounds).mapM fun value =>
    match value.val with
    | .blockArgument arg => #["a", "b", "p"][arg.index]?
    | .opResult _ => none

-- A direct call passes all its operands.

#guard parseArgOperands? r#""func.call"(%a, %b) <{callee = @f}> : (i32, i32) -> ()"# =
  some #["a", "b"]
#guard parseArgOperands? r#""riscv_cf.call"(%a, %b) <{callee = @f}> : (i32, i32) -> ()"# =
  some #["a", "b"]

-- An indirect call does not pass its callee.

#guard parseArgOperands? r#""riscv_cf.call"(%p, %a) : (!llvm.ptr, i32) -> ()"# = some #["a"]
#guard parseArgOperands? r#""llvm.call"(%p, %a) <{op_bundle_sizes = array<i32>,
  operandSegmentSizes = array<i32: 2, 0>}> : (!llvm.ptr, i32) -> ()"# = some #["a"]

-- `%b` belongs to an operand bundle, which is information for the optimizer, not an argument.

#guard parseArgOperands? r#""llvm.call"(%a, %b) <{callee = @f, op_bundle_sizes = array<i32: 1>,
  op_bundle_tags = ["align"], operandSegmentSizes = array<i32: 1, 1>}> : (i32, i32) -> ()"# =
  some #["a"]

-- `%b` is an operand of an affine map computing a size in the result type, not an argument.

#guard parseArgOperands? r#""function.call"(%a, %b) <{callee = @f, mapOpGroupSizes = array<i32: 1>,
  numDimsPerMap = array<i32: 1>, operandSegmentSizes = array<i32: 1, 1>}> : (i32, i32) -> ()"# =
  some #["a"]
