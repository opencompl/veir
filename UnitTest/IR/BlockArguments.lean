import Veir.Input
import Veir.Rewriter.WfRewriter
import Veir.Interfaces.ControlFlowInterfaces

open Veir

/-- Append an i32 argument to the second block, taking incoming values from entry arguments
1, 2, ... in successor order. Verify the result before checking the rewritten operands. -/
private def appendArgument (source : String) :
    Except String (IRContext OpCode × BlockPtr × BlockPtr × Option BlockArgumentPtr) := do
  let (ctx, root, _) ← Input.parseSourceString source.toUTF8
  let some function := FunctionOp.of? root ctx.raw | throw "expected a function"
  let some entry := function.getEntryBlock? | throw "expected an entry block"
  let some block := entry.getNextBlock! ctx.raw | throw "expected a second block"
  let index := block.getNumArguments! ctx.raw
  let incoming := (entry.getArguments! ctx.raw).extract 1 (entry.getNumArguments! ctx.raw)
  let (ctx, argument) := WfRewriter.appendBlockArgument? ctx.markLinear block
    (IntegerType.signless 32) (fun edge => incoming[edge.index]?)
  if let some argument := argument then
    unless argument.getOwner! ctx.raw = block ∧ argument.getIndex! ctx.raw = index ∧
        argument.getType! ctx.raw = IntegerType.signless 32 do
      throw "incorrect block argument returned"
  ctx.verify root
  return (ctx.raw, entry, block, argument)

private def simple := r#""func.func"() <{sym_name = "simple", function_type = (i1, i32) -> i32}> ({
^entry(%condition : i1, %a : i32):
  "cf.br"(%a) [^join] {test.marker = "keep"} : (i32) -> ()
^join(%existing : i32):
  "func.return"(%existing) : (i32) -> ()
}) : () -> ()"#

-- Existing arguments and their uses are preserved.
#guard (do
  let (ctx, entry, block, argument) ← appendArgument simple
  let a := (entry.getArguments! ctx)[1]!
  let branch := (entry.getLastOp! ctx).get!
  let ret := (block.getLastOp! ctx).get!
  return argument.isSome && block.getNumArguments! ctx == 2 &&
    branch.getSuccessors! ctx == #[block] &&
    (BranchOpInterface.getSuccessorOperands? branch 0 ctx).map (·.forwardedOperands) == some #[a, a] &&
    ret.getOperands! ctx == #[.blockArgument (block.getArgument 0)] &&
    (branch.getAttributes! ctx).entries == #[
      ("test.marker".toUTF8, .stringAttr ⟨"keep".toUTF8⟩)]
  : Except String Bool) = .ok true

private def duplicate := r#""func.func"() <{sym_name = "duplicate", function_type = (i1, i32, i32) -> i32}> ({
^entry(%condition : i1, %a : i32, %b : i32):
  "cf.cond_br"(%condition, %a, %b) [^join, ^join]
    <{operandSegmentSizes = array<i32: 1, 1, 1>}> : (i1, i32, i32) -> ()
^join(%existing : i32):
  "func.return"(%existing) : (i32) -> ()
}) : () -> ()"#

-- Both occurrences of the destination receive their own incoming value.
#guard (do
  let (ctx, entry, block, argument) ← appendArgument duplicate
  let args := entry.getArguments! ctx
  let branch := (entry.getLastOp! ctx).get!
  return argument.isSome && block.getNumArguments! ctx == 2 &&
    branch.getSuccessors! ctx == #[block, block] &&
    branch.getOperands! ctx == #[args[0]!, args[1]!, args[1]!, args[2]!, args[2]!] &&
    (branch.getProperties! ctx Cf.cond_br).operandSegmentSizes.values == #[1, 2, 2]
  : Except String Bool) = .ok true

private def join := r#""func.func"() <{sym_name = "join", function_type = (i1, i32, i32) -> i32}> ({
^entry(%condition : i1, %a : i32, %b : i32):
  "cf.cond_br"(%condition, %a) [^join, ^right]
    <{operandSegmentSizes = array<i32: 1, 1, 0>}> : (i1, i32) -> ()
^join(%existing : i32):
  "func.return"(%existing) : (i32) -> ()
^right:
  "cf.br"(%b) [^join] : (i32) -> ()
}) : () -> ()"#

-- Update both predecessors and preserve the other successor of the conditional branch.
#guard (do
  let (ctx, entry, block, argument) ← appendArgument join
  let args := entry.getArguments! ctx
  let right := (block.getNextBlock! ctx).get!
  let conditional := (entry.getLastOp! ctx).get!
  let branch := (right.getLastOp! ctx).get!
  return argument.isSome && block.getNumArguments! ctx == 2 &&
    conditional.getSuccessors! ctx == #[block, right] &&
    conditional.getOperands! ctx == #[args[0]!, args[1]!, args[1]!] &&
    (conditional.getProperties! ctx Cf.cond_br).operandSegmentSizes.values == #[1, 2, 0] &&
    branch.getSuccessors! ctx == #[block] && branch.getOperands! ctx == #[args[2]!, args[1]!]
  : Except String Bool) = .ok true

private def llvmConditional := r#""llvm.func"() <{sym_name = "llvm_branches", function_type = !llvm.func<i32 (i1, i32, i32)>}> ({
^entry(%condition : i1, %a : i32, %b : i32):
  "llvm.cond_br"(%condition, %a, %b) [^join, ^join]
    <{branch_weights = array<i32: 3, 7>, operandSegmentSizes = array<i32: 1, 1, 1>}>
    {test.marker = "keep"} : (i1, i32, i32) -> ()
^join(%existing : i32):
  "llvm.return"(%existing) : (i32) -> ()
}) : () -> ()"#

-- LLVM branch weights and attributes survive the operand update.
#guard (do
  let (ctx, entry, block, argument) ← appendArgument llvmConditional
  let args := entry.getArguments! ctx
  let branch := (entry.getLastOp! ctx).get!
  let properties := branch.getProperties! ctx Llvm.cond_br
  return argument.isSome && block.getNumArguments! ctx == 2 &&
    branch.getSuccessors! ctx == #[block, block] &&
    branch.getOperands! ctx == #[args[0]!, args[1]!, args[1]!, args[2]!, args[2]!] &&
    properties.operandSegmentSizes.values == #[1, 2, 2] && properties.branch_weights.values == #[3, 7] &&
    (branch.getAttributes! ctx).entries == #[
      ("test.marker".toUTF8, .stringAttr ⟨"keep".toUTF8⟩)]
  : Except String Bool) = .ok true

private def llvmBranch := r#""llvm.func"() <{sym_name = "llvm_branch", function_type = !llvm.func<i32 (i1, i32)>}> ({
^entry(%condition : i1, %a : i32):
  "llvm.br"() [^join] : () -> ()
^join:
  "llvm.return"(%a) : (i32) -> ()
}) : () -> ()"#

-- An LLVM branch can supply the first argument of its successor.
#guard (do
  let (ctx, entry, block, argument) ← appendArgument llvmBranch
  let a := (entry.getArguments! ctx)[1]!
  let branch := (entry.getLastOp! ctx).get!
  return argument.isSome && block.getNumArguments! ctx == 1 &&
    branch.getSuccessors! ctx == #[block] &&
    (BranchOpInterface.getSuccessorOperands? branch 0 ctx).map (·.forwardedOperands) == some #[a] &&
    ((block.getLastOp! ctx).get!).getOperands! ctx == #[a]
  : Except String Bool) = .ok true

private def loop := r#""func.func"() <{sym_name = "loop", function_type = (i1, i32) -> i32}> ({
^entry(%condition : i1, %a : i32):
  "cf.br"(%a) [^loop] : (i32) -> ()
^loop(%existing : i32):
  "cf.cond_br"(%condition, %existing, %existing) [^loop, ^exit]
    <{operandSegmentSizes = array<i32: 1, 1, 1>}> : (i1, i32, i32) -> ()
^exit(%result : i32):
  "func.return"(%result) : (i32) -> ()
}) : () -> ()"#

-- Update the backedge without changing the exit edge's operands.
#guard (do
  let (ctx, entry, block, argument) ← appendArgument loop
  let args := entry.getArguments! ctx
  let entryBranch := (entry.getLastOp! ctx).get!
  let backedge := (block.getLastOp! ctx).get!
  let old : ValuePtr := .blockArgument (block.getArgument 0)
  let exit := (block.getNextBlock! ctx).get!
  return argument.isSome && block.getNumArguments! ctx == 2 &&
    entryBranch.getOperands! ctx == #[args[1]!, args[1]!] &&
    backedge.getSuccessors! ctx == #[block, exit] &&
    backedge.getOperands! ctx == #[args[0]!, old, args[1]!, old] &&
    (backedge.getProperties! ctx Cf.cond_br).operandSegmentSizes.values == #[1, 2, 1]
  : Except String Bool) = .ok true

private def missing := r#""func.func"() <{sym_name = "missing", function_type = (i1, i32) -> i32}> ({
^entry(%condition : i1, %a : i32):
  "cf.cond_br"(%condition, %a, %a) [^join, ^join]
    <{operandSegmentSizes = array<i32: 1, 1, 1>}> : (i1, i32, i32) -> ()
^join(%existing : i32):
  "func.return"(%existing) : (i32) -> ()
}) : () -> ()"#

-- A missing value for successor 1 leaves both occurrences unchanged.
#guard (do
  let (ctx, entry, block, argument) ← appendArgument missing
  let args := entry.getArguments! ctx
  let branch := (entry.getLastOp! ctx).get!
  return argument.isNone && block.getNumArguments! ctx == 1 &&
    branch.getOperands! ctx == #[args[0]!, args[1]!, args[1]!] &&
    (branch.getProperties! ctx Cf.cond_br).operandSegmentSizes.values == #[1, 1, 1]
  : Except String Bool) = .ok true

private def wrongType := r#""func.func"() <{sym_name = "rejected", function_type = (i1, i32, i64) -> i32}> ({
^entry(%condition : i1, %a : i32, %b : i64):
  "cf.cond_br"(%condition, %a, %a) [^join, ^join]
    <{operandSegmentSizes = array<i32: 1, 1, 1>}> : (i1, i32, i32) -> ()
^join(%existing : i32):
  "func.return"(%existing) : (i32) -> ()
}) : () -> ()"#

-- Reject the whole update when the second incoming value has the wrong type.
#guard (do
  let (ctx, entry, block, argument) ← appendArgument wrongType
  let args := entry.getArguments! ctx
  let branch := (entry.getLastOp! ctx).get!
  return argument.isNone && block.getNumArguments! ctx == 1 &&
    branch.getOperands! ctx == #[args[0]!, args[1]!, args[1]!] &&
    (branch.getProperties! ctx Cf.cond_br).operandSegmentSizes.values == #[1, 1, 1]
  : Except String Bool) = .ok true

private def unsupported := r#""llvm.func"() <{sym_name = "switch", function_type = !llvm.func<i32 (i32, i32)>}> ({
^entry(%key : i32, %a : i32):
  "llvm.switch"(%key, %a) [^join]
    <{case_operand_segments = array<i32>, operandSegmentSizes = array<i32: 1, 1, 0>}> : (i32, i32) -> ()
^join(%existing : i32):
  "llvm.return"(%existing) : (i32) -> ()
}) : () -> ()"#

-- Unsupported branch updates leave the block and branch unchanged.
#guard (do
  let (ctx, entry, block, argument) ← appendArgument unsupported
  let args := entry.getArguments! ctx
  let branch := (entry.getLastOp! ctx).get!
  return argument.isNone && block.getNumArguments! ctx == 1 &&
    branch.getSuccessors! ctx == #[block] && branch.getOperands! ctx == #[args[0]!, args[1]!] &&
    (branch.getProperties! ctx Llvm.switch).operandSegmentSizes.values == #[1, 1, 0]
  : Except String Bool) = .ok true

