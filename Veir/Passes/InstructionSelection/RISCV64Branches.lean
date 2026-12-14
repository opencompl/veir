module

public import Veir.Pass
import Veir.Verifier
import Veir.Dialects.TreeMonotoneProved
import Veir.Passes.Matching
import Veir.Data.LLVM.Int.Lemmas
import Std

namespace Veir

/-!
  # Selecting gMIR branches for RISC-V

  The pass has a pure core, `convertModule`, written with folds over lists so
  that it can be reasoned about, and a thin `IO` wrapper around it.

  It works in two phases. First every `gmir.g_br` and `gmir.g_brcond` is replaced
  by a RISC-V branch whose operands are cast to registers. A `g_brcond` on a `g_icmp`
  becomes a compare-and-branch such as `riscv_cf.blt`, as in LLVM's
  `RISCVInstructionSelector::selectBRCOND`, and any other one a `riscv_cf.bnez`.
  Then the arguments of every block that is branched to become registers, with
  a cast back to their original type at the start of the block.

  A branch is left alone, together with the blocks it targets, when its
  operands do not fit a register or when a target is also reached by a terminator
  the pass does not rewrite. In strict mode, the default, the pass then
  fails; with `strict=false` the branch survives alongside the lowered ones.

  The pass does not lower `llvm.unreachable`, and fails on a module that has one.
  In strict mode it also fails on a module that does not verify, that has an
  operation the refinement proof does not cover (`OpCode.treeMonotoneProved`), or
  that has a `riscv_cf` branch already: on a module it succeeds on, it is proved
  to refine.
-/

/-- Whether a value of type `type` fits into a register without losing information. -/
public def fitsRegister (type : TypeAttr) : Bool :=
  match type.val with
  | .integerType intType => 0 < intType.bitwidth && intType.bitwidth ≤ 64
  | .byteType byteType => 0 < byteType.bitwidth && byteType.bitwidth ≤ 64
  | .llvmPointerType _ => true
  -- FIXME: Too conservative for structs. The RISC-V calling convention passes a
  -- struct of up to 8 bytes in one register and of up to 16 bytes in two. The
  -- lowering has to split such a struct into its registers in front of the
  -- branch and reassemble it in the successor before it can be admitted here.
  | _ => false

/-- An integer type fits a register when it has between one and 64 bits. -/
@[simp, grind =]
public theorem fitsRegister_integerType (type : IntegerType) :
    fitsRegister (.of IntegerType type) = (0 < type.bitwidth && type.bitwidth ≤ 64) := by
  simp only [fitsRegister, TypeAttr.of_val, Attribute.of_def, IsAttr.inject]

/-- A byte type fits a register when it has between one and 64 bits. -/
@[simp, grind =]
public theorem fitsRegister_byteType (type : LLVM.ByteType) :
    fitsRegister (.of LLVM.ByteType type) = (0 < type.bitwidth && type.bitwidth ≤ 64) := by
  simp only [fitsRegister, TypeAttr.of_val, Attribute.of_def, IsAttr.inject]

/-- A pointer type fits a register. -/
@[simp, grind =]
public theorem fitsRegister_llvmPointerType (type : LLVM.PointerType) :
    fitsRegister (.of LLVM.PointerType type) = true := by
  simp only [fitsRegister, TypeAttr.of_val, Attribute.of_def, IsAttr.inject]

/-- The types that fit a register: an integer or a byte of at most 64 bits, or a pointer. -/
public theorem fitsRegister_iff {type : TypeAttr} : fitsRegister type = true ↔
    (∃ t : IntegerType, type = .of IntegerType t ∧ 0 < t.bitwidth ∧ t.bitwidth ≤ 64) ∨
    (∃ t : LLVM.ByteType, type = .of LLVM.ByteType t ∧ 0 < t.bitwidth ∧ t.bitwidth ≤ 64) ∨
    (∃ t : LLVM.PointerType, type = .of LLVM.PointerType t) := by
  obtain ⟨attr, hattr⟩ := type
  cases attr <;> simp only [fitsRegister, TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    grind

/-- `op` is one of the two gMIR branches that the pass replaces. -/
@[expose]
public def OperationPtr.IsGmirBranch (op : OperationPtr) (ctx : IRContext OpCode) : Prop :=
  op.getOpType! ctx = .gmir .g_br ∨ op.getOpType! ctx = .gmir .g_brcond

public instance {op : OperationPtr} {ctx : IRContext OpCode} :
    Decidable (op.IsGmirBranch ctx) := by
  unfold OperationPtr.IsGmirBranch; infer_instance

/--
  Cast `operand` to a register with a cast inserted at `ip`, and append the
  cast to `casts`.
-/
public def castToReg (ip : InsertPoint) (acc : WfIRContext OpCode × Array OperationPtr)
    (operand : ValuePtr) : Except String (WfIRContext OpCode × Array OperationPtr) := do
  let (ctx, casts) := acc
  let some (ctx, cast) := WfRewriter.createOp! ctx
    Builtin.unrealized_conversion_cast #[RegisterType.mk] #[operand] #[]
    #[] default ip | throw "isel-br-riscv64: cannot cast a branch operand to a register"
  return (ctx, casts.push cast)

/--
  Append to `regs` a register holding `operand`: a cast of it to a register inserted at `ip`, or
  `x0` for `none`.
-/
public def regOf (ip : InsertPoint) (acc : WfIRContext OpCode × Array ValuePtr)
    (operand : Option ValuePtr) : Except String (WfIRContext OpCode × Array ValuePtr) := do
  let (ctx, regs) := acc
  match operand with
  | some operand =>
    let (ctx, casts) ← castToReg ip (ctx, #[]) operand
    return (ctx, regs.push (casts[0]!.getResult 0))
  | none =>
    let some (ctx, x0) := WfRewriter.createOp! ctx Rv64.get_register
      #[(RegisterType.mk .int (some 0) : TypeAttr)] #[] #[] #[] () ip
      | throw "isel-br-riscv64: cannot create x0"
    return (ctx, regs.push (x0.getResult 0))

/-- A conditional RISC-V branch. All of them take `RISCVBrProperties`. -/
public abbrev CondBranch := { op : Riscv_Cf // Riscv_Cf.propertiesOf op = RISCVBrProperties }

/--
  The RISC-V branch that takes its first successor when `icmp pred lhs rhs` holds, with its two
  operands, where `none` is `x0`, as LLVM's `getOperandsForBranch`. `rhsConstant` is the value of
  `rhs` if it is a constant. A comparison against `-1` or `1` that is one against `0` compares
  with `x0` instead, and `sgt`, `sle`, `ugt` and `ule` swap the operands.
-/
public def compareBranch (pred : Data.LLVM.IntPred) (lhs rhs : ValuePtr) (rhsConstant : Option Int) :
    CondBranch × Option ValuePtr × Option ValuePtr :=
  match pred, rhsConstant with
  -- `x > -1` is `x >= 0`.
  | .sgt, some (-1) => (⟨.bge, rfl⟩, some lhs, none)
  -- `x < 1` is `0 >= x`.
  | .slt, some 1 => (⟨.bge, rfl⟩, none, some lhs)
  | .eq, _ => (⟨.beq, rfl⟩, some lhs, some rhs)
  | .ne, _ => (⟨.bne, rfl⟩, some lhs, some rhs)
  | .slt, _ => (⟨.blt, rfl⟩, some lhs, some rhs)
  | .sge, _ => (⟨.bge, rfl⟩, some lhs, some rhs)
  | .ult, _ => (⟨.bltu, rfl⟩, some lhs, some rhs)
  | .uge, _ => (⟨.bgeu, rfl⟩, some lhs, some rhs)
  | .sgt, _ => (⟨.blt, rfl⟩, some rhs, some lhs)
  | .sle, _ => (⟨.bge, rfl⟩, some rhs, some lhs)
  | .ugt, _ => (⟨.bltu, rfl⟩, some rhs, some lhs)
  | .ule, _ => (⟨.bgeu, rfl⟩, some rhs, some lhs)

/-- Whether the RISC-V compare-and-branch `op` takes its first successor on `lhs` and `rhs`. -/
public def compareHolds (op : Riscv_Cf) (lhs rhs : BitVec 64) : Bool :=
  match op with
  | .beq => lhs == rhs
  | .bne => lhs != rhs
  | .blt => lhs.slt rhs
  | .bge => !lhs.slt rhs
  | .bltu => lhs.ult rhs
  | .bgeu => !lhs.ult rhs
  | _ => false

@[simp, grind =]
public theorem compareHolds_beq {lhs rhs : BitVec 64} : compareHolds .beq lhs rhs = (lhs == rhs) := by
  simp only [compareHolds]

@[simp, grind =]
public theorem compareHolds_bne {lhs rhs : BitVec 64} : compareHolds .bne lhs rhs = (lhs != rhs) := by
  simp only [compareHolds]

@[simp, grind =]
public theorem compareHolds_blt {lhs rhs : BitVec 64} : compareHolds .blt lhs rhs = (lhs.slt rhs) := by
  simp only [compareHolds]

@[simp, grind =]
public theorem compareHolds_bge {lhs rhs : BitVec 64} : compareHolds .bge lhs rhs = (!lhs.slt rhs) := by
  simp only [compareHolds]

@[simp, grind =]
public theorem compareHolds_bltu {lhs rhs : BitVec 64} : compareHolds .bltu lhs rhs = (lhs.ult rhs) := by
  simp only [compareHolds]

@[simp, grind =]
public theorem compareHolds_bgeu {lhs rhs : BitVec 64} : compareHolds .bgeu lhs rhs = (!lhs.ult rhs) := by
  simp only [compareHolds]

/-- `compareBranch` picks one of the six compare-and-branches. -/
public theorem compareBranch_mem {pred : Data.LLVM.IntPred} {lhs rhs : ValuePtr}
    {rhsConstant : Option Int} :
    (compareBranch pred lhs rhs rhsConstant).1.val ∈
      [Riscv_Cf.beq, .bne, .blt, .bge, .bltu, .bgeu] := by
  unfold compareBranch
  split <;> simp

/-- `compareBranch` compares `lhs`, `rhs` or `x0`. -/
public theorem compareBranch_operands {pred : Data.LLVM.IntPred} {lhs rhs : ValuePtr}
    {rhsConstant : Option Int} {value : Option ValuePtr} :
    (value = (compareBranch pred lhs rhs rhsConstant).2.1 ∨
      value = (compareBranch pred lhs rhs rhsConstant).2.2) →
    value = none ∨ value = some lhs ∨ value = some rhs := by
  unfold compareBranch
  split <;> simp <;> grind

/--
  The compare-and-branch that `compareBranch` picks takes its first successor
  exactly when the comparison it replaces holds, given the values in the
  registers of its two operands, where `none` is `x0`. A constant `rhs` holds its
  value.
-/
public theorem compareBranch_holds {pred : Data.LLVM.IntPred} {lhs rhs : ValuePtr}
    {rhsConstant : Option Int} {value : Option ValuePtr → BitVec 64} (hNone : value none = 0)
    (hConstant : ∀ c, rhsConstant = some c → value (some rhs) = BitVec.ofInt 64 c) :
    compareHolds (compareBranch pred lhs rhs rhsConstant).1.val
        (value (compareBranch pred lhs rhs rhsConstant).2.1)
        (value (compareBranch pred lhs rhs rhsConstant).2.2) =
      Data.LLVM.IntPred.eval pred (value (some lhs)) (value (some rhs)) := by
  unfold compareBranch
  split
  all_goals simp only [compareHolds, hNone, Data.LLVM.Int.IntPred.eval_eq, Data.LLVM.Int.IntPred.eval_ne,
    Data.LLVM.Int.IntPred.eval_ugt, Data.LLVM.Int.IntPred.eval_uge, Data.LLVM.Int.IntPred.eval_ult,
    Data.LLVM.Int.IntPred.eval_ule, Data.LLVM.Int.IntPred.eval_sgt, Data.LLVM.Int.IntPred.eval_sge,
    Data.LLVM.Int.IntPred.eval_slt, Data.LLVM.Int.IntPred.eval_sle]
  · rw [hConstant (-1) rfl]
    bv_decide
  · rw [hConstant 1 rfl]
    bv_decide
  all_goals bv_decide

/-- Whether a value of type `type` fills a register, so that comparing registers compares values. -/
public def fillsRegister (type : TypeAttr) : Bool :=
  match type.val with
  | .integerType intType => intType.bitwidth = 64
  | .llvmPointerType _ => true
  | _ => false

/-- The types that fill a register: an integer of 64 bits, or a pointer. -/
public theorem fillsRegister_iff {type : TypeAttr} : fillsRegister type = true ↔
    (∃ t : IntegerType, type = .of IntegerType t ∧ t.bitwidth = 64) ∨
    (∃ t : LLVM.PointerType, type = .of LLVM.PointerType t) := by
  obtain ⟨attr, hattr⟩ := type
  cases attr <;> simp only [fillsRegister, TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    grind

/--
  Match the condition of the `g_brcond` `branch` against `g_icmp pred lhs rhs`, and return the
  compare-and-branch that replaces both. The operands must fill a register, as they do once the
  `g_icmp` is legal. The compare-and-branch reads `lhs` and `rhs` where the branch is, so the
  `g_icmp` must come right before the branch and must not compare its own result: then the values
  it compared are still those of `lhs` and `rhs`.
-/
public def matchCompare (ctx : IRContext OpCode) (branch : OperationPtr) :
    Option (CondBranch × Option ValuePtr × Option ValuePtr) := do
  guard (branch.getOpType! ctx = OpCode.gmir .g_brcond)
  let cond := branch.getOperand! ctx 0
  let .opResult icmp := cond | none
  guard (branch.getPrevOp! ctx = some icmp.op)
  let (operands, props) ← matchOp icmp.op ctx GMIR.g_icmp 2
  guard (operands[0]! ≠ cond && operands[1]! ≠ cond)
  guard (fillsRegister (operands[0]!.getType! ctx))
  return compareBranch props.predicate operands[0]! operands[1]!
    (matchGConstantIntVal operands[1]! ctx)

/--
  The values whose registers the RISC-V branch that replaces `op` takes, where `none` is `x0`:
  those of the operands of `op`, except that a compare-and-branch takes the two compared values
  in place of the condition.
-/
public def regOperands (ctx : IRContext OpCode) (op : OperationPtr)
    (compare : Option (CondBranch × Option ValuePtr × Option ValuePtr)) : List (Option ValuePtr) :=
  let operands := (List.range (op.getNumOperands! ctx)).map (op.getOperand! ctx ·)
  match compare with
  | some (_, lhs, rhs) => lhs :: rhs :: (operands.drop 1).map some
  | none => operands.map some

/-- Without a compare, the registers are those of the operands. -/
public theorem regOperands_none {ctx : IRContext OpCode} {op : OperationPtr} :
    regOperands ctx op none =
      (List.range (op.getNumOperands! ctx)).map (fun i => some (op.getOperand! ctx i)) := by
  simp [regOperands]

/-- With a compare, the registers are those of the compared values and of the other operands. -/
public theorem regOperands_some {ctx : IRContext OpCode} {op : OperationPtr}
    {branch : CondBranch} {lhs rhs : Option ValuePtr} :
    regOperands ctx op (some (branch, lhs, rhs)) =
      lhs :: rhs :: (((List.range (op.getNumOperands! ctx)).map (op.getOperand! ctx ·)).drop 1).map
        some := by
  rfl

/-- Whether `op` is a branch the pass rewrites, or a RISC-V branch that is already lowered. -/
public def isLoweredBranch (ctx : WfIRContext OpCode) (op : OperationPtr) : Bool :=
  match op.getOpType! ctx.raw with
  | .gmir .g_br | .gmir .g_brcond | .riscv_cf _ => true
  | _ => false

/--
  The blocks that a terminator the pass does not rewrite branches to. Their
  arguments keep their types, since that terminator keeps passing them.
-/
public def blockedTargets (ctx : WfIRContext OpCode) : List BlockPtr :=
  ctx.raw.operations.keys.flatMap fun op =>
    if isLoweredBranch ctx op then [] else (op.getSuccessors! ctx.raw).toList

/-- Whether the arguments of `block` all fit a register, so it can be converted. -/
public def isConvertible (ctx : WfIRContext OpCode) (block : BlockPtr) : Bool :=
  (List.range (block.getNumArguments! ctx.raw)).all fun i =>
    fitsRegister ((ValuePtr.blockArgument { block := block, index := i }).getType! ctx.raw)

/--
  Whether the branch `op` can be lowered: its targets can all be converted, and
  every value it reads, its condition included, fits a register.
-/
public def branchFits (ctx : WfIRContext OpCode) (convertible : BlockPtr → Bool)
    (op : OperationPtr) : Bool :=
  (op.getSuccessors! ctx.raw).all convertible &&
    (op.getOperands! ctx.raw).all fun operand => fitsRegister (operand.getType! ctx.raw)

/--
  Remove from `convertible` the targets of every `g_br` and `g_brcond`
  among `ops` that `branchFits` does not accept. Such a branch is left alone and
  keeps passing values of their original types, so none of its targets may be
  converted. Removing a block can leave another branch alone, so this repeats
  until nothing changes, at most `fuel` times.
-/
public def dropTargetsOfUnlowered (ctx : WfIRContext OpCode) (ops : List OperationPtr) :
    Nat → List BlockPtr → List BlockPtr
  | 0, convertible => convertible
  | fuel + 1, convertible =>
    let convertibleSet := Std.HashSet.ofList convertible
    let dropped := ops.flatMap fun op =>
      let opType := op.getOpType! ctx
      let targets := (op.getSuccessors! ctx.raw).toList
      if (opType = OpCode.gmir .g_br || opType = OpCode.gmir .g_brcond) &&
          !branchFits ctx convertibleSet.contains op then targets else []
    if dropped.any convertibleSet.contains then
      let droppedSet := Std.HashSet.ofList dropped
      dropTargetsOfUnlowered ctx ops fuel (convertible.filter (!droppedSet.contains ·))
    else
      convertible

/--
  Replace the terminator `op` by its RISC-V counterpart if it is a `g_br` or
  a `g_brcond`, and leave any other operation alone. A branch that `branchFits` does not accept is left alone as well: one
  to a block that cannot be converted, or that reads a value that does not fit a
  register, such as a condition wider than 64 bits.
  `compareOf` gives the compare-and-branch that replaces a `g_brcond`, if any.
-/
public def convertBranch (convertible : BlockPtr → Bool)
    (compareOf : OperationPtr → Option (CondBranch × Option ValuePtr × Option ValuePtr))
    (ctx : WfIRContext OpCode) (op : OperationPtr) : Except String (WfIRContext OpCode) :=
  if ¬ op.IsGmirBranch ctx.raw then
    pure ctx
  else if !branchFits ctx convertible op then
    pure ctx
  else do
    let ip := InsertPoint.before op
    let compare := compareOf op
    let (ctx', regs) ← (regOperands ctx.raw op compare).foldlM (regOf ip) (ctx, #[])
    -- Read `op` in `ctx'`, which the casts leave it alone in: a read of `ctx` after the casts
    -- would make the first cast copy the whole context.
    let isBr := op.getOpType! ctx'.raw = OpCode.gmir .g_br
    let successors := op.getSuccessors! ctx'.raw
    let segments := (op.getProperties! ctx'.raw (OpCode.gmir .g_brcond) : GMIRBrCondProperties)
      |>.operandSegmentSizes
    let ctx' ←
      if isBr then
        match WfRewriter.createOp! ctx' Riscv_Cf.branch #[] regs successors #[] default ip with
        | some (ctx', _) => pure ctx'
        | none => throw "isel-br-riscv64: cannot create riscv_cf.branch"
      else
        -- A compare-and-branch takes the two compared values in front of the operands.
        let (branch, segments) : CondBranch × DenseArrayAttr := match compare with
          | some (branch, _, _) => (branch, { segments with values := #[1] ++ segments.values })
          | none => (⟨.bnez, rfl⟩, segments)
        let props : RISCVBrProperties := ⟨segments⟩
        match WfRewriter.createOp! ctx' branch.val #[] regs successors #[]
            (cast branch.property.symm props) ip with
        | some (ctx', _) => pure ctx'
        | none => throw "isel-br-riscv64: cannot create a conditional riscv_cf branch"
    return WfRewriter.eraseOp! ctx' op

/--
  Turn argument `i` of `block` into a register. A cast at the start of the
  block gives the rest of the block the value at its original type.
-/
public def convertBlockArgument (block : BlockPtr) (ctx : WfIRContext OpCode) (i : Nat)
    : Except String (WfIRContext OpCode) := do
  let bap : BlockArgumentPtr := { block := block, index := i }

  -- preserving the block argument's original type so the cast back from the
  -- register reproduces the correct type (e.g. i32 instead of i64)
  let origType := (ValuePtr.blockArgument bap).getType! ctx.raw

  let ctx := WfRewriter.setType! ctx bap (RegisterType.mk)
  let ip := InsertPoint.atStart! block ctx.raw
  let some (ctx, cast) := WfRewriter.createOp! ctx
    (OpCode.builtin .unrealized_conversion_cast)
    #[origType] #[] #[] #[] default ip
    | throw "isel-br-riscv64: cannot cast a block argument back to its type"
  let ctx := WfRewriter.replaceValue! ctx bap (cast.getResult 0)
  return WfRewriter.pushOperand! ctx cast bap

/-- Turn the arguments of `block` into registers. -/
public def convertBlock (ctx : WfIRContext OpCode) (block : BlockPtr)
    : Except String (WfIRContext OpCode) :=
  -- Add casts in order of block arguments
  (List.range (block.getNumArguments! ctx.raw)).reverse.foldlM (convertBlockArgument block) ctx

/--
  The pure core of the pass. The operations to visit, the blocks that can be
  converted and the compares to fuse with a branch are fixed up front, so the
  operations the pass creates are not visited.
-/
public def convertModule (ctx : WfIRContext OpCode) : Except String (WfIRContext OpCode) := do
  let ops := ctx.raw.operations.keys
  let blocks := ctx.raw.blocks.keys
  let blocked := Std.HashSet.ofList (blockedTargets ctx)
  -- Each round that changes something removes a block, so this many suffice.
  let convertible := dropTargetsOfUnlowered ctx ops (blocks.length + 1)
    -- A block that nothing branches to keeps its arguments: an entry block's
    -- are the parameters of its function.
    (blocks.filter fun block => !blocked.contains block && isConvertible ctx block &&
      block.hasPredecessor! ctx.raw)
  -- As a set, so that each lookup below does not walk the list.
  let convertibleSet := Std.HashSet.ofList convertible
  -- The compares are matched in the module the pass was given.
  let compares := Std.HashMap.ofList
    (ops.filterMap fun op => (matchCompare ctx.raw op).map (op, ·))
  let lowered ← ops.foldlM (convertBranch convertibleSet.contains (compares[·]?)) ctx
  convertible.foldlM convertBlock lowered

/-! # Pass implementation -/

/-- Whether `op` is a `riscv_cf` operation with successors: a branch lowered already. -/
public def isRiscvBranch (ctx : WfIRContext OpCode) (op : OperationPtr) : Bool :=
  match op.getOpType! ctx.raw with
  | .riscv_cf _ => op.getNumSuccessors! ctx.raw != 0
  | _ => false

/--
  The checks on the module the pass is given: it has no `llvm.unreachable`, and in
  strict mode it verifies with `root` as its root, the refinement proof covers
  each of its operations, and it has no `riscv_cf` branch, which strict mode would
  otherwise accept as lowered.
-/
public def ISelBrPass.checkInput (strict : Bool) (ctx : WfIRContext OpCode)
    (root : OperationPtr) : Except String Unit := do
  if ctx.raw.operations.keys.any (·.getOpType! ctx.raw = OpCode.llvm .unreachable) then
    throw "isel-br-riscv64: cannot lower llvm.unreachable"
  if strict then
    ctx.verify root
    if ctx.raw.operations.keys.any fun o => !(o.getOpType! ctx.raw).treeMonotoneProved then
      throw "isel-br-riscv64: the refinement proof does not cover an operation of the module"
    if ctx.raw.operations.keys.any (isRiscvBranch ctx) then
      throw "isel-br-riscv64: the module has a riscv_cf branch already"

/--
  The pass on the module `root`, without IO: `checkInput`, `convertModule`, and in
  strict mode the check that no branch but a RISC-V one remains.
-/
public def ISelBrPass.run (strict : Bool) (ctx : WfIRContext OpCode) (root : OperationPtr) :
    Except String (WfIRContext OpCode) := do
  ISelBrPass.checkInput strict ctx root
  let ctx ← convertModule ctx
  -- In strict mode, no branch but a RISC-V one may remain.
  if strict then
    for o in ctx.raw.operations.keys do
      if !isLoweredBranch ctx o && o.getNumSuccessors! ctx.raw ≠ 0 then
        throw "isel-br-riscv64: cannot lower a branch other than g_br or g_brcond"
    for o in ctx.raw.operations.keys do
      let opType := o.getOpType! ctx.raw
      if opType = OpCode.gmir .g_br || opType = OpCode.gmir .g_brcond then
        throw "isel-br-riscv64: a branch operand does not fit a register"
  return ctx

/-- `ISelBrPass.run`, and in strict mode the verification of its output, so that the next pass
finds a verified module. -/
public def ISelBrPass.runVerified (strict : Bool) (ctx : WfIRContext OpCode) (root : OperationPtr) :
    Except String (WfIRContext OpCode) := do
  let ctx ← ISelBrPass.run strict ctx root
  if strict then ctx.verify root
  return ctx

public def ISelBrPass.impl (strict : Bool) (ctx : WfIRContext OpCode) (op : OperationPtr)
    (_ : op.InBounds ctx.raw) : ExceptT String IO (WfIRContext OpCode) :=
  ExceptT.mk (pure (ISelBrPass.runVerified strict ctx op))

public def IselBrRISCV64 : Pass OpCode :=
  { name := "isel-br-riscv64"
    description :=
      "Select gMIR branch instructions for RISCV 64."
    options := .ofList [
      ("strict", { description := "Fail if not all branches could be lowered.",
                   defaultValue := true })]
    run := fun options => ISelBrPass.impl ((options.get? "strict").getD true) }
