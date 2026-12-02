module

public import Veir.Pass
import Veir.Passes.Matching
import Veir.PatternRewriter.Puddle.Builders
import Veir.PatternRewriter.Puddle.Execution
import Std
import Veir.Rewriter.OperationScope
import Veir.Rewriter.ContextExtension

namespace Veir

/-!
  # Selecting gMIR branches for RISC-V

  The pass has a pure core, `convertModule`, written with folds over lists so
  that it can be reasoned about, and a thin `IO` wrapper around it.

  It works in two phases. First every `gmir.g_br` and `gmir.g_brcond` is replaced
  by a RISC-V branch whose operands are cast to registers, and every
  `llvm.unreachable` by `riscv_cf.unreachable`. A `g_brcond` on a `g_icmp`
  becomes a compare-and-branch such as `riscv_cf.blt`, as in LLVM's
  `RISCVInstructionSelector::selectBRCOND`, and any other one a `riscv_cf.bnez`.
  Then the arguments of every block that is branched to become registers, with
  a cast back to their original type at the start of the block.

  A branch is left alone, together with the blocks it targets, when its
  operands do not fit a register or when a target is also reached by a terminator
  the pass does not rewrite. In strict mode, the default, the pass then
  fails; with `strict=false` the branch survives alongside the lowered ones.
-/

/-- Whether a value of type `type` fits into a register without losing information. -/
def fitsRegister (type : TypeAttr) : Bool :=
  match type.val with
  | .integerType intType => 0 < intType.bitwidth && intType.bitwidth ≤ 64
  | .byteType byteType => 0 < byteType.bitwidth && byteType.bitwidth ≤ 64
  | .llvmPointerType _ => true
  -- FIXME: Too conservative for structs. The RISC-V calling convention passes a
  -- struct of up to 8 bytes in one register and of up to 16 bytes in two. The
  -- lowering has to split such a struct into its registers in front of the
  -- branch and reassemble it in the successor before it can be admitted here.
  | _ => false

/--
  Cast `operand` to a register with a cast inserted at `ip`, and append the
  cast to `casts`.
-/
structure BranchRegistersOf (oldBounds : GenericPtr → Prop) where
  extension : ContextExtensionOf (OpInfo := OpCode) oldBounds
  regs : Array ValuePtr
  regsIn : ∀ v ∈ regs, v.InBounds extension.ctx.raw

abbrev BranchRegisters (initial : WfIRContext OpCode) :=
  BranchRegistersOf (fun ptr => ptr.InBounds initial.raw)

/-- Append one certified register while retaining all preceding registers. -/
def regOf {initial : WfIRContext OpCode} (ip : InsertPoint) (acc : BranchRegisters initial)
    (operand : Option ValuePtr)
    (hoperand : operand.maybe ValuePtr.InBounds acc.extension.ctx.raw)
    (hip : ip.InBounds acc.extension.ctx.raw) : Except String (BranchRegisters initial) := do
  let ⟨code, props⟩ : (code : OpCode) × propertiesOf code := match operand with
    | some _ => ⟨.builtin .unrealized_conversion_cast, ()⟩
    | none => ⟨.rv64 .get_register, ()⟩
  let type : TypeAttr := RegisterType.mk .int (if operand.isNone then some 0 else none)
  rlet some (next, op) := acc.extension.createOp code #[type] operand.toArray #[] #[] props (some ip)
    (hoper := by cases operand <;> simp_all)
    | throw "isel-br-riscv64: cannot materialize a branch register"
  return {
    extension := next
    regs := acc.regs.push (op.getResult 0)
    regsIn := by
      intro v hv
      simp only [Array.mem_push] at hv
      rcases hv with hv | rfl
      · have h := acc.regsIn v hv
        grind
      · grind }

/-- A conditional RISC-V branch. All of them take `RISCVBrProperties`. -/
abbrev CondBranch := { op : Riscv_Cf // Riscv_Cf.propertiesOf op = RISCVBrProperties }

/--
  The RISC-V branch that takes its first successor when `icmp pred lhs rhs` holds, with its two
  operands, where `none` is `x0`, as LLVM's `getOperandsForBranch`. `rhsConstant` is the value of
  `rhs` if it is a constant. A comparison against `-1` or `1` that is one against `0` compares
  with `x0` instead, and `sgt`, `sle`, `ugt` and `ule` swap the operands.
-/
def compareBranch (pred : Data.LLVM.IntPred) (lhs rhs : ValuePtr) (rhsConstant : Option Int) :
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

/-- Whether a value of type `type` fills a register, so that comparing registers compares values. -/
def fillsRegister (type : TypeAttr) : Bool :=
  match type.val with
  | .integerType intType => intType.bitwidth = 64
  | .llvmPointerType _ => true
  | _ => false

private theorem compareBranch_inBounds (ctx : IRContext OpCode)
    {lhs rhs : ValuePtr} {pred : Data.LLVM.IntPred} {constant : Option Int}
    (hl : lhs.InBounds ctx) (hr : rhs.InBounds ctx) :
    (compareBranch pred lhs rhs constant).2.1.maybe ValuePtr.InBounds ctx ∧
    (compareBranch pred lhs rhs constant).2.2.maybe ValuePtr.InBounds ctx := by
  cases pred <;> cases constant <;> simp only [compareBranch]
  all_goals repeat' split
  all_goals grind

/-- Match a compare-and-branch, retaining certificates for its register operands. -/
def matchCompare (ctx : IRContext OpCode) (cond : ValuePtr)
    (hcond : cond.InBounds ctx) (hctx : ctx.FieldsInBounds) :
    Option {result : CondBranch × Option ValuePtr × Option ValuePtr //
      result.2.1.maybe ValuePtr.InBounds ctx ∧ result.2.2.maybe ValuePtr.InBounds ctx} := do
  rlet .opResult icmp := cond | none
  rlet! (operands, props) ← matchOp icmp.op ctx GMIR.g_icmp 2
  let lhs := operands[0]'(by grind)
  let rhs := operands[1]'(by grind)
  have hlhs : lhs.InBounds ctx := by grind
  have hrhs : rhs.InBounds ctx := by grind
  guard (fillsRegister (lhs.getType ctx hlhs))
  let result := compareBranch props.predicate lhs rhs (matchGConstantIntVal rhs ctx hrhs)
  return ⟨result, compareBranch_inBounds ctx hlhs hrhs⟩

private theorem branchSources_inBounds (ctx : IRContext OpCode)
    (operands : List ValuePtr) (compare : Option (CondBranch × Option ValuePtr × Option ValuePtr))
    (hoper : ∀ v ∈ operands, v.InBounds ctx)
    (hcompare : compare.maybe (fun result ctx =>
      result.2.1.maybe ValuePtr.InBounds ctx ∧ result.2.2.maybe ValuePtr.InBounds ctx) ctx) :
    ∀ operand ∈ (match compare with
      | some (_, lhs, rhs) => lhs :: rhs :: (operands.drop 1).map some
      | none => operands.map some), operand.maybe ValuePtr.InBounds ctx := by
  cases compare <;> grind

/-- Whether `op` is a branch the pass rewrites, or a RISC-V branch that is already lowered. -/
def isLoweredBranch (ctx : WfIRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx.raw := by grind) : Bool :=
  match op.getOpType ctx.raw with
  | .gmir .g_br | .gmir .g_brcond | .riscv_cf _ => true
  | _ => false

/--
  The blocks that a terminator the pass does not rewrite branches to. Their
  arguments keep their types, since that terminator keeps passing them.
-/
def blockedTargets (ctx : WfIRContext OpCode) : List BlockPtr :=
  ctx.raw.operationPtrs.toList.flatMap fun op =>
    if isLoweredBranch ctx op.val op.property then [] else (op.val.getSuccessors ctx.raw op.property).toList

/-- Whether the arguments of `block` all fit a register, so it can be converted. -/
def isConvertible (ctx : WfIRContext OpCode) (block : BlockPtr)
    (hblock : block.InBounds ctx.raw := by grind) : Bool :=
  (block.argumentPtrs ctx.raw hblock).toList.all fun argument =>
    fitsRegister (argument.val.getType ctx.raw argument.property)

/--
  Remove from `convertible` the targets of every `g_br` and `g_brcond`
  among `ops` that has a target outside of it. Such a branch is left alone and
  keeps passing values of their original types, so none of its targets may be
  converted. Removing a block can leave another branch alone, so this repeats
  until nothing changes, at most `fuel` times.
-/
def dropTargetsOfUnlowered (ctx : WfIRContext OpCode)
    (ops : List {op : OperationPtr // op.InBounds ctx.raw}) :
    Nat → List BlockPtr → List BlockPtr
  | 0, convertible => convertible
  | fuel + 1, convertible =>
    let convertibleSet := Std.HashSet.ofList convertible
    let dropped := ops.flatMap fun op =>
      let opType := op.val.getOpType ctx.raw op.property
      let targets := (op.val.getSuccessors ctx.raw op.property).toList
      if (opType = OpCode.gmir .g_br || opType = OpCode.gmir .g_brcond) &&
          !targets.all convertibleSet.contains then targets else []
    if dropped.any convertibleSet.contains then
      let droppedSet := Std.HashSet.ofList dropped
      dropTargetsOfUnlowered ctx ops fuel (convertible.filter (!droppedSet.contains ·))
    else
      convertible

/-- `llvm.unreachable` -> `riscv_cf.unreachable`. -/
def unreachable_pattern : Puddle.Pattern OpCode :=
  Puddle.Pattern.Builder
    (do
      let _ ← Puddle.MatchProg.root (.llvm .unreachable) #[] #[]
      return ())
    (fun () => do
      let _ ← Puddle.CreateProg.operation (.riscv_cf .unreachable) #[] #[]
      return ())
    (fun () => ⟨#[]⟩)

/--
  Replace the terminator `op` by its RISC-V counterpart if it is a `g_br`,
  a `g_brcond` or an `llvm.unreachable`, and leave any other operation
  alone. The operands are cast to registers in front of the new branch. A
  branch to a block that cannot be converted is left alone as well.
-/
def convertBranch {initial : WfIRContext OpCode} (convertible : BlockPtr → Bool)
    (scope : OperationScope initial) (op : OperationPtr) (hop : op.InBounds scope.ctx.raw) :
    Except String (OperationScope initial) := do
  let ctx := scope.ctx
  let opType := op.getOpType ctx.raw
  if opType = OpCode.llvm .unreachable then
    rlet some (next, _) := scope.createOp (.riscv_cf .unreachable) #[] #[] #[] #[] ()
      (some (.before op)) | throw "isel-br-riscv64: cannot create riscv_cf.unreachable"
    if hregions : op.getNumRegions next.ctx.raw = 0 then
      if huses : !op.hasUses next.ctx.raw then
        have hopNext : op.InBounds next.ctx.raw := by grind
        return next.eraseOp op
          (fun _ => hregions)
          (fun _ => huses) hopNext
    throw "isel-br-riscv64: cannot erase llvm.unreachable"
  if opType != OpCode.gmir .g_br && opType != OpCode.gmir .g_brcond then return scope
  if !(op.getSuccessors ctx.raw).all convertible then return scope
  let ip := InsertPoint.before op
  let operands := (op.getOperands ctx.raw).toList
  let successors := op.getSuccessors ctx.raw
  let condProps : propertiesOf GMIR.g_brcond :=
    if hcond : opType = OpCode.gmir .g_brcond then op.getProperties ctx.raw (OpCode.gmir .g_brcond)
    else default
  have hoper : ∀ value ∈ operands, value.InBounds ctx.raw := by grind
  let compareBounded : Option {result : CondBranch × Option ValuePtr × Option ValuePtr //
      result.2.1.maybe ValuePtr.InBounds ctx.raw ∧ result.2.2.maybe ValuePtr.InBounds ctx.raw} :=
    if opType = OpCode.gmir .g_brcond then do
      rlet! condition ← operands[0]?
      have hcondition := hoper condition (List.mem_of_getElem? (i := 0) (by assumption))
      matchCompare ctx.raw condition hcondition (by grind)
    else none
  let compare : Option (CondBranch × Option ValuePtr × Option ValuePtr) := compareBounded.map (·.val)
  let sources : List (Option ValuePtr) := match compare with
    | some (_, lhs, rhs) => lhs :: rhs :: (operands.drop 1).map some
    | none => operands.map some
  have hcompare : compare.maybe (fun result ctx =>
      result.2.1.maybe ValuePtr.InBounds ctx ∧ result.2.2.maybe ValuePtr.InBounds ctx) ctx.raw := by
    rw [Option.maybe_def]
    intro result hresult
    obtain ⟨bounded, _, rfl⟩ := Option.map_eq_some_iff.mp hresult
    exact bounded.property
  have hsources : ∀ (operand : Option ValuePtr), operand ∈ sources → operand.maybe ValuePtr.InBounds ctx.raw :=
    branchSources_inBounds ctx.raw operands compare (by grind) hcompare
  let mut acc : BranchRegisters ctx := ⟨ContextExtension.refl ctx, #[], by simp⟩
  for element in (sources.attach : List {operand : Option ValuePtr // operand ∈ sources}) do
    let operand := element.val
    have hmem := element.property
    have hbase := hsources operand hmem
    have hcurrent : operand.maybe ValuePtr.InBounds acc.extension.ctx.raw := by
      rw [Option.maybe_def]
      intro value hvalue
      exact acc.extension.value_inBounds ((Option.maybe_def _ _ _).mp hbase value hvalue)
    acc ← regOf ip acc operand hcurrent (by simpa [ip] using acc.extension.operation_inBounds hop)
  have hip : ip.InBounds acc.extension.ctx.raw := by
    simpa [ip] using acc.extension.operation_inBounds hop
  have hsucc : ∀ block ∈ successors, block.InBounds acc.extension.ctx.raw := by
    intro block hmem
    apply acc.extension.block_inBounds
    exact OperationPtr.getSuccessors_inBounds (by grind) hop hmem
  let extension ←
    if opType = OpCode.gmir .g_br then do
      rlet some successor := successors[0]?
        | throw "isel-br-riscv64: missing unconditional successor"
      have hsuccessor : (successor : BlockPtr).InBounds ctx.raw := by
        apply OperationPtr.getSuccessors_inBounds (by grind) hop
        grind [Array.mem_of_getElem?]
      rlet some (next, _) := acc.extension.createOp (OpCode.riscv_cf .branch) #[] acc.regs
        #[successor] #[] () (some ip) (hoper := acc.regsIn)
        (hsucc := by simpa only [Array.forall_mem_singleton] using acc.extension.block_inBounds hsuccessor)
        | throw "isel-br-riscv64: cannot create riscv_cf.branch"
      pure next
    else do
      let segments := condProps.operandSegmentSizes
      let (branch, segments) : CondBranch × DenseArrayAttr := match compare with
        | some (branch, _, _) => (branch, { segments with values := #[1] ++ segments.values })
        | none => (⟨.bnez, rfl⟩, segments)
      let props : RISCVBrProperties := ⟨segments⟩
      rlet some (next, _) := acc.extension.createOp (OpCode.riscv_cf branch.val) #[] acc.regs
        successors #[] (cast branch.property.symm props) (some ip) (hoper := acc.regsIn) (hsucc := hsucc)
        | throw "isel-br-riscv64: cannot create a conditional riscv_cf branch"
      pure next
  let next := scope.extend extension
  have hopNow := extension.operation_inBounds hop
  if hregions : op.getNumRegions next.ctx.raw = 0 then
    if huses : !op.hasUses next.ctx.raw then
      have hopNext : op.InBounds next.ctx.raw := by simpa [next] using hopNow
      return next.eraseOp op
        (fun _ => hregions)
        (fun _ => huses) hopNext
  return next

/--
  Turn argument `i` of `block` into a register. A cast at the start of the
  block gives the rest of the block the value at its original type.
-/
def convertBlockArgument (block : BlockPtr) (ctx : WfIRContext OpCode) (argument : ValuePtr)
    (hblock : block.InBounds ctx.raw) (harg : argument.InBounds ctx.raw) :
    Except String (ContextExtension ctx) := do
  let origType := argument.getType ctx.raw
  let extension := (ContextExtension.refl ctx).setType argument RegisterType.mk (by simpa using harg)
  have hblockNow : block.InBounds extension.ctx.raw := by
    have h := extension.preserves (.block block) (by simpa using hblock)
    simpa using h
  let ip := InsertPoint.atStart block extension.ctx.raw (by grind)
  rlet some (next, cast) := extension.createOp (OpCode.builtin .unrealized_conversion_cast)
    #[origType] #[] #[] #[] () (some ip)
    | throw "isel-br-riscv64: cannot cast a block argument back to its type"
  rlet some replaced := next.replaceValue argument (cast.getResult 0) (next.value_inBounds harg)
    (by apply ContextExtension.createOp_result_inBounds; assumption; simp)
    | throw "isel-br-riscv64: argument cast must define a distinct value"
  return replaced.pushOperand cast argument (by grind) (by grind)

/--
  Turn the arguments of `block` into registers, unless nothing branches to it
  or it cannot be converted.
-/
def convertBlock (convertible : BlockPtr → Bool) (ctx : WfIRContext OpCode) (block : BlockPtr)
    (hblock : block.InBounds ctx.raw) : Except String (ContextExtension ctx) := do
  let mut extension := ContextExtension.refl ctx
  if !block.hasPredecessor ctx.raw then return extension
  if !convertible block then return extension
  for argument in (block.argumentPtrs ctx.raw hblock).reverse do
    have hblockNow : block.InBounds extension.ctx.raw := by
      have h := extension.preserves (.block block) (by simpa using hblock)
      simpa using h
    let next ← convertBlockArgument block extension.ctx argument.val hblockNow
      (extension.value_inBounds argument.property)
    extension := extension.trans next
  return extension

/--
  The pure core of the pass. The operations and blocks to visit, and the blocks
  that can be converted, are fixed up front, so the operations the pass creates
  are not visited again.
-/
def convertModule (ctx : WfIRContext OpCode) : Except String (OperationScope ctx) := do
  let (operationSnapshot, blockSnapshot) := ctx.raw.pointerSnapshot
  let ops := operationSnapshot.toList
  let blocks := blockSnapshot.toList
  let blocked := Std.HashSet.ofList (blockedTargets ctx)
  -- Each round that changes something removes a block, so this many suffice.
  let convertible := dropTargetsOfUnlowered ctx ops (blocks.length + 1)
    ((blocks.filter fun block => !blocked.contains block.val &&
      isConvertible ctx block.val block.property).map (·.val))
  -- As a set, so that each lookup below does not walk the list.
  let convertible := Std.HashSet.ofList convertible
  let mut scope := OperationScope.start ctx
  for op in operationSnapshot do
    if hnot : op.val ∉ scope.deleted then
      scope ← convertBranch convertible.contains scope op.val (scope.survives op.val op.property hnot)
  for block in blockSnapshot do
    let extension ← convertBlock convertible.contains scope.ctx block.val (scope.blocks block.val block.property)
    scope := scope.extend extension
  return scope

/-! # Pass implementation -/

def ISelBrPass.impl (strict : Bool) (ctx : WfIRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx.raw) : ExceptT String IO {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := do
  let scope ← match convertModule ctx with
    | .ok scope => pure scope
    | .error message => throw message
  let ctx := scope.ctx
  -- In strict mode, no branch but a RISC-V one may remain.
  if strict then
    for o in ctx.raw.operationPtrs do
      if !isLoweredBranch ctx o.val o.property && o.val.getNumSuccessors ctx.raw o.property ≠ 0 then
        throw "isel-br-riscv64: cannot lower a branch other than g_br or g_brcond"
    for o in ctx.raw.operationPtrs do
      let opType := o.val.getOpType ctx.raw o.property
      if opType = OpCode.gmir .g_br || opType = OpCode.gmir .g_brcond then
        throw "isel-br-riscv64: a branch operand does not fit a register"
  match scope.finish op hop with
  | .ok result => return result
  | .error message => throw message

public def IselBrRISCV64 : Pass OpCode :=
  { name := "isel-br-riscv64"
    description :=
      "Select gMIR branch instructions for RISCV 64."
    options := .ofList [
      ("strict", { description := "Fail if not all branches could be lowered.",
                   defaultValue := true })]
    run := fun options => ISelBrPass.impl ((options.get? "strict").getD true) }
