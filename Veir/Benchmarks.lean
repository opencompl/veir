module

public import Veir.PatternRewriter.Basic
public import Veir.GlobalOpInfo
public import Veir.Rewriter.ContextExtension

import Veir.Printer
import Veir.Meta.Tactic.ReadCertificates
import all Veir.Rewriter.WfRewriter.Basic

meta import Veir.GlobalOpInfo
meta import Veir.PatternRewriter.Basic
meta import Veir.Printer

public section

open Veir

open Attribute

set_option warn.sorry false

namespace Veir.Benchmarks

/-- The properties of an `i32` `arith.constant` with value `v`. -/
def i32Const (v : Int) : ArithConstantProperties :=
  .int (IntegerAttr.mk v (IntegerType.signless 32))

structure Xoshiro256PP where
  s0 : UInt64
  s1 : UInt64
  s2 : UInt64
  s3 : UInt64

namespace Xoshiro256PP

@[always_inline]
def rol64 (x : UInt64) (k : UInt64) :=
  (x <<< k) ||| (x >>> (64 - k))

@[always_inline]
def step (self : Xoshiro256PP) : UInt64 × Xoshiro256PP :=
  let (s0, s1, s2, s3) := (self.s0, self.s1, self.s2, self.s3)

  let result := rol64 (s0 + s3) 23 + s0
  let t := s1 <<< 17

  let s2 := s2 ^^^ s0
  let s3 := s3 ^^^ s1
  let s1 := s1 ^^^ s2
  let s0 := s0 ^^^ s3

  let s2 := s2 ^^^ t
  let s3 := rol64 s3 45

  (result, { s0, s1, s2, s3 })

@[always_inline]
def new (seed : Nat) : Xoshiro256PP :=
  let state := {
    s0 := 0xa88f8a3be644a802,
    s1 := 0x7f9ce0f5c6c0e39e,
    s2 := 0x9fecbfa76b135110,
    s3 := 0x6bcf817f7dd191dc ^^^ seed.toUInt64
  }

  step state |>.snd

@[always_inline]
def run {m : Type -> Type} [Functor m] {α : Type} (action : StateT Xoshiro256PP m α) (seed : Nat := 42) : m α :=
  StateT.run' action (new seed)

end Xoshiro256PP

section Xoshiro256PPMonadic

variable {m : Type -> Type} [MonadStateOf Xoshiro256PP m] [Bind m] [Pure m]

@[always_inline]
def randU64 : m UInt64 :=
  modifyGetThe Xoshiro256PP Xoshiro256PP.step

@[always_inline]
def randNat63 : m Nat :=
  return ((←randU64) &&& 0x7FFF_FFFF_FFFF_FFFF).toNat

@[always_inline]
def randBool (pc : Nat := 50) : m Bool :=
  return (←randNat63) % 100 < pc

@[always_inline]
def randIdx {α : Type} (arr : Array α) : m (Option α) :=
  return arr[(←randNat63) % arr.size]?

end Xoshiro256PPMonadic

/-- Read an operand with its allocation authority; malformed arities fail locally. -/
private def operandValue? (ctx : WfIRContext OpCode) (op : OperationPtr) (index : Nat)
    (hop : op.InBounds ctx.raw) : Option {value : ValuePtr // value.InBounds ctx.raw} :=
  (op.getOperands ctx.raw hop).attach[index]?.map fun operand =>
    ⟨operand.val, OperationPtr.getOperands_inBounds ctx.wellFormed.inBounds hop operand.property⟩

/-- The allocated producer of an allocated operation result, if any. -/
private def producer? (ctx : WfIRContext OpCode) (value : ValuePtr)
    (hvalue : value.InBounds ctx.raw) : Option {op : OperationPtr // op.InBounds ctx.raw} :=
  match value with
  | .opResult result => some ⟨result.op, by grind⟩
  | .blockArgument _ => none

namespace Pattern

def addIConstantFolding (rewriter: PatternRewriter OpCode) (op: OperationPtr) (hop : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  -- Check that the operation is an arith.addi operation
  if op.getOpType rewriter.ctx.raw hop ≠ .arith .addi then
    return rewriter

  -- Get the lhs and check that it is a constant
  let ⟨lhsValuePtr, hlhsValue⟩ ← operandValue? rewriter.ctx op 0 hop
  let lhsProducer ← producer? rewriter.ctx lhsValuePtr hlhsValue
  let lhsOp := lhsProducer.val
  have hlhsOp := lhsProducer.property
  let lhsOpType := lhsOp.getOpType rewriter.ctx.raw
  rlet .arith .constant := lhsOpType | some rewriter

  -- Get the rhs and check that it is a constant
  let ⟨rhsValuePtr, hrhsValue⟩ ← operandValue? rewriter.ctx op 1 hop
  let rhsProducer ← producer? rewriter.ctx rhsValuePtr hrhsValue
  let rhsOp := rhsProducer.val
  have hrhsOp := rhsProducer.property
  let rhsOpType := rhsOp.getOpType rewriter.ctx.raw
  rlet .arith .constant := rhsOpType | some rewriter

  -- Sum both constant values
  let lhsVal := (lhsOp.getProperties rewriter.ctx.raw Arith.constant).intAttr?.get!.value
  let rhsVal := (rhsOp.getProperties rewriter.ctx.raw Arith.constant).intAttr?.get!.value
  let newVal := i32Const (lhsVal + rhsVal)
  let (rewriter, newOp) ← rewriter.createOp (.arith .constant) #[IntegerType.signless 32] #[] #[] #[] newVal (some $ .before op) sorry sorry sorry sorry
  let mut rewriter ← rewriter.replaceOp op newOp sorry sorry sorry sorry sorry

  if !lhsValuePtr.hasUses rewriter.ctx.raw (by sorry) then
    rewriter := rewriter.eraseOp lhsOp sorry sorry sorry
  if !rhsValuePtr.hasUses rewriter.ctx.raw (by sorry) then
    rewriter := rewriter.eraseOp rhsOp sorry sorry sorry
  return rewriter

def addIConstantFoldingLocal (ctx: WfIRContext OpCode) (op : OperationPtr) (hop : op.InBounds ctx.raw) :
    Option (LocalRewriteResult ctx) := do
  -- Check that the operation is an `arith.addi` operation
  let .arith .addi := op.getOpType ctx.raw hop
    | some { ctx := ctx, replacements := none }
  -- Get the lhs and check that it is a constant
  let ⟨lhsValuePtr, hlhsValue⟩ ← operandValue? ctx op 0 hop
  let lhsProducer ← producer? ctx lhsValuePtr hlhsValue
  let lhsOp := lhsProducer.val
  have hlhsOp := lhsProducer.property
  let lhsOpType := lhsOp.getOpType ctx.raw
  rlet .arith .constant := lhsOpType
    | some { ctx := ctx, replacements := none }

  -- Get the rhs and check that it is a constant
  let ⟨rhsValuePtr, hrhsValue⟩ ← operandValue? ctx op 1 hop
  let rhsProducer ← producer? ctx rhsValuePtr hrhsValue
  let rhsOp := rhsProducer.val
  have hrhsOp := rhsProducer.property
  let rhsOpType := rhsOp.getOpType ctx.raw
  rlet .arith .constant := rhsOpType
    | some { ctx := ctx, replacements := none }

  -- Sum both constant values
  let lhsVal := (lhsOp.getProperties ctx.raw Arith.constant).intAttr?.get!.value
  let rhsVal := (rhsOp.getProperties ctx.raw Arith.constant).intAttr?.get!.value
  let newVal := i32Const (lhsVal + rhsVal)
  rlet! (ctx, newOp) ← WfRewriter.createOp ctx Arith.constant #[IntegerType.signless 32] #[] #[] #[] newVal none sorry sorry sorry sorry
  have hcount : newOp.getNumResults! ctx.raw = 1 := by grind
  have hnew : newOp.InBounds ctx.raw := by grind
  have hvalue : (newOp.getResult 0 : ValuePtr).InBounds ctx.raw := by
    apply (ValuePtr.inBounds_opResult _ _).mpr
    exact OperationPtr.getResult_inBounds newOp hnew 0 (by grind)
  return {
    ctx := ctx
    replacements := some (#[newOp], #[newOp.getResult 0])
    operationsIn := by grind only [Array.mem_singleton]
    valuesIn := by grind only [Array.mem_singleton]
  }

def addIZeroFolding (rewriter: PatternRewriter OpCode) (op: OperationPtr) (hop : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  if op.getOpType rewriter.ctx.raw hop ≠ .arith .addi then
    return rewriter

  -- Get the rhs and check that it is the constant 0
  let ⟨rhsValuePtr, hrhsValue⟩ ← operandValue? rewriter.ctx op 1 hop
  let rhsProducer ← producer? rewriter.ctx rhsValuePtr hrhsValue
  let rhsOp := rhsProducer.val
  have hrhsOp := rhsProducer.property
  let rhsOpType := rhsOp.getOpType rewriter.ctx.raw
  rlet .arith .constant := rhsOpType | some rewriter
  if (rhsOp.getProperties rewriter.ctx.raw Arith.constant).intAttr?.get!.value ≠ 0 then
    return rewriter

  -- Get the lhs value
  let ⟨lhsValuePtr, hlhsValue⟩ ← operandValue? rewriter.ctx op 0 hop

  let opValuePtr := op.getResult 0
  let mut rewriter ← rewriter.replaceValue opValuePtr lhsValuePtr sorry sorry
  rewriter := rewriter.eraseOp op sorry sorry sorry

  if !rhsValuePtr.hasUses rewriter.ctx.raw (by sorry) then
    rewriter := rewriter.eraseOp rhsOp sorry sorry sorry
  return rewriter

def mulITwoReduce (rewriter: PatternRewriter OpCode) (op: OperationPtr) (hop : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  if op.getOpType rewriter.ctx.raw hop ≠ .arith .muli then
    return rewriter

  -- Get the rhs and check that it is the constant 2
  let ⟨rhsValuePtr, hrhsValue⟩ ← operandValue? rewriter.ctx op 1 hop
  let rhsProducer ← producer? rewriter.ctx rhsValuePtr hrhsValue
  let rhsOp := rhsProducer.val
  have hrhsOp := rhsProducer.property
  let rhsOpType := rhsOp.getOpType rewriter.ctx.raw
  rlet .arith .constant := rhsOpType | some rewriter
  if (rhsOp.getProperties rewriter.ctx.raw Arith.constant).intAttr?.get!.value ≠ 2 then
    return rewriter

  -- Get the lhs value
  let ⟨lhsValuePtr, hlhsValue⟩ ← operandValue? rewriter.ctx op 0 hop

  let (rewriter, newOp) ← rewriter.createOp (.arith .addi) #[IntegerType.signless 32] #[lhsValuePtr, lhsValuePtr] #[] #[] (ArithIntegerOverflowFlagsProperties.mk { nsw := false, nuw := false }) (some $ .before op) sorry sorry sorry sorry
  let mut rewriter ← rewriter.replaceOp op newOp sorry sorry sorry sorry sorry

  if !rhsValuePtr.hasUses rewriter.ctx.raw (by sorry) then
    rewriter := rewriter.eraseOp rhsOp sorry sorry sorry
  return rewriter

end Pattern

-- Rewrites as above but without using the PatternRewriter interface, instead
-- applying the rewrites in custom locations
namespace Custom

/-- Context-independent deletion metadata accompanies each custom rewrite. -/
structure Result where
  ctx : WfIRContext OpCode
  erased : List OperationPtr := []

abbrev RawPattern := (ctx : WfIRContext OpCode) → (op : OperationPtr) →
  op.InBounds ctx.raw → Option Result

structure ModuleRoot (ctx : WfIRContext OpCode) (root : OperationPtr) : Prop where
  inBounds : root.InBounds ctx.raw
  opcode : root.getOpType! ctx.raw = .builtin .module

attribute [grind →] ModuleRoot.inBounds ModuleRoot.opcode

/-- Certified construction preserves an already allocated module root. -/
private theorem ModuleRoot.afterCreate
    {ctx ctx' : WfIRContext OpCode} {root newOp : OperationPtr}
    {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpCode Dialect]
    {opType : Dialect} {resultTypes : Array TypeAttr} {operands : Array ValuePtr}
    {blockOperands : Array BlockPtr} {regions : Array RegionPtr} {properties : propertiesOf opType}
    {insertionPoint : Option InsertPoint}
    {hoper : ∀ value ∈ operands, value.InBounds ctx.raw}
    {hblocks : ∀ block ∈ blockOperands, block.InBounds ctx.raw}
    {hregions : ∀ region ∈ regions, region.InBounds ctx.raw}
    {hins : insertionPoint.maybe InsertPoint.InBounds ctx.raw}
    (hRoot : ModuleRoot ctx root)
    (hCreate : WfRewriter.createOp ctx opType resultTypes operands blockOperands regions properties
      insertionPoint hoper hblocks hregions hins = some (ctx', newOp)) : ModuleRoot ctx' root := by
  have hout := WfRewriter.createOp_operation_inBounds hCreate hRoot.inBounds
  have hne : root ≠ newOp := by
    intro heq
    subst root
    exact WfRewriter.createOp_new_not_inBounds newOp hCreate hRoot.inBounds
  have hcode := OperationPtr.getOpType!_WfRewriter_createOp (operation := root) hCreate
  refine ⟨hout, ?_⟩
  have unchanged : root.getOpType! ctx'.raw = root.getOpType! ctx.raw := by
    simpa only [dif_neg hne, if_neg hne] using hcode
  exact unchanged.trans hRoot.opcode

private theorem ModuleRoot.afterReplace
    {ctx ctx' : WfIRContext OpCode} {root oldOp newOp : OperationPtr}
    {opNe : oldOp ≠ newOp}
    {hpar : ∀ hop : oldOp.InBounds ctx.raw, (oldOp.getParent ctx.raw hop).isSome = true}
    {hregions : ∀ hop : oldOp.InBounds ctx.raw, oldOp.getNumRegions ctx.raw hop = 0}
    {hold : oldOp.InBounds ctx.raw} {hnew : newOp.InBounds ctx.raw}
    (hRoot : ModuleRoot ctx root) (hne : root ≠ oldOp)
    (hReplace : WfRewriter.replaceOp? ctx oldOp newOp opNe hpar hregions hold hnew = some ctx') :
    ModuleRoot ctx' root := by
  have hout := WfRewriter.replaceOp?_operation_inBounds hReplace hRoot.inBounds hne
  refine ⟨hout, ?_⟩
  have hcode := hRoot.opcode
  simp only [WfRewriter.replaceOp?, bind, Option.bind] at hReplace
  grind

private theorem ModuleRoot.afterErase
    {ctx : WfIRContext OpCode} {root erased : OperationPtr}
    {hregions : ∀ hop : erased.InBounds ctx.raw, erased.getNumRegions ctx.raw hop = 0}
    {huses : ∀ hop : erased.InBounds ctx.raw, !erased.hasUses ctx.raw hop}
    {herased : erased.InBounds ctx.raw}
    (hRoot : ModuleRoot ctx root) (hne : root ≠ erased) :
    ModuleRoot (WfRewriter.eraseOp ctx erased hregions huses herased) root := by
  have hout := WfRewriter.eraseOp_operation_inBounds
    (hregions := hregions) (huses := huses) (hin := herased) hRoot.inBounds hne
  have hcode := OperationPtr.getOpType!_wfRewriter_eraseOp hout
  exact ⟨hout, hcode.trans hRoot.opcode⟩

private theorem ModuleRoot.neArith
    {ctx : WfIRContext OpCode} {root op : OperationPtr} {opcode : Arith}
    {hop : op.InBounds ctx.raw}
    (hRoot : ModuleRoot ctx root) (hCode : op.getOpType ctx.raw hop = .arith opcode) : root ≠ op := by
  intro heq
  subst op
  have hmodule := hRoot.opcode
  grind

structure Pattern where
  run : RawPattern
  preservesModule : ∀ ctx op (hop : op.InBounds ctx.raw) output root, ModuleRoot ctx root →
    run ctx op hop = some output → ModuleRoot output.ctx root
  preservesLive : ∀ ctx op (hop : op.InBounds ctx.raw) output,
    run ctx op hop = some output → ∀ candidate, candidate.InBounds ctx.raw →
      candidate ∉ output.erased → candidate.InBounds output.ctx.raw

private def addIConstantFoldingImpl (ctx: WfIRContext OpCode) (op: OperationPtr) (hop : op.InBounds ctx.raw) : Option Result := do
  -- Check that the operation is an arith.addi operation
  if op.getOpType ctx.raw hop ≠ .arith .addi then
    return ⟨ctx, []⟩

  -- Get the lhs and check that it is a constant
  let ⟨lhsValuePtr, hlhsValue⟩ ← operandValue? ctx op 0 hop
  let lhsProducer ← producer? ctx lhsValuePtr hlhsValue
  let lhsOp := lhsProducer.val
  have hlhsOp := lhsProducer.property
  let lhsOpType := lhsOp.getOpType ctx.raw
  rlet .arith .constant := lhsOpType | some ⟨ctx, []⟩

  -- Get the rhs and check that it is a constant
  let ⟨rhsValuePtr, hrhsValue⟩ ← operandValue? ctx op 1 hop
  let rhsProducer ← producer? ctx rhsValuePtr hrhsValue
  let rhsOp := rhsProducer.val
  have hrhsOp := rhsProducer.property
  let rhsOpType := rhsOp.getOpType ctx.raw
  rlet .arith .constant := rhsOpType | some ⟨ctx, []⟩

  -- Sum both constant values
  let lhsVal := (lhsOp.getProperties ctx.raw Arith.constant).intAttr?.get!.value
  let rhsVal := (rhsOp.getProperties ctx.raw Arith.constant).intAttr?.get!.value
  let newVal := i32Const (lhsVal + rhsVal)
  rlet! (ctx, newOp) ← WfRewriter.createOp ctx Arith.constant #[IntegerType.signless 32] #[] #[] #[] newVal (some $ .before op) sorry sorry sorry sorry
  rlet! replaced ← WfRewriter.replaceOp? ctx op newOp sorry sorry sorry sorry sorry
  let mut ctx := replaced
  let mut erased := [op]

  if !lhsValuePtr.hasUses ctx.raw (by sorry) then
    ctx ← WfRewriter.eraseOp ctx lhsOp sorry sorry sorry
    erased := lhsOp :: erased
  if !rhsValuePtr.hasUses ctx.raw (by sorry) then
    ctx ← WfRewriter.eraseOp ctx rhsOp sorry sorry sorry
    erased := rhsOp :: erased
  return ⟨ctx, erased⟩

private def addIZeroFoldingImpl (ctx: WfIRContext OpCode) (op: OperationPtr) (hop : op.InBounds ctx.raw) : Option Result := do
  if op.getOpType ctx.raw hop ≠ .arith .addi then
    return ⟨ctx, []⟩

  -- Get the rhs and check that it is the constant 0
  let ⟨rhsValuePtr, hrhsValue⟩ ← operandValue? ctx op 1 hop
  let rhsProducer ← producer? ctx rhsValuePtr hrhsValue
  let rhsOp := rhsProducer.val
  have hrhsOp := rhsProducer.property
  let rhsOpType := rhsOp.getOpType ctx.raw
  rlet .arith .constant := rhsOpType | some ⟨ctx, []⟩
  if (rhsOp.getProperties ctx.raw Arith.constant).intAttr?.get!.value ≠ 0 then
    return ⟨ctx, []⟩

  -- Get the lhs value
  let ⟨lhsValuePtr, hlhsValue⟩ ← operandValue? ctx op 0 hop

  let oldVal := op.getResult 0
  let mut ctx ← WfRewriter.replaceValue ctx oldVal lhsValuePtr sorry sorry
  ctx ← WfRewriter.eraseOp ctx op sorry sorry sorry
  let mut erased := [op]

  if !rhsValuePtr.hasUses ctx.raw (by sorry) then
    ctx ← WfRewriter.eraseOp ctx rhsOp sorry sorry sorry
    erased := rhsOp :: erased
  return ⟨ctx, erased⟩

private def mulITwoReduceImpl (ctx: WfIRContext OpCode) (op: OperationPtr) (hop : op.InBounds ctx.raw) : Option Result := do
  if op.getOpType ctx.raw hop ≠ .arith .muli then
    return ⟨ctx, []⟩

  -- Get the rhs and check that it is the constant 2
  let ⟨rhsValuePtr, hrhsValue⟩ ← operandValue? ctx op 1 hop
  let rhsProducer ← producer? ctx rhsValuePtr hrhsValue
  let rhsOp := rhsProducer.val
  have hrhsOp := rhsProducer.property
  let rhsOpType := rhsOp.getOpType ctx.raw
  rlet .arith .constant := rhsOpType | some ⟨ctx, []⟩
  if (rhsOp.getProperties ctx.raw Arith.constant).intAttr?.get!.value ≠ 2 then
    return ⟨ctx, []⟩

  -- Get the lhs value
  let ⟨lhsValuePtr, hlhsValue⟩ ← operandValue? ctx op 0 hop

  rlet! (ctx, newOp) ← WfRewriter.createOp ctx Arith.addi #[IntegerType.signless 32] #[lhsValuePtr, lhsValuePtr] #[] #[] (ArithIntegerOverflowFlagsProperties.mk { nsw := false, nuw := false }) (some $ .before op) sorry sorry sorry sorry
  rlet! replaced ← WfRewriter.replaceOp? ctx op newOp sorry sorry sorry sorry sorry
  let mut ctx := replaced
  let mut erased := [op]

  if !rhsValuePtr.hasUses ctx.raw (by sorry) then
    ctx ← WfRewriter.eraseOp ctx rhsOp sorry sorry sorry
    erased := rhsOp :: erased
  return ⟨ctx, erased⟩

def addIConstantFolding : Pattern where
  run := addIConstantFoldingImpl
  preservesModule := by
    intro ctx op hop output root hRoot hRun
    rcases output with ⟨output, erased⟩
    have hIn := hRoot.inBounds
    have hType := hRoot.opcode
    have hTypeRaw : root.getOpType ctx.raw = .builtin .module := by grind
    simp only [addIConstantFoldingImpl, bind, Option.bind_eq_some_iff] at hRun
    repeat (any_goals first
      | (simp only [Option.bind_eq_some_iff] at hRun; guard_hyp hRun : ∃ _, _; obtain ⟨_, _, hRun⟩ := hRun)
      | (guard_hyp hRun : ∃ _, _; obtain ⟨_, _, hRun⟩ := hRun)
      | split at hRun)
    all_goals try simp only [Option.pure_apply, Option.some.injEq, Result.mk.injEq] at hRun
    all_goals
      read_bounds
      read_conditions
      grind (gen := 20) (ematch := 15) only [ModuleRoot.afterCreate,
        ModuleRoot.afterReplace, ModuleRoot.afterErase, ModuleRoot.neArith]
  preservesLive := by
    intro ctx op hop output hRun candidate hin hLive
    rcases output with ⟨output, erased⟩
    simp only [addIConstantFoldingImpl, bind, Option.bind_eq_some_iff] at hRun
    repeat (any_goals first
      | (simp only [Option.bind_eq_some_iff] at hRun; guard_hyp hRun : ∃ _, _; obtain ⟨_, _, hRun⟩ := hRun)
      | (guard_hyp hRun : ∃ _, _; obtain ⟨_, _, hRun⟩ := hRun)
      | split at hRun)
    all_goals try simp only [Option.pure_apply, Option.some.injEq, Result.mk.injEq] at hRun
    all_goals
      read_bounds
      read_conditions
      grind (gen := 20) (ematch := 15) only [List.mem_cons, List.not_mem_nil,
        WfRewriter.createOp_operation_inBounds, WfRewriter.replaceOp?_operation_inBounds,
        WfRewriter.eraseOp_operation_inBounds]

def addIZeroFolding : Pattern where
  run := addIZeroFoldingImpl
  preservesModule := by
    intro ctx op hop output root hRoot hRun
    rcases output with ⟨output, erased⟩
    have hIn := hRoot.inBounds
    have hType := hRoot.opcode
    have hTypeRaw : root.getOpType ctx.raw = .builtin .module := by grind
    simp only [addIZeroFoldingImpl, bind, Option.bind_eq_some_iff] at hRun
    repeat (any_goals first
      | (simp only [Option.bind_eq_some_iff] at hRun; guard_hyp hRun : ∃ _, _; obtain ⟨_, _, hRun⟩ := hRun)
      | (guard_hyp hRun : ∃ _, _; obtain ⟨_, _, hRun⟩ := hRun)
      | split at hRun)
    all_goals try simp only [Option.pure_apply, Option.some.injEq, Result.mk.injEq] at hRun
    all_goals
      have hOut : root.InBounds output.raw := by grind
      have hCode : root.getOpType output.raw = .builtin .module := by grind (gen := 20)
      exact ⟨hOut, by grind⟩
  preservesLive := by
    intro ctx op hop output hRun candidate hin hLive
    rcases output with ⟨output, erased⟩
    simp only [addIZeroFoldingImpl, bind, Option.bind_eq_some_iff] at hRun
    repeat (any_goals first
      | (simp only [Option.bind_eq_some_iff] at hRun; guard_hyp hRun : ∃ _, _; obtain ⟨_, _, hRun⟩ := hRun)
      | (guard_hyp hRun : ∃ _, _; obtain ⟨_, _, hRun⟩ := hRun)
      | split at hRun)
    all_goals try simp only [Option.pure_apply, Option.some.injEq, Result.mk.injEq] at hRun
    all_goals
      read_bounds
      read_conditions
      grind (gen := 20) (ematch := 15) only [List.mem_cons, List.not_mem_nil,
        WfRewriter.createOp_operation_inBounds, WfRewriter.replaceOp?_operation_inBounds,
        WfRewriter.eraseOp_operation_inBounds, WfRewriter.replaceValue_operation_inBounds]

def mulITwoReduce : Pattern where
  run := mulITwoReduceImpl
  preservesModule := by
    intro ctx op hop output root hRoot hRun
    rcases output with ⟨output, erased⟩
    have hIn := hRoot.inBounds
    have hType := hRoot.opcode
    have hTypeRaw : root.getOpType ctx.raw = .builtin .module := by grind
    simp only [mulITwoReduceImpl, bind, Option.bind_eq_some_iff] at hRun
    repeat (any_goals first
      | (simp only [Option.bind_eq_some_iff] at hRun; guard_hyp hRun : ∃ _, _; obtain ⟨_, _, hRun⟩ := hRun)
      | (guard_hyp hRun : ∃ _, _; obtain ⟨_, _, hRun⟩ := hRun)
      | split at hRun)
    all_goals try simp only [Option.pure_apply, Option.some.injEq, Result.mk.injEq] at hRun
    all_goals
      read_bounds
      read_conditions
      grind (gen := 20) (ematch := 15) only [ModuleRoot.afterCreate,
        ModuleRoot.afterReplace, ModuleRoot.afterErase, ModuleRoot.neArith]
  preservesLive := by
    intro ctx op hop output hRun candidate hin hLive
    rcases output with ⟨output, erased⟩
    simp only [mulITwoReduceImpl, bind, Option.bind_eq_some_iff] at hRun
    repeat (any_goals first
      | (simp only [Option.bind_eq_some_iff] at hRun; guard_hyp hRun : ∃ _, _; obtain ⟨_, _, hRun⟩ := hRun)
      | (guard_hyp hRun : ∃ _, _; obtain ⟨_, _, hRun⟩ := hRun)
      | split at hRun)
    all_goals try simp only [Option.pure_apply, Option.some.injEq, Result.mk.injEq] at hRun
    all_goals
      read_bounds
      read_conditions
      grind (gen := 20) (ematch := 15) only [List.mem_cons, List.not_mem_nil,
        WfRewriter.createOp_operation_inBounds, WfRewriter.replaceOp?_operation_inBounds,
        WfRewriter.eraseOp_operation_inBounds]

-- Rewrites the first instance of an opcode in the program with the given pattern,
-- within a program consisting of one region/block
def rewriteFirst (ctx: WfIRContext OpCode) (topOp : OperationPtr) (hroot : topOp.InBounds ctx.raw)
    (opcode: OpCode) (rewrite: Pattern) : Option {output : WfIRContext OpCode // topOp.InBounds output.raw} := do
  rlet .builtin .module := topOp.getOpType ctx.raw hroot | none
  have hModule : ModuleRoot ctx topOp := ⟨hroot, by grind⟩
  let some region := (topOp.getRegions ctx.raw hroot).attach[0]? | none
  have hr := OperationPtr.getRegions_inBounds ctx.wellFormed.inBounds hroot region.property
  rlet some block := region.val.getFirstBlock ctx.raw hr | none
  have hb : block.InBounds ctx.raw := by grind
  rlet some first := block.getFirstOp ctx.raw hb | none
  let mut current : {op : OperationPtr // op.InBounds ctx.raw} := ⟨first, by grind⟩
  while current.val.getOpType ctx.raw current.property ≠ opcode do
    rlet some next := current.val.getNextOp ctx.raw current.property | none
    current := ⟨next, by grind⟩
  rlet some output := rewrite.run ctx current.val current.property | none
  return ⟨output.ctx, (rewrite.preservesModule ctx current.val current.property output topOp hModule (by grind)).inBounds⟩

def rewriteFirstAddI (ctx: WfIRContext OpCode) (topOp : OperationPtr) (hroot : topOp.InBounds ctx.raw)
    (rewrite: Pattern) : Option {output : WfIRContext OpCode // topOp.InBounds output.raw} :=
  rewriteFirst ctx topOp hroot (.arith .addi) rewrite

/-- Read the current first block in constant time, retaining its allocation certificate. -/
private def firstBlock (ctx : WfIRContext OpCode) (topOp : OperationPtr)
    (hroot : topOp.InBounds ctx.raw) : Option {block : BlockPtr // block.InBounds ctx.raw} := do
  if hrange : 0 < topOp.getNumRegions ctx.raw hroot then
    let region := topOp.getRegion ctx.raw 0 hroot hrange
    have hr : region.InBounds ctx.raw := by grind
    rlet some block := region.getFirstBlock ctx.raw hr | none
    return ⟨block, by grind⟩
  else none

/-- Enumerate the live first-block operations through certified links. -/
def firstBlockOps (ctx : WfIRContext OpCode) (topOp : OperationPtr)
    (hroot : topOp.InBounds ctx.raw) :
    Option (Array {op : OperationPtr // op.InBounds ctx.raw}) := do
  let block ← firstBlock ctx topOp hroot
  let mut cursor : {op : Option OperationPtr // op.maybe OperationPtr.InBounds ctx.raw} :=
    ⟨block.val.getFirstOp ctx.raw block.property, by grind⟩
  let mut ops := #[]
  while hc : cursor.val.isSome do
    let op := cursor.val.get hc
    have hop : op.InBounds ctx.raw := by grind
    ops := ops.push ⟨op, hop⟩
    cursor := ⟨op.getNextOp ctx.raw hop, by grind⟩
  return ops

/-- Deletion tracking is traversal-local metadata, not an allocation oracle. -/
private def addErased (deleted : Std.HashSet OperationPtr) : List OperationPtr → Std.HashSet OperationPtr
  | [] => deleted
  | op :: rest => addErased (deleted.insert op) rest

private theorem mem_addErased (candidate : OperationPtr) (deleted : Std.HashSet OperationPtr)
    (erased : List OperationPtr) :
    candidate ∈ addErased deleted erased ↔ candidate ∈ deleted ∨ candidate ∈ erased := by
  induction erased generalizing deleted with
  | nil => simp [addErased]
  | cons op rest ih => simp [addErased, ih, or_left_comm, or_assoc] <;> grind

/-- Surviving scheduled operations retain erased authority across each rewrite. -/
private structure ForwardState (targets : Array OperationPtr) (root : OperationPtr) where
  ctx : WfIRContext OpCode
  deleted : Std.HashSet OperationPtr
  rootIsModule : ModuleRoot ctx root
  live : ∀ target ∈ targets, target ∉ deleted → target.InBounds ctx.raw

/-- Consume the state before mutation; no old context is retained with deletion metadata. -/
private def ForwardState.step (state : ForwardState targets root) (rewrite : Pattern)
    (target : OperationPtr) (hTarget : target ∈ targets) : Option (ForwardState targets root) := do
  let ⟨ctx, deleted, hModule, hLive⟩ := state
  let block ← firstBlock ctx root hModule.inBounds
  if hDeleted : target ∈ deleted then
    return ⟨ctx, deleted, hModule, hLive⟩
  else
    have hop := hLive target hTarget hDeleted
    -- Preserve the old driver's behavior for operations moved out of the current first block.
    if target.getParent ctx.raw hop != some block.val then
      return ⟨ctx, deleted, hModule, hLive⟩
    else
      match hRun : rewrite.run ctx target hop with
      | none => none
      | some result =>
        return ⟨result.ctx, addErased deleted result.erased,
          rewrite.preservesModule ctx target hop result root hModule hRun, by
            intro candidate hmem hNotDeleted
            have hRemaining : candidate ∉ deleted ∧ candidate ∉ result.erased := by
              simpa only [mem_addErased, not_or] using hNotDeleted
            exact rewrite.preservesLive ctx target hop result hRun candidate
              (hLive candidate hmem hRemaining.1) hRemaining.2⟩

def rewriteForwards (ctx: WfIRContext OpCode) (topOp : OperationPtr) (hroot : topOp.InBounds ctx.raw)
    (rewrite: Pattern) : Option {output : WfIRContext OpCode // topOp.InBounds output.raw} := do
  rlet .builtin .module := topOp.getOpType ctx.raw hroot | none
  have hModule : ModuleRoot ctx topOp := ⟨hroot, by grind⟩
  rlet some initial := firstBlockOps ctx topOp hroot | none
  let targets := initial.map (·.val)
  let mut current : ForwardState targets topOp := ⟨ctx, ∅, hModule, by
    intro target hmem _
    obtain ⟨op, _, rfl⟩ := Array.mem_map.mp hmem
    exact op.property⟩
  for target in targets.attach do
    current ← current.step rewrite target.val target.property
  return ⟨current.ctx, current.rootIsModule.inBounds⟩

end Custom

structure GeneratedProgram where
  ctx : WfIRContext OpCode
  root : OperationPtr
  rootIn : root.InBounds ctx.raw

namespace Program

/-- Context-free construction metadata; retaining it must not retain the original context. -/
structure Seed (oldBounds : GenericPtr → Prop) where
  root : OperationPtr
  ip : InsertPoint
  rootIn : oldBounds (.operation root)

def finish {oldBounds : GenericPtr → Prop} (seed : Seed oldBounds)
    (extension : ContextExtensionOf (OpInfo := OpCode) oldBounds) : GeneratedProgram :=
  ⟨extension.ctx, seed.root, by
    have h := extension.preserves (.operation seed.root) seed.rootIn
    simpa using h⟩

/-- Allocate a fresh seed per invocation instead of sharing a closed, marked-linear context. -/
@[noinline]
def empty (capacity : Nat) : Option ((ctx : WfIRContext OpCode) × Seed (fun ptr => ptr.InBounds ctx.raw)) := do
  let initial : WfIRContext OpCode := ⟨IRContext.empty OpCode capacity, IRContext.empty_wellFormed capacity⟩
  rlet! (ctx, region) ← WfRewriter.createRegion initial
  rlet! (ctx, topLevelOp) ← WfRewriter.createOp ctx Builtin.module #[] #[] #[] #[region] default none
    (by grind) (by grind) (by grind) (by grind)
  rlet! (ctx, block) ← WfRewriter.createBlock ctx #[] (some (.atEnd region)) (by grind)
  return ⟨ctx.markLinear, topLevelOp, .atEnd block, by grind⟩


-- Create a program that looks like:
-- func @main() -> u64 {
--   %0 = arith.constant [root] : u64
--   %1 = arith.constant [inc] : u64
--   %2 = [opcode] %0, %1 : u64
--   %3 = arith.constant [inc] : u64
--   %4 = [opcode] %2, %3 : u64
--   ...
def constFoldTree (opcode: OpCode) (prop : propertiesOf opcode) (size pc: Nat) (root inc: Int) : Option GeneratedProgram := do
  let root := i32Const root
  let inc := i32Const inc
  let ⟨initialCtx, seed⟩ ← empty size
  let insertPoint := seed.ip
  let gctx := ContextExtension.refl initialCtx
  let mut (gctx, gacc) ← ContextExtension.createOp gctx (OpCode.arith .constant) #[IntegerType.signless 32] #[] #[] #[] root insertPoint sorry sorry sorry sorry
  for i in [0:size] do
    let ⟨thisOp, prop⟩ : (op : OpCode) × propertiesOf op := if (i % 100 < pc) then ⟨opcode, prop⟩ else ⟨.arith .andi, ()⟩
    let (ctx, acc) := (gctx, gacc)
    let (ctx, rhsOp) ← ContextExtension.createOp ctx (OpCode.arith .constant) #[IntegerType.signless 32] #[] #[] #[] inc insertPoint sorry sorry sorry sorry
    let lhsVal := acc.getResult 0
    let rhsVal := rhsOp.getResult 0
    let (ctx, acc) ← ContextExtension.createOp ctx thisOp #[IntegerType.signless 32] #[lhsVal, rhsVal] #[] #[] prop insertPoint sorry sorry sorry sorry
    (gctx, gacc) := (ctx, acc)

  let accRes := gacc.getResult 0
  let (ctx, op) ← ContextExtension.createOp gctx (OpCode.test .test) #[] #[accRes] #[] #[] () insertPoint sorry sorry sorry sorry
  return finish seed ctx

def addZeroTree (size pc: Nat) : Option GeneratedProgram :=
  constFoldTree (.arith .addi) (ArithIntegerOverflowFlagsProperties.mk { nsw := false, nuw := false }) size pc 42 0

def addOneTree (size pc: Nat) : Option GeneratedProgram :=
  constFoldTree (.arith .addi) (ArithIntegerOverflowFlagsProperties.mk { nsw := false, nuw := false }) size pc 42 1

def mulTwoTree (size pc: Nat) : Option GeneratedProgram :=
  constFoldTree (.arith .muli) (ArithIntegerOverflowFlagsProperties.mk { nsw := false, nuw := false }) size pc 42 2

-- Create a program that looks like constFoldTree but with randomly selected constants as rhs and
-- randomly selected previous ops as lhs
def constFoldTreeSparse (opcode : OpCode) (prop : propertiesOf opcode) (size pc : Nat) (root inc : Int) : Option GeneratedProgram :=
  Xoshiro256PP.run do
    let rootAttr := i32Const root
    let incAttr := i32Const inc
    let ⟨initialCtx, seed⟩ ← empty size
    let insertPoint := seed.ip
    let gctx := ContextExtension.refl initialCtx

    let mut (gctx, root) ← ContextExtension.createOp gctx (OpCode.arith .constant) #[IntegerType.signless 32] #[] #[] #[] rootAttr insertPoint sorry sorry sorry sorry
    let mut runningTotals := #[root.getResult 0]
    let mut constants := #[]

    while runningTotals.size < size do
      let ctx := gctx
      -- Only create 20% constants to bias towards more reuse
      let const ← randBool 20

      if const then
        let (ctx, op) ← ContextExtension.createOp ctx (OpCode.arith .constant) #[IntegerType.signless 32] #[] #[] #[] incAttr insertPoint sorry sorry sorry sorry
        constants := constants.push (op.getResult 0)
        gctx := ctx

      else
        if let some lhs ← randIdx runningTotals then
          if let some rhs ← randIdx constants then
            let ⟨thisOp, prop⟩ : (op : OpCode) × propertiesOf op := if ←randBool pc then ⟨opcode, prop⟩ else ⟨.arith .andi, ()⟩
            let (ctx, op) ← ContextExtension.createOp ctx thisOp #[IntegerType.signless 32] #[lhs, rhs] #[] #[] prop insertPoint sorry sorry sorry sorry
            runningTotals := runningTotals.push (op.getResult 0)
            gctx := ctx

    let (ctx, op) ← ContextExtension.createOp gctx (OpCode.test .test) #[] #[runningTotals.back!] #[] #[] () insertPoint sorry sorry sorry sorry
    return finish seed ctx

def addZeroTreeSparse (size pc : Nat) : Option GeneratedProgram :=
  constFoldTreeSparse (.arith .addi) (ArithIntegerOverflowFlagsProperties.mk { nsw := false, nuw := false }) size pc 42 0

def addOneTreeSparse (size pc : Nat) : Option GeneratedProgram :=
  constFoldTreeSparse (.arith .addi) (ArithIntegerOverflowFlagsProperties.mk { nsw := false, nuw := false }) size pc 42 1

def mulTwoTreeSparse (size pc : Nat) : Option GeneratedProgram :=
  constFoldTreeSparse (.arith .muli) (ArithIntegerOverflowFlagsProperties.mk { nsw := false, nuw := false }) size pc 42 2

-- Create a program that looks like:
-- func @main() -> u64 {
--   %0 = arith.constant [root] : u64
--   %reuse = arith.constant [inc]: u64
--   %2 = [opcode] %0, %reuse : u64
--   %3 = [opcode] %2, %reuse : u64
--   ...
def constReuseTree (opcode: OpCode) (prop : propertiesOf opcode) (size pc: Nat) (root inc: Int) : Option GeneratedProgram := do
  let root := i32Const root
  let inc := i32Const inc
  let ⟨initialCtx, seed⟩ ← empty size
  let insertPoint := seed.ip
  let ctx := ContextExtension.refl initialCtx
  let (ctx, acc) ← ContextExtension.createOp ctx (OpCode.arith .constant) #[IntegerType.signless 32] #[] #[] #[] root insertPoint sorry sorry sorry sorry
  let (ctx, reuse) ← ContextExtension.createOp ctx (OpCode.arith .constant) #[IntegerType.signless 32] #[] #[] #[] inc insertPoint sorry sorry sorry sorry

  let mut (gctx, gacc) := (ctx, acc)
  for i in [0:size] do
    let ⟨thisOp, prop⟩ : (op : OpCode) × propertiesOf op := if (i % 100 < pc) then ⟨opcode, prop⟩ else ⟨.arith .andi, ()⟩

    let (ctx, acc) := (gctx, gacc)
    let lhsVal := acc.getResult 0
    let rhsVal := reuse.getResult 0
    let (ctx, acc) ← ContextExtension.createOp ctx thisOp #[IntegerType.signless 32] #[lhsVal, rhsVal] #[] #[] prop insertPoint sorry sorry sorry sorry
    (gctx, gacc) := (ctx, acc)
  let (ctx, acc) := (gctx, gacc)

  let accRes := acc.getResult 0
  let (ctx, op) ← ContextExtension.createOp ctx (OpCode.test .test) #[] #[accRes] #[] #[] () insertPoint sorry sorry sorry sorry
  return finish seed ctx

def addZeroReuseTree (size pc: Nat) : Option GeneratedProgram :=
  constReuseTree (.arith .addi) (ArithIntegerOverflowFlagsProperties.mk { nsw := false, nuw := false }) size pc 42 0

-- Create a program that looks like:
-- func @main() -> u64 {
--   %0 = arith.constant [lhs] : u64
--   %1 = arith.constant [rhs] : u64
--   %reuse = [opcode] %0, %1 : u64
--   %3 = [opcode] %reuse, %reuse : u64
--   %4 = [opcode] %3, %reuse : u64
--   %5 = [opcode] %4, %reuse : u64
--   ...
def constLotsOfReuseTree (opcode: OpCode) (prop : propertiesOf opcode) (size pc: Nat) (lhs rhs: Int) : Option GeneratedProgram := do
  let lhs := i32Const lhs
  let rhs := i32Const rhs
  let ⟨initialCtx, seed⟩ ← empty size
  let insertPoint := seed.ip
  let ctx := ContextExtension.refl initialCtx
  let (ctx, lhsOp) ← ContextExtension.createOp ctx (OpCode.arith .constant) #[IntegerType.signless 32] #[] #[] #[] lhs insertPoint sorry sorry sorry sorry
  let (ctx, rhsOp) ← ContextExtension.createOp ctx (OpCode.arith .constant) #[IntegerType.signless 32] #[] #[] #[] rhs insertPoint sorry sorry sorry sorry
  let lhsVal := lhsOp.getResult 0
  let rhsVal := rhsOp.getResult 0
  let (ctx, reuse) ← ContextExtension.createOp ctx opcode #[IntegerType.signless 32] #[lhsVal, rhsVal] #[] #[] prop insertPoint sorry sorry sorry sorry

  let mut (gctx, gacc) := (ctx, reuse)
  for i in [0:size] do
    let ⟨thisOp, prop⟩ : (op : OpCode) × propertiesOf op := if (i % 100 < pc) then ⟨opcode, prop⟩ else ⟨.arith .andi, ()⟩

    let (ctx, acc) := (gctx, gacc)
    let lhsVal := acc.getResult 0
    let rhsVal := reuse.getResult 0
    let (ctx, acc) ← ContextExtension.createOp ctx thisOp #[IntegerType.signless 32] #[lhsVal, rhsVal] #[] #[] prop insertPoint sorry sorry sorry sorry
    (gctx, gacc) := (ctx, acc)
  let (ctx, acc) := (gctx, gacc)

  let accRes := acc.getResult 0
  let (ctx, op) ← ContextExtension.createOp ctx (OpCode.test .test) #[] #[accRes] #[] #[] () insertPoint sorry sorry sorry sorry
  return finish seed ctx

def addZeroLotsOfReuseTree (size pc: Nat) : Option GeneratedProgram :=
  constLotsOfReuseTree (.arith .addi) (ArithIntegerOverflowFlagsProperties.mk { nsw := false, nuw := false }) size pc 42 0

end Program

def rewriteWorklist (program: WfIRContext OpCode) (topOp : OperationPtr)
    (hroot : topOp.InBounds program.raw) (rewriter: RewritePattern OpCode) :
    Option {ctx : WfIRContext OpCode // topOp.InBounds ctx.raw} :=
  RewritePattern.applyInContext rewriter program topOp (hroot := hroot)

def print (program: Option GeneratedProgram) : IO Unit := do
  if let some ⟨ctx, root, hroot⟩ := program then
    Printer.printModule ctx root {} hroot

def printGenerated (program : Option GeneratedProgram) : IO Unit := print program

def time {α : Type} (name: String) (f: Unit → IO α) (quiet: Bool) : IO α := do
  let startTime ← IO.monoNanosNow
  let res ← f ()
  let endTime ← IO.monoNanosNow
  let elapsedTime := endTime - startTime
  if not quiet then
    IO.println s!"{name} time (s): {elapsedTime.toFloat / 1000000000}"
  return res

def run {pattern : Type} (size pc: Nat) (create: Nat → Nat → Option GeneratedProgram)
    (rewriteDriver: (ctx : WfIRContext OpCode) → (root : OperationPtr) → root.InBounds ctx.raw → pattern →
      Option {output : WfIRContext OpCode // root.InBounds output.raw})
    (rewritePattern: pattern)
    (doPrint: Bool) (quiet: Bool := false) : OptionT IO GeneratedProgram := do
  let ⟨ctx, topOp, hroot⟩ ← time "create" (fun () => return create size pc) quiet
  let ctx ← time "rewrite" (fun () => return rewriteDriver ctx topOp hroot rewritePattern) quiet
  if doPrint && !quiet then
    Printer.printModule ctx.val topOp {} ctx.property
  return ⟨ctx.val, topOp, ctx.property⟩

def runBenchmarkWithResult (benchmark: String) (n pc: Nat) (quiet: Bool := false) : OptionT IO GeneratedProgram :=
  open Program in
  open Custom in

  let print := pc = 100

  match benchmark with
  | "add-fold-worklist" =>            run n pc addOneTree              rewriteWorklist  Pattern.addIConstantFolding print quiet
  | "add-fold-worklist-local" =>      run n pc addOneTree              rewriteWorklist  (RewritePattern.fromLocalRewrite Pattern.addIConstantFoldingLocal) print quiet
  | "add-zero-worklist" =>            run n pc addZeroTree             rewriteWorklist  Pattern.addIZeroFolding     print quiet
  | "add-zero-reuse-worklist" =>      run n pc addZeroReuseTree        rewriteWorklist  Pattern.addIZeroFolding     print quiet
  | "mul-two-worklist" =>             run n pc mulTwoTree              rewriteWorklist  Pattern.mulITwoReduce       false quiet

  | "add-fold-forwards" =>            run n pc addOneTree              rewriteForwards  Custom.addIConstantFolding  print quiet
  | "add-zero-forwards" =>            run n pc addZeroTree             rewriteForwards  Custom.addIZeroFolding      print quiet
  | "add-zero-reuse-forwards" =>      run n pc addZeroReuseTree        rewriteForwards  Custom.addIZeroFolding      print quiet
  | "mul-two-forwards" =>             run n pc mulTwoTree              rewriteForwards  Custom.mulITwoReduce        false quiet

  | "add-fold-worklist-sparse" =>     run n pc addOneTreeSparse        rewriteWorklist  Pattern.addIConstantFolding false quiet
  | "add-zero-worklist-sparse" =>     run n pc addZeroTreeSparse       rewriteWorklist  Pattern.addIZeroFolding     false quiet
  | "mul-two-worklist-sparse" =>      run n pc mulTwoTreeSparse        rewriteWorklist  Pattern.mulITwoReduce       false quiet

  | "add-fold-forwards-sparse" =>     run n pc addOneTreeSparse        rewriteForwards  Custom.addIConstantFolding  false quiet
  | "add-zero-forwards-sparse" =>     run n pc addZeroTreeSparse       rewriteForwards  Custom.addIZeroFolding      false quiet
  | "mul-two-forwards-sparse" =>      run n pc mulTwoTreeSparse        rewriteForwards  Custom.mulITwoReduce        false quiet

  | "add-zero-reuse-first" =>         run n pc addZeroReuseTree        rewriteFirstAddI Custom.addIZeroFolding      false quiet
  | "add-zero-lots-of-reuse-first" => run n pc addZeroLotsOfReuseTree  rewriteFirstAddI Custom.addIZeroFolding      false quiet

  | _ => panic! "Unsupported benchmark"

def runBenchmark (benchmark: String) (n pc: Nat) : IO Unit := do
  let _ ← runBenchmarkWithResult benchmark n pc
  return ()

def testBench (benchmark: String) (n: Nat) : IO Unit := do
  let ctx ← runBenchmarkWithResult benchmark n 100 (quiet := true)
  print ctx

/--
info: "builtin.module"() ({
  ^2():
    %34 = "arith.constant"() <{"value" = 52 : i32}> : () -> i32
    "test.test"(%34) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "add-fold-worklist" 10

/--
info: "builtin.module"() ({
  ^2():
    %10 = "arith.constant"() <{"value" = 44 : i32}> : () -> i32
    "test.test"(%10) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "add-fold-worklist-local" 2

/--
info: "builtin.module"() ({
  ^2():
    %34 = "arith.constant"() <{"value" = 52 : i32}> : () -> i32
    "test.test"(%34) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "add-fold-forwards" 10

/--
info: "builtin.module"() ({
  ^2():
    %3 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    %4 = "arith.constant"() <{"value" = 1 : i32}> : () -> i32
    %5 = "arith.addi"(%3, %4) : (i32, i32) -> i32
    %6 = "arith.constant"() <{"value" = 1 : i32}> : () -> i32
    %7 = "arith.addi"(%5, %4) : (i32, i32) -> i32
    %8 = "arith.addi"(%3, %6) : (i32, i32) -> i32
    %9 = "arith.addi"(%8, %4) : (i32, i32) -> i32
    "test.test"(%9) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! Program.addOneTreeSparse 5 100 |> printGenerated

/--
info: "builtin.module"() ({
  ^2():
    %12 = "arith.constant"() <{"value" = 44 : i32}> : () -> i32
    %14 = "arith.constant"() <{"value" = 44 : i32}> : () -> i32
    "test.test"(%14) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "add-fold-forwards-sparse" 5

/--
info: "builtin.module"() ({
  ^2():
    %3 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    "test.test"(%3) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "add-zero-worklist" 10

/--
info: "builtin.module"() ({
  ^2():
    %3 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    "test.test"(%3) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "add-zero-forwards" 10

/--
info: "builtin.module"() ({
  ^2():
    %3 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    "test.test"(%3) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "add-zero-forwards-sparse" 10

/--
info: "builtin.module"() ({
  ^2():
    %3 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    %25 = "arith.addi"(%3, %3) : (i32, i32) -> i32
    %26 = "arith.addi"(%25, %25) : (i32, i32) -> i32
    %27 = "arith.addi"(%26, %26) : (i32, i32) -> i32
    %28 = "arith.addi"(%27, %27) : (i32, i32) -> i32
    %29 = "arith.addi"(%28, %28) : (i32, i32) -> i32
    %30 = "arith.addi"(%29, %29) : (i32, i32) -> i32
    %31 = "arith.addi"(%30, %30) : (i32, i32) -> i32
    %32 = "arith.addi"(%31, %31) : (i32, i32) -> i32
    %33 = "arith.addi"(%32, %32) : (i32, i32) -> i32
    %34 = "arith.addi"(%33, %33) : (i32, i32) -> i32
    "test.test"(%34) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "mul-two-worklist" 10

/--
info: "builtin.module"() ({
  ^2():
    %3 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    %25 = "arith.addi"(%3, %3) : (i32, i32) -> i32
    %26 = "arith.addi"(%25, %25) : (i32, i32) -> i32
    %27 = "arith.addi"(%26, %26) : (i32, i32) -> i32
    %28 = "arith.addi"(%27, %27) : (i32, i32) -> i32
    %29 = "arith.addi"(%28, %28) : (i32, i32) -> i32
    %30 = "arith.addi"(%29, %29) : (i32, i32) -> i32
    %31 = "arith.addi"(%30, %30) : (i32, i32) -> i32
    %32 = "arith.addi"(%31, %31) : (i32, i32) -> i32
    %33 = "arith.addi"(%32, %32) : (i32, i32) -> i32
    %34 = "arith.addi"(%33, %33) : (i32, i32) -> i32
    "test.test"(%34) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "mul-two-forwards" 10


/--
info: "builtin.module"() ({
  ^2():
    %3 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    %11 = "arith.addi"(%3, %3) : (i32, i32) -> i32
    %12 = "arith.addi"(%11, %11) : (i32, i32) -> i32
    %13 = "arith.addi"(%3, %3) : (i32, i32) -> i32
    %14 = "arith.addi"(%13, %13) : (i32, i32) -> i32
    "test.test"(%14) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "mul-two-forwards-sparse" 5

/--
info: "builtin.module"() ({
  ^2():
    %3 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    %4 = "arith.constant"() <{"value" = 0 : i32}> : () -> i32
    %5 = "arith.addi"(%3, %4) : (i32, i32) -> i32
    %6 = "arith.addi"(%5, %4) : (i32, i32) -> i32
    %7 = "arith.addi"(%6, %4) : (i32, i32) -> i32
    %8 = "arith.addi"(%7, %4) : (i32, i32) -> i32
    %9 = "arith.addi"(%8, %4) : (i32, i32) -> i32
    "test.test"(%9) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! Program.addZeroReuseTree 5 100 |> printGenerated

/--
info: "builtin.module"() ({
  ^2():
    %3 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    "test.test"(%3) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "add-zero-reuse-worklist" 10

/--
info: "builtin.module"() ({
  ^2():
    %3 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    "test.test"(%3) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "add-zero-reuse-forwards" 10

/--
info: "builtin.module"() ({
  ^2():
    %3 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    %4 = "arith.constant"() <{"value" = 0 : i32}> : () -> i32
    %6 = "arith.addi"(%3, %4) : (i32, i32) -> i32
    %7 = "arith.addi"(%6, %4) : (i32, i32) -> i32
    %8 = "arith.addi"(%7, %4) : (i32, i32) -> i32
    %9 = "arith.addi"(%8, %4) : (i32, i32) -> i32
    "test.test"(%9) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "add-zero-reuse-first" 5

/--
info: "builtin.module"() ({
  ^2():
    %3 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    %4 = "arith.constant"() <{"value" = 0 : i32}> : () -> i32
    %5 = "arith.addi"(%3, %4) : (i32, i32) -> i32
    %6 = "arith.addi"(%5, %5) : (i32, i32) -> i32
    %7 = "arith.addi"(%6, %5) : (i32, i32) -> i32
    %8 = "arith.addi"(%7, %5) : (i32, i32) -> i32
    %9 = "arith.addi"(%8, %5) : (i32, i32) -> i32
    %10 = "arith.addi"(%9, %5) : (i32, i32) -> i32
    "test.test"(%10) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! Program.addZeroLotsOfReuseTree 5 100 |> printGenerated

/--
info: "builtin.module"() ({
  ^2():
    %3 = "arith.constant"() <{"value" = 42 : i32}> : () -> i32
    %6 = "arith.addi"(%3, %3) : (i32, i32) -> i32
    %7 = "arith.addi"(%6, %3) : (i32, i32) -> i32
    %8 = "arith.addi"(%7, %3) : (i32, i32) -> i32
    %9 = "arith.addi"(%8, %3) : (i32, i32) -> i32
    %10 = "arith.addi"(%9, %3) : (i32, i32) -> i32
    "test.test"(%10) : (i32) -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testBench "add-zero-lots-of-reuse-first" 5

end Veir.Benchmarks
