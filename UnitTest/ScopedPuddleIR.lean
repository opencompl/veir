import Veir.Dialects.Arith.OpInfo
import Veir.Data.LLVM.Int.Lemmas
import Veir.PatternRewriter.Puddle.ScopedCreation
import Veir.PatternRewriter.Puddle.Execution
import Veir.PatternRewriter.Puddle.CTreeValidityTactics
import Veir.Meta.Tactic.BVDecide
import Veir.Input
import UnitTest.Helpers
import Veir.GlobalOpInfo
import Veir.Interpreter.CTreeInterpreter
import Veir.Dialects.RISCV.Interpreter
import Veir.Dialects.RISCV.InterpreterLemmas
import Veir.Dialects.RISCV.Properties

open Veir Veir.Puddle Veir.Puddle.Scoped Veir.Puddle.Scoped.IR

namespace ScopedPuddleIRTest

def reg : TypeAttr := TypeAttr.of RegisterType {}

def matchZero : Args Γ (.value reg) := puddle_do
  let zero ← Args.producer ⟨.riscv .li, reg, some (.mk 0), []⟩ (.ret .unit)
  return zero.fst.fst

def addZero : Root (.value reg) where
  op := ⟨.riscv .add, reg, none, []⟩
  args := puddle_do
    let x ← Args.value reg
    let _zero ← matchZero
    return x

def double : Root (.value reg) where
  op := ⟨.riscv .add, reg, none, []⟩
  args := puddle_do
    let x ← Args.value reg
    let y ← Args.same x
    return y

def sample := r#""builtin.module"() ({
  %a = "riscv.li"() <{"value" = 42 : i64}> : () -> !riscv.reg
  %b = "riscv.li"() <{"value" = 0 : i64}> : () -> !riscv.reg
  %sum = "riscv.add"(%a, %b) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %swapped = "riscv.add"(%b, %a) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %same = "riscv.add"(%a, %a) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  "test.test"(%sum) : (!riscv.reg) -> ()
}) : () -> ()"#

private def lowerRun (pattern : Root (.value reg)) (ctx : WfIRContext OpCode)
    (root : OperationPtr) : Option ValuePtr := do
  let matcher := MatchProg.build pattern.lower
  let assignment ← matcher.run ctx.raw root
  assignment.getValue matcher.exports

private def test : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString sample.toUTF8).toOption
  let a := mod.body! ctx.raw
  let b := a.next! ctx.raw
  let sum := b.next! ctx.raw
  let swapped := sum.next! ctx.raw
  let same := swapped.next! ctx.raw
  let x : ValuePtr := a.getResult 0
  let short : Root .unit := ⟨addZero.op, .ret .unit⟩
  guard ((short.run ctx sum).isNone)
  let tooLong : Root (.value reg) := ⟨addZero.op, .bind addZero.args (.value reg)⟩
  guard ((tooLong.run ctx sum).isNone)
  guard ((addZero.run ctx sum).map Subtype.val = some x)
  guard ((addZero.run ctx swapped).isNone)
  guard ((addZero.run ctx a).isNone)
  guard ((double.run ctx sum).isNone)
  guard ((double.run ctx same).map Subtype.val = some x)
  for pat in [addZero, double] do
    for op in [a, b, sum, swapped, same] do
      guard ((pat.run ctx op).map Subtype.val = lowerRun pat ctx op)
  let user := same.next! ctx.raw
  let after ← RewritePattern.applyInContext addZero.forward.compile.run ctx mod
  guard (user.getOperand! after.raw 0 = x)

#guard test.isSome

/-- One call consumes a load result, checks its address operand, and returns that result. -/
def matchLbu : Args Γ (.value reg) := puddle_do
  let load ← Args.producer ⟨.riscv .lbu, reg, none, []⟩ (.value reg)
  return load.fst.fst

/-- The high byte is exported from inside a different producer. -/
def packInputs : Root (.pair (.value reg) (.value reg)) where
  op := ⟨.riscv .or, reg, none, []⟩
  args := puddle_do
    let lo ← matchLbu
    let shifted ← Args.producer ⟨.riscv .slli, reg, some (.mk 8), []⟩ matchLbu
    return .pair lo shifted.snd

def packh : CreateOne (.pair (.value reg) (.value reg)) where
  code := .riscv .packh
  inputs := [⟨reg, .fst .input⟩, ⟨reg, .snd .input⟩]

def packPattern : Pattern OpCode := packInputs.replace packh

-- A scoped reference is always available, but the backend still rejects terminators.
#guard !checkStatic (packInputs.replace { code := .llvm .return, inputs := [] })

-- The old structure check also catches an unavailable replacement handle.
#guard !checkStatic { packPattern with replacement := ⟨#[⟨packPattern.creation.numHandles⟩]⟩ }

def packSample := r#""builtin.module"() ({
  %addr = "riscv.li"() <{value = 42 : i64}> : () -> !riscv.reg
  %lo = "riscv.lbu"(%addr) <{value = 0 : i64}> : (!riscv.reg) -> !riscv.reg
  %hi = "riscv.lbu"(%addr) <{value = 1 : i64}> : (!riscv.reg) -> !riscv.reg
  %shift = "riscv.slli"(%hi) <{value = 8 : i64}> : (!riscv.reg) -> !riscv.reg
  %pack = "riscv.or"(%lo, %shift) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  "test.test"(%pack) : (!riscv.reg) -> ()
}) : () -> ()"#

private def testPack : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString packSample.toUTF8).toOption
  let addr := mod.body! ctx.raw
  let lo := addr.next! ctx.raw
  let hi := lo.next! ctx.raw
  let shift := hi.next! ctx.raw
  let pack := shift.next! ctx.raw
  let user := pack.next! ctx.raw
  let (a, b) ← packInputs.run ctx pack
  guard (a.val = (lo.getResult 0 : ValuePtr))
  guard (b.val = (hi.getResult 0 : ValuePtr))
  let after ← RewritePattern.applyInContext packPattern.compile.run ctx mod
  let newOp ← (user.getOperand! after.raw 0).definingOp?
  guard (newOp.getOpType! after.raw = .riscv .packh)
  guard (newOp.getOperands! after.raw = #[a.val, b.val])

#guard testPack.isSome

attribute [local puddle] OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp'
  Puddle.CTree.CanInterpretTo Riscv.interpretOp' Riscv.interpretOpCTree RuntimeValue.isRefinedBy

@[puddle] theorem matchZero_models {Γ : Shape} (env : Γ.Values RuntimeValue)
    (ts : Array TypeAttr) (vs : Array RuntimeValue)
    (k : Array TypeAttr → Array RuntimeValue → RuntimeValue → Prop) :
    matchZero.Models env ts vs k ↔
      (IsFromVerifiedOp (.riscv .li) #[] #[reg] (.mk 0) →
        k (ts.push reg) (vs.push (.reg ⟨0⟩)) (.reg ⟨0⟩)) := by
  simp [matchZero, puddle, Op.accepts, Data.RISCV.li]

attribute [local irreducible] matchZero

theorem addZero_preserves : addZero.PreservesForward := by
  dsimp only [Root.PreservesForward, Root.Preserves, addZero, Args.letIn, Args.Models, Ref.eval]
  simp only [puddle]
  simp [puddle, Op.accepts, reg, Data.RISCV.add]

theorem addZero_valid : Puddle.CTree.Pattern.Valid addZero.forward :=
  addZero.forward_valid addZero_preserves

/-- Keep realizability abstract. An equivalence must not assume that every possible
byte has a witness in some verified load and memory. -/
def PossibleByte (b : BitVec 8) : Prop :=
  ∃ x : RuntimeValue, x.Conforms reg ∧ ∃ p,
    IsFromVerifiedOp (.riscv .lbu) #[reg] #[reg] p ∧
    Puddle.CTree.CanInterpretTo (.riscv .lbu) p #[reg] #[x] (.ok #[.reg ⟨b.setWidth 64⟩])

@[puddle] theorem matchLbu_models {Γ : Shape} (env : Γ.Values RuntimeValue)
    (ts : Array TypeAttr) (vs : Array RuntimeValue)
    (k : Array TypeAttr → Array RuntimeValue → RuntimeValue → Prop) :
    matchLbu.Models env ts vs k ↔
      ∀ b : BitVec 8, PossibleByte b →
        let v := RuntimeValue.reg ⟨b.setWidth 64⟩
        k (ts.push reg) (vs.push v) v := by
  constructor
  · rintro h b ⟨x, hx, p, hp, hv⟩
    exact h x hx p rfl hp _ hv
  · intro h
    suffices ∀ x : RuntimeValue, x.Conforms reg → ∀ p,
        IsFromVerifiedOp (.riscv .lbu) #[reg] #[reg] p → ∀ v,
        Puddle.CTree.CanInterpretTo (.riscv .lbu) p #[reg] #[x] (.ok #[v]) →
        ∃ b : BitVec 8, v = .reg ⟨b.setWidth 64⟩ by
      intro x hx p _ hp v hv
      obtain ⟨b, rfl⟩ := this x hx p hp v hv
      exact h b ⟨x, hx, p, hp, hv⟩
    simp [reg, puddle, forall_riscvLoadCTree_canInterpretTo_ok]
    intros
    exact ⟨_, rfl⟩

attribute [local irreducible] matchLbu

theorem packInputs_bytes :
    packInputs.args.Models () #[] #[] fun _ _ pair =>
      ∃ lo hi : BitVec 8, pair = (.reg ⟨lo.setWidth 64⟩, .reg ⟨hi.setWidth 64⟩) := by
  dsimp only [packInputs, Args.letIn, Args.Models, Ref.eval]
  simp only [puddle]
  intro lo _ hi _
  intros
  exact ⟨lo, hi, rfl⟩

theorem pack_valid : Puddle.CTree.Pattern.Valid packPattern := by
  -- The generic theorem discharges the backend checks. Only the semantics remain.
  refine packInputs.replace_valid packh ?_
  dsimp only [Root.Preserves, packInputs, Args.letIn, Args.Models, Ref.eval]
  simp only [puddle]
  intro lo _ hi _
  simp [CreateOne.program, Create.semantics, packh, puddle, reg, Op.accepts,
    RISCVImmediateProperties.immField]
  all_goals veir_bv_decide

/-- Two created operations. The second consumes the result of the first. -/
def highInputs : Root (.pair (.value reg) (.value reg)) where
  op := { code := .riscv .or, type := reg }
  args := puddle_do
    let lo ← Args.producer ⟨.riscv .slli, reg, some (.mk 16), []⟩ matchLbu
    let hi ← Args.producer ⟨.riscv .slli, reg, some (.mk 24), []⟩ matchLbu
    return .pair lo.snd hi.snd

def highCreate : Create (.pair (.value reg) (.value reg)) (bundle [reg]) := puddle_do
  let packed ← Create.one (.riscv .packh) [⟨reg, .fst .input⟩, ⟨reg, .snd .input⟩] reg
  let shifted ← Create.op (.riscv .slli) [⟨reg, packed⟩] [reg] (.mk 16)
  return shifted

def highPattern := highInputs.rewrite highCreate

theorem high_valid : Puddle.CTree.Pattern.Valid highPattern := by
  refine highInputs.rewrite_valid highCreate ?_
  dsimp only [Root.Preserves, highInputs, Args.letIn, Args.Models, Args.producer, Ref.eval]
  simp only [puddle]
  simp [Create.semantics, highCreate, puddle, reg, Op.accepts, RISCVImmediateProperties.immField]
  all_goals veir_bv_decide

def highSample := r#""builtin.module"() ({
  %addr = "riscv.li"() <{value = 42 : i64}> : () -> !riscv.reg
  %lo = "riscv.lbu"(%addr) <{value = 0 : i64}> : (!riscv.reg) -> !riscv.reg
  %hi = "riscv.lbu"(%addr) <{value = 1 : i64}> : (!riscv.reg) -> !riscv.reg
  %left = "riscv.slli"(%lo) <{value = 16 : i64}> : (!riscv.reg) -> !riscv.reg
  %right = "riscv.slli"(%hi) <{value = 24 : i64}> : (!riscv.reg) -> !riscv.reg
  %pack = "riscv.or"(%left, %right) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  "test.test"(%pack) : (!riscv.reg) -> ()
}) : () -> ()"#

private def testHigh : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString highSample.toUTF8).toOption
  let addr := mod.body! ctx.raw
  let lo := addr.next! ctx.raw
  let hi := lo.next! ctx.raw
  let user := ((hi.next! ctx.raw).next! ctx.raw).next! ctx.raw |>.next! ctx.raw
  let after ← RewritePattern.applyInContext highPattern.compile.run ctx mod
  let shift ← (user.getOperand! after.raw 0).definingOp?
  guard (shift.getOpType! after.raw = .riscv .slli)
  guard ((shift.getProperties! after.raw (OpCode.riscv .slli)).value = 16)
  let packed ← (shift.getOperand! after.raw 0).definingOp?
  guard (packed.getOpType! after.raw = .riscv .packh)
  guard (packed.getOperands! after.raw = #[(lo.getResult 0 : ValuePtr), (hi.getResult 0 : ValuePtr)])

#guard testHigh.isSome

def i8 : TypeAttr := IntegerType.signless 8
def i1 : TypeAttr := IntegerType.signless 1

def addCarry : Op := { code := .arith .addui_extended, type := i8, extra := [i1] }

def sumInputs : Root (.pair (.value i8) (.value i8)) where
  op := addCarry
  args := puddle_do
    let x ← Args.value i8
    let y ← Args.value i8
    return .pair x y

def commute : Create (.pair (.value i8) (.value i8)) (bundle [i8, i1]) := puddle_do
  let results ← Create.op (.arith .addui_extended) [⟨i8, .snd .input⟩, ⟨i8, .fst .input⟩] [i8, i1]
  return results

def commutePattern := sumInputs.rewrite commute

theorem commute_valid : Puddle.CTree.Pattern.Valid commutePattern := by
  refine sumInputs.rewrite_valid commute ?_
  simp [Root.Preserves, sumInputs, commute, Create.semantics, addCarry, Op.accepts, i8, i1,
    puddle, Arith.interpretOp']
  intro a b _ _
  rw [Data.LLVM.Int.add_comm a b]
  have eq : a.uaddOverflowFlag b = b.uaddOverflowFlag a := by
    cases a <;> cases b <;> simp [Data.LLVM.Int.uaddOverflowFlag, BitVec.uaddOverflow, Nat.add_comm]
  rw [eq]
  simp

-- A replacement cannot drop the carry result.
/-- error: Application type mismatch -/
#guard_msgs(error, substring := true) in
example := sumInputs.rewrite (Create.op (.arith .addi) [⟨i8, .fst .input⟩, ⟨i8, .snd .input⟩] [i8])

/-- Exercise a nested creation helper. The sum stays live while the carry is reused twice. -/
def reuseCarry : Create (.pair (.value i8) (.value i8)) (bundle [i8, i1]) := puddle_do
  let results ← commute
  let flag ← Create.one (.arith .andi) [⟨i1, results.snd.fst⟩, ⟨i1, results.snd.fst⟩] i1
  return .pair results.fst (.pair flag .unit)

/-- A creation helper can expose its two symbolic results without exposing its builder. -/
@[puddle] theorem commute_run (xs : RuntimeValue × RuntimeValue) (mem : MemoryState)
    (k : (bundle [i8, i1]).Values RuntimeValue → MemoryState → Create.Tree) :
    commute.run xs mem k = _root_.CTree.bind
      (Veir.CTree.interpretOp' (.arith .addui_extended) default #[i8, i1] #[xs.2, xs.1] #[] mem)
      (fun out => k (out.1[0]!, out.1[1]!, ()) out.2.1) := by
  rfl

attribute [local irreducible] commute

theorem reuseCarry_valid : Puddle.CTree.Pattern.Valid (sumInputs.rewrite reuseCarry) := by
  refine sumInputs.rewrite_valid reuseCarry ?_
  have idem (x : Data.LLVM.Int 1) : x.and x = x := by
    cases x <;> simp [Data.LLVM.Int.and] <;> rfl
  dsimp only [Root.Preserves, sumInputs, reuseCarry, Create.semantics, Args.letIn, Args.Models,
    Ref.eval, Create.letIn, Create.run]
  simp only [commute_run]
  simp [addCarry,
    Op.accepts, i8, i1, puddle, Arith.interpretOp', idem]
  intro a b _ _
  rw [Data.LLVM.Int.add_comm a b]
  have eq : a.uaddOverflowFlag b = b.uaddOverflowFlag a := by
    cases a <;> cases b <;> simp [Data.LLVM.Int.uaddOverflowFlag, BitVec.uaddOverflow, Nat.add_comm]
  rw [eq]
  simp

/-- Match through result 1 alone and export both results, including result 0. -/
def viaCarry : Root (bundle [i8, i1]) where
  op := { code := .arith .xori, type := i1 }
  args := puddle_do
    let add ← Args.producerAt addCarry ⟨1, by decide⟩ sumInputs.args
    let _same ← Args.same add.fst.snd.fst
    return add.fst

theorem viaCarry_models :
    viaCarry.args.Models () #[] #[] fun types values exports =>
      types = #[i1, i1] ∧ values = #[exports.2.1, exports.2.1] := by
  dsimp only [viaCarry, sumInputs, addCarry, Args.letIn, Args.Models, allResults, Op.types,
    Ref.eval, select]
  intros
  exact ⟨rfl, rfl⟩

private def carrySample := r#""builtin.module"() ({
  %a = "arith.constant"() <{value = 255 : i8}> : () -> i8
  %b = "arith.constant"() <{value = 3 : i8}> : () -> i8
  %sum, %carry = "arith.addui_extended"(%a, %b) : (i8, i8) -> (i8, i1)
  %xor = "arith.xori"(%carry, %carry) : (i1, i1) -> i1
  "test.test"(%sum, %xor) : (i8, i1) -> ()
}) : () -> ()"#

private def testCarry : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString carrySample.toUTF8).toOption
  let a := mod.body! ctx.raw
  let b := a.next! ctx.raw
  let add := b.next! ctx.raw
  let xorOp := add.next! ctx.raw
  let user := xorOp.next! ctx.raw
  let (sum, carry, _) ← viaCarry.run ctx xorOp
  guard (sum.val = (add.getResult 0 : ValuePtr) ∧ carry.val = (add.getResult 1 : ValuePtr))
  let m := MatchProg.build viaCarry.lower
  let assignment ← m.run ctx.raw xorOp
  guard (assignment.getValue m.exports.1 = some sum.val)
  guard (assignment.getValue m.exports.2.1 = some carry.val)
  let wrong : Root (.pair (.value i8) (.value i8)) := { sumInputs with op := { addCarry with extra := [i8] } }
  guard ((wrong.run ctx add).isNone)
  guard (((MatchProg.build wrong.lower).run ctx.raw add).isNone)
  let some (created, some (ops, values)) := (sumInputs.rewrite reuseCarry).interpret ctx add | none
  guard (ops.size = 2)
  let carryResult : ValuePtr := ops[0]!.getResult 1
  guard (ops[1]!.getOperands! created.raw = #[carryResult, carryResult])
  guard (values = #[(ops[0]!.getResult 0 : ValuePtr), (ops[1]!.getResult 0 : ValuePtr)])
  -- Run one step only. Commutation is symmetric.
  let rw : PatternRewriter OpCode := { ctx, hasDoneAction := false, worklist := .empty }
  let result ← if hin : add.InBounds ctx.raw then commutePattern.compile.run rw add hin else none
  let after := result.ctx
  let newSum := user.getOperand! after.raw 0
  let newAdd ← newSum.definingOp?
  guard (newAdd.getOperands! after.raw = #[(b.getResult 0 : ValuePtr), (a.getResult 0 : ValuePtr)])
  guard (newSum = (newAdd.getResult 0 : ValuePtr))
  guard (xorOp.getOperand! after.raw 0 = (newAdd.getResult 1 : ValuePtr))
  guard (xorOp.getOperand! after.raw 1 = (newAdd.getResult 1 : ValuePtr))

#guard testCarry.isSome

end ScopedPuddleIRTest
