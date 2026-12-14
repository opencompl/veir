import Veir.PatternRewriter.Puddle.Tactic.Prepare
import Veir.PatternRewriter.Puddle.Frontend.Builders
import Veir.PatternRewriter.Puddle.Execution.Rewrite
import UnitTest.Puddle.Inputs
import UnitTest.Puddle.IR.Scoped.Validity

open Veir Veir.Puddle Veir.Puddle.Scoped
open ScopedProgramTest (fits Li Addi Ty)

namespace ScopedChecks

attribute [local puddle] OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp'
  Puddle.CTree.CanInterpretTo Riscv.interpretOp' Riscv.interpretOpCTree RuntimeValue.isRefinedBy

-- Deliberately allow the inspector to return an incorrect immediate. Only
-- the subsequent equality guard licenses the use of its output in creation.
def readImmediate (wrong : Bool) (ctx : IRContext OpCode) (op : OperationPtr) :
    Option RISCVImmediateProperties :=
  if wrong then some (.mk 0) else some (op.getProperties! ctx (OpCode.riscv .li))

def checkRoot (reject : Bool) (ctx : IRContext OpCode) (op : OperationPtr) : Option Unit := do
  guard (!reject && op.getOpType! ctx == .riscv .add)

open Veir.Puddle.Frontend in
def checkedAdd (wrong reject : Bool) := pattern do
  let t ← typeOf RegisterType
  let li ← operation (.riscv .li) [] [t] fits
  let md ← inspectOperation (O := Addi) li (readImmediate wrong)
  matchNative (li.properties, md) (fun (p, q) => p.value == q.value)
  let x ← value t
  let add := root (.riscv .add) [x, li.res 0] [t]
  inspectOperation (O := Unit) add.op (checkRoot reject)
  rewriteRoot add do
    let result ← createOp (.riscv .addi) [x] [t] md
    replace [result.get 0]

theorem checkedAdd_valid (wrong reject : Bool) :
    Puddle.CTree.Pattern.Valid (checkedAdd wrong reject).lower := by
  refine (checkedAdd wrong reject).rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro t _ p hp _ v hv _ ⟨x, rfl⟩ root _ _ md eq mem
  revert hp v
  simp [puddle, fits, Data.RISCV.li, ← eq, RISCVImmediateProperties.immField]
  veir_bv_decide

open Veir.Puddle.Frontend in
def addZero := pattern do
  let t ← typeOf RegisterType
  let a ← operation (.riscv .li) [] [t]
  let b ← operation (.riscv .li) [] [t]
  matchNative (a.properties, b.properties) (fun (p, q) => p.value != q.value && q.value == 0)
  let add := root (.riscv .add) [a.res 0, b.res 0] [t]
  rewriteRoot add do
    replace [a.res 0]

def testAdd : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString ScopedProgramTest.sample.toUTF8).toOption
  let x := mod.body! ctx.raw
  let a := (((x.next! ctx.raw).next! ctx.raw).next! ctx.raw).next! ctx.raw
  let c := (a.next! ctx.raw).next! ctx.raw
  let user := c.next! ctx.raw
  guard ((addZero.lower.matcher.run ctx.raw a).isNone)
  guard ((addZero.lower.matcher.run ctx.raw c).isSome)
  guard (((checkedAdd true false).lower.matcher.run ctx.raw a).isNone)
  guard (((checkedAdd false true).lower.matcher.run ctx.raw a).isNone)
  let some (after, some (ops, vs)) := (checkedAdd false false).lower.interpret ctx a | none
  guard (ops.size = 1 && vs == #[(ops[0]!.getResult 0 : ValuePtr)])
  guard ((ops[0]!.getProperties! after.raw (OpCode.riscv .addi)).value = -2048#64)
  guard (ops[0]!.getOperands! after.raw = #[(x.getResult 0 : ValuePtr)])
  let after ← RewritePattern.applyInContext (checkedAdd false false).compile.run ctx mod
  let newAdd ← (user.getOperand! after.raw 0).definingOp?
  guard (newAdd.getOpType! after.raw = .riscv .addi)

#guard testAdd.isSome

-- Inspect a root, check a single property and compare typed tuples. The
-- inspected metadata is available to subsequent guards and the creation.
def readLi (ctx : IRContext OpCode) (op : OperationPtr) : Option (TypeAttr × RISCVImmediateProperties) :=
  some (((op.getResult 0 : ValuePtr).getType! ctx), op.getProperties! ctx (OpCode.riscv .li))

open Veir.Puddle.Frontend in
def rebuild := pattern do
  let t ← typeOf RegisterType
  let li := root (.riscv .li) [] [t]
  matchNative li.properties fits
  let md ← inspectOperation (O := Ty × Li) li.op readLi
  matchNative (t, md) (fun (t, ty, p) => t == ty && p.value == -2048#64)
  matchNative (md.snd, li.properties) (fun (p, q) => p.value == q.value)
  rewriteRoot li do
    let copy ← createOp (.riscv .li) [] [md.fst] md.snd
    replace [copy.get 0]

theorem rebuild_valid : Puddle.CTree.Pattern.Valid rebuild.lower := by
  refine rebuild.rule.valid ?_
  prepare_scoped
  simp only [puddle_match]
  rintro t _ p _ _ _ ⟨ty, q⟩ _ eq mem
  simp [puddle, Data.RISCV.li]
  exact eq.symm

def testRebuild : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString ScopedProgramTest.sample.toUTF8).toOption
  let lo := (mod.body! ctx.raw).next! ctx.raw
  guard ((rebuild.lower.matcher.run ctx.raw (lo.next! ctx.raw)).isNone)
  let some (after, some (ops, _)) := rebuild.lower.interpret ctx lo | none
  guard (ops.size = 1)
  guard ((ops[0]!.getProperties! after.raw (OpCode.riscv .li)).value = -2048#64)

#guard testRebuild.isSome

-- A check output cannot become a structural operand, even when the Lean
-- type of the inspected value matches the expected type of the operand.
open Veir.Puddle.Frontend in
example : (reify (do
    let t ← typeOf RegisterType
    let li ← operation (.riscv .li) [] [t]
    let md ← inspectOperation (O := ScopedProgramTest.Ty) li (fun _ _ => none)
    let x ← value md
    let add := root (.riscv .add) [x, li.res 0] [t]
    rewriteRoot add do replace [x])).isSome = false := by decide +kernel

end ScopedChecks
