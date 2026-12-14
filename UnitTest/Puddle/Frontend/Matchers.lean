import Veir.PatternRewriter.Puddle.Frontend.Builders
import UnitTest.Puddle.Frontend.Checks
import UnitTest.Puddle.Frontend.Builders

open Veir Veir.Puddle Veir.Puddle.Scoped
open ScopedProgramTest (fits Addi)

namespace ScopedMatchers

def inspectLi (reject : Bool) (ctx : IRContext OpCode) (op : OperationPtr) : Option Unit := do
  guard (!reject && op.getOpType! ctx == .riscv .li)

open Veir.Puddle.Frontend in
def matchZero (reject : Bool) : Matcher .unit .value := matcher do
  let ty ← typeOf RegisterType
  let li ← operation (.riscv .li) [] [ty]
  inspectOperation (O := Unit) li.op (inspectLi reject)
  matchNative li.properties (fun p => p.value == 0)
  return li.res 0

open Veir.Puddle.Frontend in
def addZero (reject : Bool) := pattern do
  let z ← useMatcher (matchZero reject)
  let t ← typeOf RegisterType
  let x ← value t
  let add := root (.riscv .add) [x, z] [t]
  rewriteRoot add do
    replace [x]

open Veir.Puddle.Frontend in
def matchImmediate (wrong : Bool) : Matcher .unit .value (.prop (.riscv .addi)) := matcher do
  let ty ← typeOf RegisterType
  let li ← operation (.riscv .li) [] [ty] fits
  let md ← inspectOperation (O := Addi) li (ScopedChecks.readImmediate wrong)
  matchNative (li.properties, md) (fun (p, q) => p.value == q.value)
  return (li.res 0, md)

open Veir.Puddle.Frontend in
def addi (wrong : Bool) := pattern do
  let t ← typeOf RegisterType
  let x ← value t
  let (c, md) ← useMatcher (matchImmediate wrong)
  let add := root (.riscv .add) [x, c] [t]
  inspectOperation (O := Unit) add.op (ScopedChecks.checkRoot false)
  rewriteRoot add do
    let result ← createOp (.riscv .addi) [x] [t] md
    replace [result.get 0]

open Veir.Puddle.Frontend in
def twoZeros := pattern do
  let a ← useMatcher (matchZero false)
  let b ← useMatcher (matchZero true)
  let t ← typeOf RegisterType
  let add := root (.riscv .add) [a, b] [t]
  rewriteRoot add do replace [a]

def execute : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString ScopedProgramTest.sample.toUTF8).toOption
  let x := mod.body! ctx.raw
  let a := (((x.next! ctx.raw).next! ctx.raw).next! ctx.raw).next! ctx.raw
  let c := (a.next! ctx.raw).next! ctx.raw
  guard (((addZero true).lower.matcher.run ctx.raw c).isNone)
  guard (((addZero false).lower.matcher.run ctx.raw a).isNone)
  let some (_, some (ops, vs)) := (addZero false).lower.interpret ctx c | none
  guard (ops.isEmpty && vs == #[(x.getResult 0 : ValuePtr)])
  guard (((addi true).lower.matcher.run ctx.raw a).isNone)
  let some (after, some (ops, _)) := (addi false).lower.interpret ctx a | none
  guard (ops.size = 1)
  guard ((ops[0]!.getProperties! after.raw (OpCode.riscv .addi)).value = -2048#64)
  let after ← RewritePattern.applyInContext (addi false).compile.run ctx mod
  let op ← ((c.next! ctx.raw).getOperand! after.raw 0).definingOp?
  guard (op.getOpType! after.raw = .riscv .addi)

#guard execute.isSome

-- An inspection cannot populate the structural result of a reusable matcher.
open Veir.Puddle.Frontend in
example : (buildMatcher (do
    let t ← typeOf RegisterType
    let li ← operation (.riscv .li) [] [t]
    let md ← inspectOperation (O := Addi) li (ScopedChecks.readImmediate false)
    return (md, Var.unit))).isNone = true := by decide +kernel

-- A nested check can export metadata along with the value it constrains.
open Veir.Puddle.Frontend in
def nestedImmediate : Matcher .unit .value (.prop (.riscv .addi)) := matcher do
  let (x, md) ← useMatcher (matchImmediate false)
  return (x, md)

open Veir.Puddle.Frontend ScopedFrontends.Do in
def mixedAndGraph := pattern do
  let a ← useMatcher (matchZero false)
  let b ← useGraph (matchLi fits)
  let t ← typeOf RegisterType
  let add := root (.riscv .add) [a, b.fst] [t]
  rewriteRoot add do replace [b.fst]

-- Discarding a unit check keeps the same scope. A metadata-producing
-- check between two such helpers still has to occupy exactly one level.
open Veir.Puddle.Frontend in
def interleaved := pattern do
  let a ← useMatcher (matchZero false)
  let (b, md) ← useMatcher (matchImmediate false)
  let c ← useMatcher (matchZero true)
  matchNative md (fun p => p.value == 0)
  let user := root (.test .test) [a, b, c] []
  rewriteRoot user do
    let copy ← createOp (.test .test) [a, b, c] [] user.properties
    replace []

open Veir.Puddle.Frontend

def matchAddWith : Matcher .value (.pair .value .value) := matcherWith fun x => do
  let t ← typeOf RegisterType
  let y ← value t
  let add ← operation (.riscv .add) [x, y] [t]
  return (add.res 0).pair y

def cancelAdd := pattern do
  let t ← typeOf RegisterType
  let x ← value t
  let sum ← useMatcher matchAddWith x
  let sub := root (.riscv .sub) [sum.fst, x] [t]
  rewriteRoot sub do replace [sum.snd]

-- Both subtraction roots see the same sum, but only the first reuses the
-- first operand of the addition.
def cancelSample := r#""builtin.module"() ({
  %x = "riscv.li"() <{value = 1 : i64}> : () -> !riscv.reg
  %y = "riscv.li"() <{value = 2 : i64}> : () -> !riscv.reg
  %s = "riscv.add"(%x, %y) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %a = "riscv.sub"(%s, %x) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %b = "riscv.sub"(%s, %y) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  "test.test"(%a, %b) : (!riscv.reg, !riscv.reg) -> ()
}) : () -> ()"#

def executeCancel : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString cancelSample.toUTF8).toOption
  let y := (mod.body! ctx.raw).next! ctx.raw
  let a := (y.next! ctx.raw).next! ctx.raw
  let b := a.next! ctx.raw
  let user := b.next! ctx.raw
  guard (cancelAdd.lower.matcher.run ctx.raw a).isSome
  guard (cancelAdd.lower.matcher.run ctx.raw b).isNone
  let after ← RewritePattern.applyInContext cancelAdd.compile.run ctx mod
  guard (user.getOperands! after.raw == #[(y.getResult 0 : ValuePtr), (b.getResult 0 : ValuePtr)])

#guard executeCancel.isSome

-- A deferred check can still read an input after the structural phase.
def checkImmediate : Matcher (.prop (.riscv .li)) .unit (.prop (.riscv .li)) :=
  matcherWith fun p => do
    matchNative p fits
    return (Var.unit, p)

end ScopedMatchers
