import Veir.PatternRewriter.Puddle.Frontend.Builders
import UnitTest.Puddle.IR.Scoped.Basic

open Veir Veir.Puddle Veir.Puddle.Scoped
open ScopedProgramTest (fits Li Addi Ty)

namespace ScopedChecks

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

open Veir.Puddle.Frontend in
def addZero := pattern do
  let t ← typeOf RegisterType
  let a ← operation (.riscv .li) [] [t]
  let b ← operation (.riscv .li) [] [t]
  matchNative (a.properties, b.properties) (fun (p, q) => p.value != q.value && q.value == 0)
  let add := root (.riscv .add) [a.res 0, b.res 0] [t]
  rewriteRoot add do
    replace [a.res 0]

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
