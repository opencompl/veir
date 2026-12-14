import UnitTest.Puddle.Frontend.Checks

open Veir Veir.Puddle Veir.Puddle.Scoped
open ScopedProgramTest (Addi)

namespace ScopedCreation

-- Root properties are available even when there are no checks.
open Veir.Puddle.Frontend in
def copyLi := pattern do
  let t ← typeOf RegisterType
  let li := root (.riscv .li) [] [t]
  rewriteRoot li do
    let ty ← createType (RegisterType.mk .int none)
    let c ← createOp (.riscv .li) [] [ty] li.properties
    replace [c.get 0]

-- Omit a default property, or supply a literal, without a separate binding.
open Veir.Puddle.Frontend in
def copyAdd := pattern do
  let t ← typeOf RegisterType
  let x ← value t
  let y ← value t
  let add := root (.riscv .add) [x, y] [t]
  rewriteRoot add do
    let sum ← createOp (.riscv .add) [x, y] [t]
    let result ← createOp (.riscv .addi) [sum.get 0] [t] (.literal (.mk 0))
    replace [result.get 0]

open Veir.Puddle.Frontend in
def copyPair := pattern do
  let t ← typeOf RegisterType
  let x ← value t
  let user := root (.test .test) [x] [t, t]
  rewriteRoot user do
    let ys ← createOp (.test .test) [x] [t, t] user.properties
    replace [ys.get 0, ys.get 1]

-- The same constructor infers both result shapes without return annotations.
open Veir.Puddle.Frontend in
def plain := matcher do
  let t ← typeOf RegisterType
  let li ← operation (.riscv .li) [] [t]
  return li.res 0

open Veir.Puddle.Frontend in
def withMetadata := matcher do
  let t ← typeOf RegisterType
  let li ← operation (.riscv .li) [] [t]
  let p ← inspectOperation (O := Addi) li.op (ScopedChecks.readImmediate false)
  return (li.res 0, p)

example : Matcher .unit .value := plain
example : Matcher .unit .value (.prop (.riscv .addi)) := withMetadata

end ScopedCreation
