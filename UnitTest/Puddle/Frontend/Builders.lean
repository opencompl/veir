import Veir.PatternRewriter.Puddle.Frontend.Builders
import UnitTest.Puddle.IR.Scoped.Basic

open Veir Veir.Puddle Veir.Puddle.Scoped
open ScopedProgramTest (fits Li Addi Constant)

namespace ScopedFrontends

namespace Do
open Veir.Puddle.Frontend

def matchLi (test : PropertyMatcher (OpCode.riscv .li)) : Scoped.MatchProg .structural Γ Constant := matcher do
  let ty ← typeOf RegisterType
  let li ← operation (.riscv .li) [] [ty] test
  return (li.res 0).pair li.properties

def addZero := pattern do
  let ty ← typeOf RegisterType (fun t => t.index.isNone)
  let x ← value ty
  let z ← operation (.riscv .li) [] [ty] (fun p => p.value == 0)
  let add := root (.riscv .add) [x, z.res 0] [ty]
  rewriteRoot add do
    replace [x]

def addi := pattern do
  let ty ← typeOf RegisterType (fun t => t.index.isNone)
  let x ← value ty
  let c ← useGraph (matchLi fits)
  let add := root (.riscv .add) [x, c.fst] [ty]
  rewriteRoot add do
    let p ← native (I := Li) (O := Addi) c.snd (fun p => some p)
    let result ← createOp (.riscv .addi) [x] [ty] p
    replace [result.get 0]

def mask := pattern do
  let input ← typeOf RegisterType
  let x ← value input
  let ty ← typeOf RegisterType
  let shift ← operation (.riscv .srli) [x] [ty] (fun p => p.value == 63)
  let mask := root (.riscv .andi) [shift.res 0] [ty] (fun p => p.value == 1)
  rewriteRoot mask do
    replace [shift.res 0]

def extend := pattern do
  let input ← typeOf RegisterType
  let x ← value input
  let mid ← typeOf RegisterType
  let inner ← operation (.riscv .zextw) [x] [mid]
  let output ← typeOf RegisterType
  let outer := root (.riscv .zextw) [inner.res 0] [output]
  rewriteRoot outer do
    replace [inner.res 0]

end Do

-- Reification checks scope and replacement arity.
section
open Veir.Puddle.Frontend

-- A replacement cannot silently drop a result.
example : (reify (do
    let t ← typeOf RegisterType
    let add := root (.riscv .li) [] [t]
    rewriteRoot add do replace [])).isSome = false := by decide +kernel

-- A standard Lean tuple binding can pass the result of a helper to ordinary functions.
def captures : MatchM (Frontend.Value × Frontend.Property (.riscv .li)) := do
  let c ← useGraph (Do.matchLi fits)
  return (c.fst, c.snd)

example : (pattern do
    let t ← typeOf RegisterType (fun ty => ty.index.isNone)
    let x ← value t
    let (c, props) ← captures
    let add := root (.riscv .add) [x, c] [t]
    rewriteRoot add do
      let p ← native (I := Li) (O := Addi) props (fun p => some p)
      let res ← createOp (.riscv .addi) [x] [t] p
      replace [res.get 0]) = Do.addi := by rfl

end

end ScopedFrontends
