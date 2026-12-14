import Veir.PatternRewriter.Puddle.Frontend.Builders
import Veir.PatternRewriter.Puddle.Tactic.Prepare
import UnitTest.Puddle.IR.Scoped.Validity

open Veir Veir.Puddle Veir.Puddle.Scoped
open ScopedProgramTest (fits Li Addi Constant)

namespace ScopedFrontends

attribute [local puddle] OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp'
  Puddle.CTree.CanInterpretTo Riscv.interpretOp' Riscv.interpretOpCTree RuntimeValue.isRefinedBy

namespace Do
open Veir.Puddle.Frontend

def matchLi (test : PropertyMatcher (OpCode.riscv .li)) : Scoped.MatchProg .structural Γ Constant := matcher do
  let ty ← typeOf RegisterType
  let li ← operation (.riscv .li) [] [ty] test
  return (li.res 0).pair li.properties

theorem matchLi_facts {Γ : Shape} {test : PropertyMatcher (OpCode.riscv .li)}
    {env : Γ.V} {c : Constant.V} (h : (matchLi test).Accepted env c) :
    test c.2 = true ∧ c.1.1 = .reg ⟨c.2.value⟩ := by
  prepare_scoped at h
  simp [puddle, puddle_match, Data.RISCV.li]
  exact fun _ _ hp _ => hp

attribute [local irreducible] matchLi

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

theorem addZero_valid : Puddle.CTree.Pattern.Valid addZero.lower := by
  refine addZero.rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro t _ _ ⟨x, rfl⟩
  intro p hp
  simp at hp
  simp [puddle, Data.RISCV.add, Data.RISCV.li, hp]

theorem addi_valid : Puddle.CTree.Pattern.Valid addi.lower := by
  refine addi.rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro t _ _ ⟨x, rfl⟩ c hc root _ _ mem
  obtain ⟨hp, eq⟩ := matchLi_facts hc
  revert hp
  simp [puddle, fits, eq, RISCVImmediateProperties.immField]
  veir_bv_decide

theorem mask_valid : Puddle.CTree.Pattern.Valid mask.lower := by
  refine mask.rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro t _ _ ⟨x, rfl⟩
  simp [puddle, RISCVImmediateProperties.immField]
  all_goals veir_bv_decide

theorem extend_valid : Puddle.CTree.Pattern.Valid extend.lower := by
  refine extend.rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro t _ _ ⟨x, rfl⟩
  simp [puddle]
  all_goals veir_bv_decide

end Do

-- Reification checks scope and replacement arity.
section
open Veir.Puddle.Frontend

-- A replacement cannot silently drop a result.
example : (reify (do
    let t ← typeOf RegisterType
    let add := root (.riscv .li) [] [t]
    rewriteRoot add do replace [])).isSome = false := by decide +kernel

-- Reification permits disconnected graphs. The ordinary handle checker
-- accepts the free value, but a walk from this root cannot discover it.
def disconnected := pattern do
  let t ← typeOf RegisterType
  let x ← value t
  let li := root (.riscv .li) [] [t]
  rewriteRoot li do replace [x]

example : disconnected.lower.checkStructure.isSome = true := by decide +kernel
example : disconnected.rule.checkStatic = false := by decide +kernel
example : ¬disconnected.rule.Valid := by
  rw [Scoped.Pattern.valid_iff]
  exact fun h => Bool.false_ne_true h.1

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
