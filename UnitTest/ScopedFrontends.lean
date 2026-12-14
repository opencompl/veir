import Veir.PatternRewriter.Puddle.ScopedSyntax
import Veir.PatternRewriter.Puddle.ScopedPrepare
import UnitTest.ScopedPuddleProgram

open Veir Veir.Puddle Veir.Puddle.Scoped Veir.Puddle.Scoped.Program
open ScopedProgramTest (fits Li Addi Constant)

namespace ScopedFrontends

attribute [local puddle] OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp'
  Puddle.CTree.CanInterpretTo Riscv.interpretOp' Riscv.interpretOpCTree RuntimeValue.isRefinedBy

namespace Do
open Monadic

def matchLi (test : PropertyMatcher (OpCode.riscv .li)) : Graph Γ Constant := matcher do
  let ty ← attr RegisterType
  let li ← operation (.riscv .li) [] [ty] test
  return (li.res 0).pair li.properties

@[puddle, puddle_match] theorem matchLi_models {Γ : Slot} (test : PropertyMatcher (OpCode.riscv .li))
    (env : Γ.V) (k : Constant.V → Prop) :
    (matchLi test).Models env k ↔ ∀ reg : RegisterType,
      let t := TypeAttr.of RegisterType reg
      ∀ p : propertiesOf (.riscv .li : OpCode), test p = true →
        IsFromVerifiedOp (.riscv .li) #[] #[t] p →
        k ((.reg ⟨p.value⟩, t), p) := by
  prepare_scoped
  simp [puddle, Data.RISCV.li]

attribute [local irreducible] matchLi

def addZero := pattern do
  let ty ← attr RegisterType (fun t => t.index.isNone)
  let x ← value ty
  let z ← operation (.riscv .li) [] [ty] (fun p => p.value == 0)
  let add := root (.riscv .add) [x, z.res 0] [ty]
  rewriteRoot add do
    replace [x]

def addi := pattern do
  let ty ← attr RegisterType (fun t => t.index.isNone)
  let x ← value ty
  let c ← useGraph (matchLi fits)
  let add := root (.riscv .add) [x, c.fst] [ty]
  rewriteRoot add do
    let p ← native (I := Li) (O := Addi) c.snd (fun p => some p)
    let result ← createOp (.riscv .addi) [x] [ty] p
    replace [result.get 0]

def mask := pattern do
  let input ← attr RegisterType
  let x ← value input
  let ty ← attr RegisterType
  let shift ← operation (.riscv .srli) [x] [ty] (fun p => p.value == 63)
  let mask := root (.riscv .andi) [shift.res 0] [ty] (fun p => p.value == 1)
  rewriteRoot mask do
    replace [shift.res 0]

def extend := pattern do
  let input ← attr RegisterType
  let x ← value input
  let mid ← attr RegisterType
  let inner ← operation (.riscv .zextw) [x] [mid]
  let output ← attr RegisterType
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
  rintro t _ _ ⟨x, rfl⟩ reg p hp _ root _ _ mem
  revert hp
  simp [puddle, fits, RISCVImmediateProperties.immField]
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

namespace Syntax
open Direct

def matchLi (test : PropertyMatcher (OpCode.riscv .li)) : Graph Γ Constant := puddle_do
  let ty ← attr RegisterType
  let li ← operation (.riscv .li) [] [ty] test
  return .pair (li.res 0) li.properties

@[puddle, puddle_match] theorem matchLi_models {Γ : Slot} (test : PropertyMatcher (OpCode.riscv .li))
    (env : Γ.V) (k : Constant.V → Prop) :
    (matchLi test).Models env k ↔ ∀ reg : RegisterType,
      let t := TypeAttr.of RegisterType reg
      ∀ p : propertiesOf (.riscv .li : OpCode), test p = true →
        IsFromVerifiedOp (.riscv .li) #[] #[t] p →
        k ((.reg ⟨p.value⟩, t), p) := by
  prepare_scoped
  simp [puddle, Data.RISCV.li]

attribute [local irreducible] matchLi

def addZero := puddle% do
  let ty ← attr RegisterType (fun t => t.index.isNone)
  let x ← value ty
  let z ← operation (.riscv .li) [] [ty] (fun p => p.value == 0)
  let add := root (.riscv .add) [x, z.res 0] [ty]
  rewriteRoot add do
    replace [x]

def addi := puddle% do
  let ty ← attr RegisterType (fun t => t.index.isNone)
  let x ← value ty
  let c ← matchLi fits
  let add := root (.riscv .add) [x, c.fst] [ty]
  rewriteRoot add do
    let p ← native (I := Li) (O := Addi) c.snd (fun p => some p)
    let result ← createOp (.riscv .addi) [x] [ty] p
    replace [result.fst]

def mask := puddle% do
  let input ← attr RegisterType
  let x ← value input
  let ty ← attr RegisterType
  let shift ← operation (.riscv .srli) [x] [ty] (fun p => p.value == 63)
  let mask := root (.riscv .andi) [shift.res 0] [ty] (fun p => p.value == 1)
  rewriteRoot mask do
    replace [shift.res 0]

def extend := puddle% do
  let input ← attr RegisterType
  let x ← value input
  let mid ← attr RegisterType
  let inner ← operation (.riscv .zextw) [x] [mid]
  let output ← attr RegisterType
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
  rintro t _ _ ⟨x, rfl⟩ reg p hp _ root _ _ mem
  revert hp
  simp [puddle, fits, RISCVImmediateProperties.immField]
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

end Syntax

-- Equality of the trees includes all operands, predicates and native functions.
example {Γ : Slot} (test : PropertyMatcher (OpCode.riscv .li)) :
    (Do.matchLi test : Graph Γ _) = Syntax.matchLi test := by
  unfold Do.matchLi Syntax.matchLi
  rfl

example : Do.addZero = Syntax.addZero := by rfl
example : Do.addi = Syntax.addi := by
  unfold Do.addi Syntax.addi Do.matchLi Syntax.matchLi
  rfl
example : Do.mask = Syntax.mask := by rfl
example : Do.extend = Syntax.extend := by rfl

-- Malformed drafts must be rejected at construction time.
section
open Monadic

-- A replacement cannot silently drop a result.
example : checked (reify (do
    let t ← attr RegisterType
    let add := root (.riscv .li) [] [t]
    rewriteRoot add do replace [])) = false := by decide +kernel

-- A disconnected SSA value cannot be passed on as the replacement.
example : checked (reify (do
    let t ← attr RegisterType
    let x ← value t
    let li := root (.riscv .li) [] [t]
    rewriteRoot li do replace [x])) = false := by decide +kernel

-- A standard Lean tuple binding can pass the result of a helper to ordinary functions.
def captures : MatchM (Monadic.Value × Monadic.Property (.riscv .li)) := do
  let c ← useGraph (Do.matchLi fits)
  return (c.fst, c.snd)

example : (pattern do
    let t ← attr RegisterType (fun ty => ty.index.isNone)
    let x ← value t
    let (c, props) ← captures
    let add := root (.riscv .add) [x, c] [t]
    rewriteRoot add do
      let p ← native (I := Li) (O := Addi) props (fun p => some p)
      let res ← createOp (.riscv .addi) [x] [t] p
      replace [res.get 0]) = Do.addi := by rfl

end

section
open Direct

/-- error: expected a rewrite of the preceding root -/
#guard_msgs (error, substring := true) in
example := puddle% do
  let t ← attr RegisterType
  let li := root (.riscv .li) [] [t]
  rewriteRoot t do replace []

/-- error: the root name must be distinct from earlier matcher bindings -/
#guard_msgs (error, substring := true) in
example := puddle% do
  let t ← attr RegisterType
  let x ← value t
  let x := root (.riscv .add) [x, x] [t]
  rewriteRoot x do replace [x]

end

end ScopedFrontends
