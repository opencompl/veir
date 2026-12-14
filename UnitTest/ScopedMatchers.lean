import Veir.PatternRewriter.Puddle.ScopedPrepare
import Veir.PatternRewriter.Puddle.ScopedSyntax
import UnitTest.ScopedChecks
import UnitTest.ScopedFrontends

open Veir Veir.Puddle Veir.Puddle.Scoped Veir.Puddle.Scoped.Program
open ScopedProgramTest (fits Addi)

namespace ScopedMatchers

attribute [local puddle] OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp'
  Puddle.CTree.CanInterpretTo Riscv.interpretOp' Riscv.interpretOpCTree RuntimeValue.isRefinedBy

def inspectLi (reject : Bool) (ctx : IRContext OpCode) (op : OperationPtr) : Option Unit := do
  guard (!reject && op.getOpType! ctx == .riscv .li)

open Monadic in
def matchZero (reject : Bool) : Matcher .value := mixedMatcher do
  let ty ← attr RegisterType
  let li ← operation (.riscv .li) [] [ty]
  inspectOperation (O := Unit) li.op (inspectLi reject)
  matchNative li.properties (fun p => p.value == 0)
  return li.res 0

@[puddle_match] theorem matchZero_models (reject : Bool) (k : Slot.value.V → Prop) :
    (matchZero reject).Models k ↔ ∀ reg : RegisterType,
      let t := TypeAttr.of RegisterType reg
      ∀ p : propertiesOf (.riscv .li : OpCode),
        IsFromVerifiedOp (.riscv .li) #[] #[t] p →
        p.value = 0 → k (.reg ⟨p.value⟩, t) := by
  prepare_scoped
  simp [puddle, puddle_match, Data.RISCV.li]

attribute [local irreducible] matchZero

open Monadic in
def addZero (reject : Bool) := pattern do
  let z ← useMatcher (matchZero reject)
  let t ← attr RegisterType
  let x ← value t
  let add := root (.riscv .add) [x, z] [t]
  rewriteRoot add do
    replace [x]

theorem addZero_valid (reject : Bool) : Puddle.CTree.Pattern.Valid (addZero reject).lower := by
  refine (addZero reject).rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro reg p _ hp t _ _ ⟨x, rfl⟩
  simp [puddle, List.map, Data.RISCV.add, hp]

open Monadic in
def matchImmediate (wrong : Bool) : Matcher .value (.prop (.riscv .addi)) := mixedMatcherWith do
  let ty ← attr RegisterType
  let li ← operation (.riscv .li) [] [ty] fits
  let md ← inspectOperation (O := Addi) li (ScopedChecks.readImmediate wrong)
  matchNative (li.properties, md) (fun (p, q) => p.value == q.value)
  return (li.res 0, md)

@[puddle_match] theorem matchImmediate_models (wrong : Bool)
    (k : Slot.value.V → RISCVImmediateProperties → Prop) :
    (matchImmediate wrong).ModelsWith k ↔ ∀ reg : RegisterType,
      let t := TypeAttr.of RegisterType reg
      ∀ p : propertiesOf (.riscv .li : OpCode), fits p = true →
        IsFromVerifiedOp (.riscv .li) #[] #[t] p →
        ∀ md : propertiesOf (OpCode.riscv .addi : OpCode), p.value = md.value →
          k (.reg ⟨p.value⟩, t) md := by
  prepare_scoped
  simp [puddle, puddle_match, Data.RISCV.li]

attribute [local irreducible] matchImmediate

open Monadic in
def addi (wrong : Bool) := pattern do
  let t ← attr RegisterType
  let x ← value t
  let (c, md) ← useMatcherWith (matchImmediate wrong)
  let add := root (.riscv .add) [x, c] [t]
  inspectOperation (O := Unit) add.op (ScopedChecks.checkRoot false)
  rewriteRoot add do
    let result ← createOp (.riscv .addi) [x] [t] md
    replace [result.get 0]

theorem addi_valid (wrong : Bool) : Puddle.CTree.Pattern.Valid (addi wrong).lower := by
  refine (addi wrong).rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro t _ _ ⟨x, rfl⟩ reg p hp _ md eq root _ _ mem
  revert hp
  simp [puddle, List.map, fits, ← eq, RISCVImmediateProperties.immField]
  veir_bv_decide

open Monadic in
def twoZeros := pattern do
  let a ← useMatcher (matchZero false)
  let b ← useMatcher (matchZero true)
  let t ← attr RegisterType
  let add := root (.riscv .add) [a, b] [t]
  rewriteRoot add do replace [a]

theorem twoZeros_valid : Puddle.CTree.Pattern.Valid twoZeros.lower := by
  refine twoZeros.rule.valid ?_
  prepare_scoped
  simp only [puddle_match]
  rintro t p _ hp t' q _ hq
  simp [puddle, List.map, Data.RISCV.add, hq]

open Direct in
def directZero (reject : Bool) := puddle% do
  let z ← useMatcher (matchZero reject)
  let t ← attr RegisterType
  let x ← value t
  let add := root (.riscv .add) [x, z] [t]
  rewriteRoot add do
    replace [x]

-- The same simp lemma should also work with ordinary transparency.
attribute [local semireducible] matchImmediate

open Direct in
def directAddi (wrong : Bool) := puddle% do
  let t ← attr RegisterType
  let x ← value t
  let (c, md) ← useMatcherWith (matchImmediate wrong)
  let add := root (.riscv .add) [x, c] [t]
  inspectOperation (O := Unit) add.op (ScopedChecks.checkRoot false)
  rewriteRoot add do
    let result ← createOp (.riscv .addi) [x] [t] md
    replace [result.fst]

theorem directZero_valid (reject : Bool) :
    Puddle.CTree.Pattern.Valid (directZero reject).lower := by
  refine (directZero reject).rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro reg p _ hp t _ _ ⟨x, rfl⟩
  simp [puddle, List.map, Data.RISCV.add, hp]

theorem directAddi_valid (wrong : Bool) :
    Puddle.CTree.Pattern.Valid (directAddi wrong).lower := by
  refine (directAddi wrong).rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro t _ _ ⟨x, rfl⟩ reg p hp _ md eq root _ _ mem
  revert hp
  simp [puddle, List.map, fits, ← eq, RISCVImmediateProperties.immField]
  veir_bv_decide

def execute : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString ScopedProgramTest.sample.toUTF8).toOption
  let x := mod.body! ctx.raw
  let a := (((x.next! ctx.raw).next! ctx.raw).next! ctx.raw).next! ctx.raw
  let c := (a.next! ctx.raw).next! ctx.raw
  for rule in [addZero, directZero] do
    guard (((rule true).lower.matcher.run ctx.raw c).isNone)
    guard (((rule false).lower.matcher.run ctx.raw a).isNone)
    let some (_, some (ops, vs)) := (rule false).lower.interpret ctx c | none
    guard (ops.isEmpty && vs == #[(x.getResult 0 : ValuePtr)])
  for rule in [addi, directAddi] do
    guard (((rule true).lower.matcher.run ctx.raw a).isNone)
    let some (after, some (ops, _)) := (rule false).lower.interpret ctx a | none
    guard (ops.size = 1)
    guard ((ops[0]!.getProperties! after.raw (OpCode.riscv .addi)).value = -2048#64)
    let after ← RewritePattern.applyInContext (rule false).lower.compile.run ctx mod
    let op ← ((c.next! ctx.raw).getOperand! after.raw 0).definingOp?
    guard (op.getOpType! after.raw = .riscv .addi)

#guard execute.isSome

-- An inspection cannot populate the structural result of a reusable matcher.
open Monadic in
example : (buildMatcher (do
    let t ← attr RegisterType
    let li ← operation (.riscv .li) [] [t]
    let md ← inspectOperation (O := Addi) li (ScopedChecks.readImmediate false)
    return (md, Var.unit))).isNone = true := by decide +kernel

-- A second helper can reuse the first one's lemma without expanding its body.
open Monadic in
def nested : Matcher .value := mixedMatcher do
  let x ← useMatcher (matchZero false)
  return x

@[puddle_match] theorem nested_models (k : Slot.value.V → Prop) :
    nested.Models k ↔ (matchZero false).Models k := by
  prepare_scoped
  simp only [puddle_match]

-- The next structural helper accepts an arbitrary surrounding scope. Its
-- caller still reasons about the two helpers exclusively via their lemmas.
open Monadic ScopedFrontends.Do in
def mixedAndGraph := pattern do
  let a ← useMatcher (matchZero false)
  let b ← useGraph (matchLi fits)
  let t ← attr RegisterType
  let add := root (.riscv .add) [a, b.fst] [t]
  rewriteRoot add do replace [b.fst]

attribute [local irreducible] ScopedFrontends.Do.matchLi

theorem mixedAndGraph_valid : Puddle.CTree.Pattern.Valid mixedAndGraph.lower := by
  refine mixedAndGraph.rule.valid ?_
  prepare_scoped
  simp only [puddle_match]
  rintro reg p _ hp reg' q _ _
  simp [puddle, List.map, Data.RISCV.add, hp]

end ScopedMatchers
