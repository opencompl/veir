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
def matchZero (reject : Bool) : Matcher .value := matcher do
  let ty ← attr RegisterType
  let li ← operation (.riscv .li) [] [ty]
  inspectOperation (O := Unit) li.op (inspectLi reject)
  matchNative li.properties (fun p => p.value == 0)
  return li.res 0

-- A helper author only proves the consequence the rewrite needs.
theorem matchZero_value {reject : Bool} {z : Slot.value.V}
    (hz : (matchZero reject).Accepted z) : z.1 = .reg ⟨0#64⟩ := by
  prepare_scoped at hz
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
  rintro z hz t _ _ ⟨x, rfl⟩
  simp [puddle, Data.RISCV.add, matchZero_value hz]

open Monadic in
def matchImmediate (wrong : Bool) : Matcher .value (.prop (.riscv .addi)) := matcher do
  let ty ← attr RegisterType
  let li ← operation (.riscv .li) [] [ty] fits
  let md ← inspectOperation (O := Addi) li (ScopedChecks.readImmediate wrong)
  matchNative (li.properties, md) (fun (p, q) => p.value == q.value)
  return (li.res 0, md)

theorem matchImmediate_facts {wrong : Bool} {c : Slot.value.V} {md : RISCVImmediateProperties}
    (h : (matchImmediate wrong).AcceptedWith c md) :
    fits md = true ∧ c.1 = .reg ⟨md.value⟩ := by
  prepare_scoped at h
  simp [puddle, puddle_match, Data.RISCV.li, fits]
  grind

attribute [local irreducible] matchImmediate

open Monadic in
def addi (wrong : Bool) := pattern do
  let t ← attr RegisterType
  let x ← value t
  let (c, md) ← useMatcher (matchImmediate wrong)
  let add := root (.riscv .add) [x, c] [t]
  inspectOperation (O := Unit) add.op (ScopedChecks.checkRoot false)
  rewriteRoot add do
    let result ← createOp (.riscv .addi) [x] [t] md
    replace [result.get 0]

theorem addi_valid (wrong : Bool) : Puddle.CTree.Pattern.Valid (addi wrong).lower := by
  refine (addi wrong).rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro t _ _ ⟨x, rfl⟩ c md h root _ _ mem
  obtain ⟨hp, eq⟩ := matchImmediate_facts h
  revert hp
  simp [puddle, fits, eq, RISCVImmediateProperties.immField]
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
  rintro a ha b hb
  simp [puddle, Data.RISCV.add, matchZero_value ha, matchZero_value hb]

open Direct in
def directZero (reject : Bool) := puddle% do
  let z ← useMatcher (matchZero reject)
  let t ← attr RegisterType
  let x ← value t
  let add := root (.riscv .add) [x, z] [t]
  rewriteRoot add do
    replace [x]

-- The same relational fact also works with ordinary transparency.
attribute [local semireducible] matchImmediate

open Direct in
def directAddi (wrong : Bool) := puddle% do
  let t ← attr RegisterType
  let x ← value t
  let (c, md) ← useMatcher (matchImmediate wrong)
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
  rintro z hz t _ _ ⟨x, rfl⟩
  simp [puddle, Data.RISCV.add, matchZero_value hz]

theorem directAddi_valid (wrong : Bool) :
    Puddle.CTree.Pattern.Valid (directAddi wrong).lower := by
  refine (directAddi wrong).rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro t _ _ ⟨x, rfl⟩ c md h root _ _ mem
  obtain ⟨hp, eq⟩ := matchImmediate_facts h
  revert hp
  simp [puddle, fits, eq, RISCVImmediateProperties.immField]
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
def nested : Matcher .value := matcher do
  let x ← useMatcher (matchZero false)
  return x

theorem nested_value {z : Slot.value.V} (h : nested.Accepted z) :
    z.1 = .reg ⟨0#64⟩ := by
  prepare_scoped at h
  simp only [puddle_match]
  exact fun _ hz => matchZero_value hz

-- Expansion is opt-in, even when the matcher is used inside another.
theorem nested_accepted_iff (z : Slot.value.V) :
    nested.Accepted z ↔ (matchZero false).Accepted z := by
  prepare_scoped
  simp only [puddle_match]

-- A nested check can export metadata along with the value it constrains.
open Monadic in
def nestedImmediate : Matcher .value (.prop (.riscv .addi)) := matcher do
  let (x, md) ← useMatcher (matchImmediate false)
  return (x, md)

theorem nestedImmediate_accepted_iff (c : Slot.value.V) (md : RISCVImmediateProperties) :
    nestedImmediate.AcceptedWith c md ↔ (matchImmediate false).AcceptedWith c md := by
  prepare_scoped
  simp only [puddle_match]

example {c : Slot.value.V} {md : RISCVImmediateProperties}
    (h : nestedImmediate.AcceptedWith c md) : fits md = true := by
  rw [nestedImmediate_accepted_iff] at h
  exact (matchImmediate_facts h).1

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
  rintro z hz c hc
  simp [puddle, Data.RISCV.add, matchZero_value hz, (ScopedFrontends.Do.matchLi_facts hc).2]

-- Discarding a unit check keeps the same scope. A metadata-producing
-- check between two such helpers still has to occupy exactly one level.
open Monadic in
def interleaved := pattern do
  let a ← useMatcher (matchZero false)
  let (b, md) ← useMatcher (matchImmediate false)
  let c ← useMatcher (matchZero true)
  matchNative md (fun p => p.value == 0)
  let user := root (.test .test) [a, b, c] []
  rewriteRoot user do
    let copy ← createOp (.test .test) [a, b, c] [] user.properties
    replace []

theorem interleaved_valid : Puddle.CTree.Pattern.Valid interleaved.lower := by
  refine interleaved.rule.valid ?_
  prepare_scoped
  simp only [puddle_match]
  simp [puddle]

end ScopedMatchers
