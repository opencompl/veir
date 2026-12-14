import Veir.PatternRewriter.Puddle.Tactic.Prepare
import Veir.PatternRewriter.Puddle.Frontend.Builders
import UnitTest.Puddle.Frontend.Checks
import UnitTest.Puddle.Frontend.Builders

open Veir Veir.Puddle Veir.Puddle.Scoped
open ScopedProgramTest (fits Addi)

namespace ScopedMatchers

attribute [local puddle] OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp'
  Puddle.CTree.CanInterpretTo Riscv.interpretOp' Riscv.interpretOpCTree RuntimeValue.isRefinedBy

def inspectLi (reject : Bool) (ctx : IRContext OpCode) (op : OperationPtr) : Option Unit := do
  guard (!reject && op.getOpType! ctx == .riscv .li)

open Veir.Puddle.Frontend in
def matchZero (reject : Bool) : Matcher .unit .value := matcher do
  let ty ← typeOf RegisterType
  let li ← operation (.riscv .li) [] [ty]
  inspectOperation (O := Unit) li.op (inspectLi reject)
  matchNative li.properties (fun p => p.value == 0)
  return li.res 0

-- A helper author only proves the consequence the rewrite needs.
theorem matchZero_value {reject : Bool} {z : Shape.value.V}
    (hz : (matchZero reject).Accepted z) : z.1 = .reg ⟨0#64⟩ := by
  prepare_scoped at hz
  simp [puddle, puddle_match, Data.RISCV.li]

attribute [local irreducible] matchZero

open Veir.Puddle.Frontend in
def addZero (reject : Bool) := pattern do
  let z ← useMatcher (matchZero reject)
  let t ← typeOf RegisterType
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

open Veir.Puddle.Frontend in
def matchImmediate (wrong : Bool) : Matcher .unit .value (.prop (.riscv .addi)) := matcher do
  let ty ← typeOf RegisterType
  let li ← operation (.riscv .li) [] [ty] fits
  let md ← inspectOperation (O := Addi) li (ScopedChecks.readImmediate wrong)
  matchNative (li.properties, md) (fun (p, q) => p.value == q.value)
  return (li.res 0, md)

theorem matchImmediate_facts {wrong : Bool} {c : Shape.value.V} {md : RISCVImmediateProperties}
    (h : (matchImmediate wrong).AcceptedWith c md) :
    fits md = true ∧ c.1 = .reg ⟨md.value⟩ := by
  prepare_scoped at h
  simp [puddle, puddle_match, Data.RISCV.li, fits]
  grind

attribute [local irreducible] matchImmediate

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

theorem addi_valid (wrong : Bool) : Puddle.CTree.Pattern.Valid (addi wrong).lower := by
  refine (addi wrong).rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro t _ _ ⟨x, rfl⟩ c md h root _ _ mem
  obtain ⟨hp, eq⟩ := matchImmediate_facts h
  revert hp
  simp [puddle, fits, eq, RISCVImmediateProperties.immField]
  veir_bv_decide

open Veir.Puddle.Frontend in
def twoZeros := pattern do
  let a ← useMatcher (matchZero false)
  let b ← useMatcher (matchZero true)
  let t ← typeOf RegisterType
  let add := root (.riscv .add) [a, b] [t]
  rewriteRoot add do replace [a]

theorem twoZeros_valid : Puddle.CTree.Pattern.Valid twoZeros.lower := by
  refine twoZeros.rule.valid ?_
  prepare_scoped
  simp only [puddle_match]
  rintro a ha b hb
  simp [puddle, Data.RISCV.add, matchZero_value ha, matchZero_value hb]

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

-- A second helper can reuse the first one's lemma without expanding its body.
open Veir.Puddle.Frontend in
def nested : Matcher .unit .value := matcher do
  let x ← useMatcher (matchZero false)
  return x

theorem nested_value {z : Shape.value.V} (h : nested.Accepted z) :
    z.1 = .reg ⟨0#64⟩ := by
  prepare_scoped at h
  simp only [puddle_match]
  exact fun _ hz => matchZero_value hz

-- Expansion is opt-in, even when the matcher is used inside another.
theorem nested_accepted_iff (z : Shape.value.V) :
    nested.Accepted z ↔ (matchZero false).Accepted z := by
  prepare_scoped
  simp only [puddle_match]

-- A nested check can export metadata along with the value it constrains.
open Veir.Puddle.Frontend in
def nestedImmediate : Matcher .unit .value (.prop (.riscv .addi)) := matcher do
  let (x, md) ← useMatcher (matchImmediate false)
  return (x, md)

theorem nestedImmediate_accepted_iff (c : Shape.value.V) (md : RISCVImmediateProperties) :
    nestedImmediate.AcceptedWith c md ↔ (matchImmediate false).AcceptedWith c md := by
  prepare_scoped
  simp only [puddle_match]

example {c : Shape.value.V} {md : RISCVImmediateProperties}
    (h : nestedImmediate.AcceptedWith c md) : fits md = true := by
  rw [nestedImmediate_accepted_iff] at h
  exact (matchImmediate_facts h).1

-- The next structural helper accepts an arbitrary surrounding scope. Its
-- caller still reasons about the two helpers exclusively via their lemmas.
open Veir.Puddle.Frontend ScopedFrontends.Do in
def mixedAndGraph := pattern do
  let a ← useMatcher (matchZero false)
  let b ← useGraph (matchLi fits)
  let t ← typeOf RegisterType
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

theorem interleaved_valid : Puddle.CTree.Pattern.Valid interleaved.lower := by
  refine interleaved.rule.valid ?_
  prepare_scoped
  simp only [puddle_match]
  simp [puddle]

open Veir.Puddle.Frontend

def matchAddWith : Matcher .value (.pair .value .value) := matcherWith fun x => do
  let t ← typeOf RegisterType
  let y ← value t
  let add ← operation (.riscv .add) [x, y] [t]
  return (add.res 0).pair y

theorem matchAddWith_value {x : BitVec 64} {ty : TypeAttr} {a : (Shape.pair .value .value).V}
    (h : matchAddWith.Accepted a (args := (.reg ⟨x⟩, ty))) :
    ∃ y : BitVec 64, a.2.1 = .reg ⟨y⟩ ∧ a.1.1 = .reg ⟨x + y⟩ := by
  prepare_scoped at h
  simp [puddle, puddle_match, RuntimeValue.Conforms.registerType, Data.RISCV.add]

attribute [local irreducible] matchAddWith

def cancelAdd := pattern do
  let t ← typeOf RegisterType
  let x ← value t
  let sum ← useMatcher matchAddWith x
  let sub := root (.riscv .sub) [sum.fst, x] [t]
  rewriteRoot sub do replace [sum.snd]

theorem cancelAdd_valid : Puddle.CTree.Pattern.Valid cancelAdd.lower := by
  refine cancelAdd.rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro t _ _ ⟨x, rfl⟩ a ha
  obtain ⟨y, ey, e⟩ := matchAddWith_value ha
  simp [puddle, Data.RISCV.sub, ey, e]
  intros
  bv_decide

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

example (u : Unit) (a p : RISCVImmediateProperties) :
    checkImmediate.AcceptedWith u a (args := p) ↔ fits p = true ∧ a = p := by
  prepare_scoped
  simp [puddle_match]

end ScopedMatchers
