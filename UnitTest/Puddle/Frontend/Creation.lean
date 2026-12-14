import UnitTest.Puddle.Frontend.Checks
import UnitTest.Puddle.IR.Scoped.Examples

open Veir Veir.Puddle Veir.Puddle.Scoped
open ScopedProgramTest (Addi)

namespace ScopedCreation

attribute [local puddle] OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp'
  Puddle.CTree.CanInterpretTo Riscv.interpretOp' Riscv.interpretOpCTree RuntimeValue.isRefinedBy

-- Inspect the goal before the interpreter simp set can hide a regression.
local elab "guard_ctree_goal" : tactic => do
  let target ← Lean.Elab.Tactic.getMainTarget
  unless (target.find? (·.isConstOf ``Veir.CTree.interpretOp')).isSome do
    throwError "expected symbolic CTree operations"
  let internal := [``Scoped.Ref, ``BuildProg, ``Scoped.OperationPattern, ``readResults, ``resultValues, ``symbolicValues]
  let leftover := target.find? fun
    | .const n _ => internal.any (·.isPrefixOf n)
    | _ => false
  if let some e := leftover then
    throwError "unexpected scoped program in the CTree goal: {e}"

-- Root properties are available even when there are no checks.
open Veir.Puddle.Frontend in
def copyLi := pattern do
  let t ← typeOf RegisterType
  let li := root (.riscv .li) [] [t]
  rewriteRoot li do
    let ty ← createType (RegisterType.mk .int none)
    let c ← createOp (.riscv .li) [] [ty] li.properties
    replace [c.get 0]

theorem copyLi_valid : Puddle.CTree.Pattern.Valid copyLi.lower := by
  refine copyLi.rule.valid ?_
  prepare_scoped
  simp only [puddle_match]
  guard_ctree_goal
  simp [puddle, Data.RISCV.li]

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

theorem copyAdd_valid : Puddle.CTree.Pattern.Valid copyAdd.lower := by
  refine copyAdd.rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  guard_ctree_goal
  rintro t _ _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  simp [puddle, Data.RISCV.addi, RISCVImmediateProperties.immField]

-- Both results should be ordinary array projections in the symbolic goal.
open Veir.Puddle.Frontend in
def copyPair := pattern do
  let t ← typeOf RegisterType
  let x ← value t
  let user := root (.test .test) [x] [t, t]
  rewriteRoot user do
    let ys ← createOp (.test .test) [x] [t, t] user.properties
    replace [ys.get 0, ys.get 1]

example : Puddle.CTree.Pattern.Valid copyPair.lower := by
  refine copyPair.rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  guard_ctree_goal
  run_tac
    if ((← Lean.Elab.Tactic.getMainTarget).find? (·.isConstOf ``HAdd.hAdd)).isSome then
      throwError "expected concrete result indices"
  simp [puddle]

-- Resolve a native computation that returns both a type and a property.
example : Puddle.CTree.Pattern.Valid (ScopedProgramTest.rebuild false).lower := by
  refine Scoped.Pattern.valid _ ?_
  prepare_scoped
  simp only [puddle_match]
  guard_ctree_goal
  simp [puddle]

def execute : Option Unit := do
  let (ctx, mod, _) ← (Input.parseSourceString ScopedProgramTest.sample.toUTF8).toOption
  let x := mod.body! ctx.raw
  let some (after, some (ops, vs)) := copyLi.lower.interpret ctx x | none
  guard (ops.size = 1 && vs.size == 1)
  guard ((ops[0]!.getProperties! after.raw (OpCode.riscv .li)).value = 5000#64)
  guard (vs[0]!.getType! after.raw = TypeAttr.of RegisterType (.mk .int none))
  let a := (((x.next! ctx.raw).next! ctx.raw).next! ctx.raw).next! ctx.raw
  let some (after, some (ops, vs)) := copyAdd.lower.interpret ctx a | none
  guard (ops.size = 2 && vs == #[(ops[1]!.getResult 0 : ValuePtr)])
  guard (ops[0]!.getOpType! after.raw = .riscv .add)
  guard ((ops[1]!.getProperties! after.raw (OpCode.riscv .addi)).value = 0#64)

#guard execute.isSome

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
