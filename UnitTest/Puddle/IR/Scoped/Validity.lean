import Veir.PatternRewriter.Puddle.Tactic.Prepare
import Veir.PatternRewriter.Puddle.CTreeValidityTactics
import Veir.Passes.RISCVCombines.Simp
import Veir.Dialects.RISCV.InterpreterLemmas
import Veir.Meta.Tactic.BVDecide
import UnitTest.Puddle.IR.Scoped.Examples

open Veir Veir.Puddle Veir.Puddle.Scoped

namespace ScopedProgramTest

attribute [local puddle, local puddle_match] MatchProg.letIn BuildProg.letIn

attribute [local puddle] OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp'
  Puddle.CTree.CanInterpretTo Riscv.interpretOp' Riscv.interpretOpCTree RuntimeValue.isRefinedBy

-- Callers only need the immediate's predicate and the value of the matched result.
theorem matchLi_facts {test : PropertyMatcher (OpCode.riscv .li)}
    {c : Shape.value.V} {p : RISCVImmediateProperties}
    (h : (matchLi test).AcceptedWith c p) :
    test p = true ∧ c.1 = .reg ⟨p.value⟩ := by
  prepare_scoped at h
  simp [puddle_match, puddle, Data.RISCV.li]
  exact fun _ _ hp _ => hp

attribute [local irreducible] matchLi

theorem foldAdd_valid (commuted : Bool) : Puddle.CTree.Pattern.Valid (foldAdd commuted).lower := by
  refine Scoped.Pattern.valid _ ?_
  -- Fix the operand order so proof preparation can project the public result.
  cases commuted <;> (
    prepare_scoped
    simp only [puddle_match, RuntimeValue.Conforms.registerType]
    rintro c p h t _ _ ⟨x, rfl⟩ root _ _ mem
    obtain ⟨hp, eq⟩ := matchLi_facts h
    revert hp
    simp [puddle, fits, eq, RISCVImmediateProperties.immField]
    veir_bv_decide)

theorem inspectUser_valid : Puddle.CTree.Pattern.Valid (inspectUser false).lower := by
  refine Scoped.Pattern.valid _ ?_
  simp [Scoped.Pattern.Preserves, inspectUser, puddle]

-- A disconnected producer cannot supply a value to the replacement.
#guard !(connected (matchLi fits).graph
  { code := .test .test, operands := [], resultTypes := [] })

theorem rebuild_valid : Puddle.CTree.Pattern.Valid (rebuild false).lower := by
  refine Scoped.Pattern.valid _ ?_
  simp [Scoped.Pattern.Preserves, rebuild, puddle]

-- A single discovered result is sufficient to reach a multi-result producer.
example : viaFlag.Connected := by
  unfold Scoped.Pattern.Connected
  decide +kernel

end ScopedProgramTest
