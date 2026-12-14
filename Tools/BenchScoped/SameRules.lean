import UnitTest.ScopedPuddleIR

open Veir Veir.Puddle Veir.Puddle.Scoped Veir.Puddle.Scoped.IR ScopedPuddleIRTest
set_option Elab.async false
set_option linter.unusedSimpArgs false

attribute [local puddle] OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp'
  Puddle.CTree.CanInterpretTo Riscv.interpretOp' Riscv.interpretOpCTree RuntimeValue.isRefinedBy

macro "ordinaryProof" : tactic => `(tactic| (
  simp only [Root.forward, Root.replace, Root.rewrite, Root.lower, addZero, matchZero,
    packPattern, packInputs, matchLbu, packh, highPattern, highInputs, highCreate,
    Args.letIn, Args.lower, Args.producer, Ref.eval, Layout.matchType, Layout.matchTypes,
    Layout.results, Layout.emit, Layout.decl, Layout.types, Op.types, select, flatten,
    CreateOne.program, Create.decls, Create.typeDecls, Create.lower, Create.letIn, Create.one,
    List.map_cons, List.map_nil]
  simpPuddleValid
  simp only [exactType, decide_eq_true_eq, forall_eq]
  simp [puddle, reg, Op.accepts, Data.RISCV.add, Data.RISCV.li,
    forall_riscvLoadCTree_canInterpretTo_ok, RISCVImmediateProperties.immField]
  all_goals veir_bv_decide))

#time theorem exact_add : Puddle.CTree.Pattern.Valid addZero.forward := by ordinaryProof
#time theorem exact_pack : Puddle.CTree.Pattern.Valid packPattern := by ordinaryProof
#time theorem exact_high : Puddle.CTree.Pattern.Valid highPattern := by ordinaryProof
