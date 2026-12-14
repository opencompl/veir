module

public meta import Lean
public import Veir.Dialects.Builtin.InterpreterLemmas
public import Veir.PatternRewriter.Puddle.CTreeValidity
public import Veir.PatternRewriter.Puddle.Simp

/-!
# The `puddle` simp set

The `puddle` simp set contains simplifications of terms created by the Puddle matchers,
CTree-based interpreters, and simulation relations that typically arise in puddle pattern proofs.
-/

namespace Veir

open _root_.CTree

public section

/- Simplifications of `forall` quantifiers introduced by matchers. -/
attribute [puddle] TypeAttr.forall_of_eq_imp_iff IntegerType.forall_bitwidth_eq_implies_iff
/- Simplifications of `Sim` relations. -/
attribute [puddle] Sim.bind_monadLift_left_iff Sim.monadLift_right_iff
  CTree.Sim.pure_bind_choose_iff

end

end Veir

namespace Veir.Puddle.CTree

public section

open Lean Elab Tactic in
/--
Enforce no `SemanticAssignment` or `SemanticBinding` terms are in the proof state.
This is a debugging tactic to ensure that the Puddle normalization tactic is simplifying
what it should.
-/
elab "checkPuddleSimpTactic" : tactic => do
  for goal in ← getGoals do
    goal.withContext do
      let check (e : Expr) : MetaM Unit := do
        let e ← instantiateMVars e
        if (e.find? fun
          | .const name _ =>
            (``SemanticAssignment).isPrefixOf name || (``SemanticBinding).isPrefixOf name
          | _ => false).isSome then
          throwError "Puddle normalization left a semantic assignment in the proof state"
      check (← goal.getType)
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          check decl.type
          if let some value := decl.value? then check value

open Lean Elab Tactic in
/-- Discharge the structural CTree validity obligations, leaving semantic preservation. -/
elab "simpPuddleValid" : tactic => withMainContext do
  unless (← getMainTarget).isAppOf ``Pattern.Valid do
    throwError "expected a CTree pattern validity goal"
  evalTactic (← `(tactic| (
    /- The pattern may already be normalized, e.g. by `cbv`. -/
    try unfoldPuddleBuilder
    constructor
    · conv => arg 1; cbv
      /- Eliminate empty-list quantifiers before unfolding opcode metadata. -/
      simp only [Pattern.Supported, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true]
      simp [get_effects, is_terminator]
    · cbv
    · open scoped Veir.Puddle.PuddleCbv in cbv
    /- Normalize semantic plumbing while keeping operation denotations opaque. -/
    simp only [Pattern.PreservesSemantics, MatchProg.Models,
      Veir.Puddle.MatchProg.bindingDecls, List.partition_eq_filter_filter,
      MatchProg.ModelsDecls, MatchDecl.Models, MatchProg.rootSemantics,
      CreateProg.semantics, CreateProg.semanticsDecls, CreateDecl.semantics,
      SemanticAssignment.getValues, SemanticAssignment.getTypes,
      SemanticAssignment.getValueTypes, SemanticAssignment.getValueType,
      SemanticAssignment.getValue, SemanticAssignment.getType, SemanticAssignment.getProperty,
      SemanticAssignment.bindValues, SemanticAssignment.bindValue, SemanticAssignment.bindType,
      SemanticAssignment.bindProperty, SemanticAssignment.bind, SemanticAssignment.empty,
      SemanticAssignment.ForallValues, SemanticAssignment.ExistsValues,
      MetadataTuple.resolveSemantic, MetadataTuple.Shape.resolveSemantic,
      MetadataTuple.Atom.resolveSemantic, MetadataTuple.bindSemantic,
      MetadataTuple.Shape.bindSemantic, MetadataTuple.Atom.bindSemantic,
      IsMetadataTuple.shape_unit, IsMetadataTuple.shape_type, IsMetadataTuple.shape_property,
      IsMetadataTuple.shape_type_cons, IsMetadataTuple.shape_property_cons,
      List.filter_cons_of_pos, List.filter_cons_of_neg, List.filter_nil, Function.comp_apply,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.append_nil,
      Array.toList_map, Array.toList_range, List.range_succ, List.range_zero,
      List.map_cons, List.map_nil,
      /- Evaluate concrete builder loops before resolving their allocated handles. -/
      Array.mapM, ↓Array.mapM.map, bind, pure,
      List.size_toArray, List.length_cons, List.length_nil,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
      Array.toList_push, Array.emptyWithCapacity, Array.size_map, Array.size_range,
      /- Resolve builders that replace one handle of a concrete handle array. -/
      Array.toList_set!, Array.toList_setIfInBounds, List.set_cons_zero, List.set_cons_succ, List.set_nil,
      getElem!_pos, Array.getElem_map, Array.getElem_range,
      List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.bind_fun_some, Nat.add_zero, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT,
      IsTypeAttr.cast?_eq_some_iff, Option.map_eq_some_iff, Option.getD_eq_iff,
      Bool.not_true, Bool.not_false, Bool.not_eq_true, Bool.not_eq_true', Bool.false_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_false, or_false,
      not_false_eq_true, not_true_eq_false, ne_eq, Handle.mk.injEq, reduceCtorEq,
      ↓reduceIte, ↓reduceDIte, forall_const,
      and_true, and_imp, not_imp, Classical.not_forall, not_exists, not_and, exists_and_left,
      forall_exists_index, forall_apply_eq_imp_iff]
    checkPuddleSimpTactic)))

end

/-! ## Case splits for goals at symbolic widths -/

open Lean Elab Tactic in
/-- Clear the hypotheses that each matched operation is verified (`IsFromVerifiedOp`), for proofs that do not use them: `simp` would otherwise try to normalize the contexts they quantify over. -/
elab "clearVerified" : tactic => do
  let goals ← getGoals
  setGoals (← goals.mapM fun goal => goal.withContext do
    let mut goal := goal
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if (← instantiateMVars decl.type).isAppOf ``Veir.IsFromVerifiedOp then
        goal ← goal.tryClear decl.fvarId
    return goal)

open Lean Meta in
/-- Case-split, recursively in every resulting goal, each local runtime value `v` that has a
hypothesis `v.Conforms _`. These are the matched input values; the results of matched
operations are then fixed by their interpretation equations. -/
meta partial def casesConformingValues (goal : MVarId) : MetaM (List MVarId) :=
  goal.withContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let type ← instantiateMVars decl.type
      unless type.isAppOfArity ``RuntimeValue.Conforms 2 do continue
      let .fvar value := type.appFn!.appArg! | continue
      let subgoals ← goal.cases value
      return (← subgoals.toList.mapM fun subgoal => casesConformingValues subgoal.mvarId).flatten
    return [goal]

open Lean Elab Tactic in
/-- Case-split every matched input value of a normalized Puddle validity goal. -/
elab "casesConformingValues" : tactic => do
  let goals ← getGoals
  setGoals (← goals.flatMapM fun goal => casesConformingValues goal)

/-- A width guard `W ≤ w` of an extension is false for a matched width `w < W`. -/
public theorem le_eq_false_of_lt {w W : Nat} (h : w < W) : (W ≤ w) = False := by
  simp only [eq_iff_iff, iff_false, Nat.not_le]
  exact h

/-- A guard `a < b` is false when `b ≤ a`, e.g. after the other branch of a split guard. -/
public theorem lt_eq_false_of_le {a b : Nat} (h : b ≤ a) : (a < b) = False := by
  simp only [eq_iff_iff, iff_false, Nat.not_lt]
  exact h

open Lean Meta in
/-- Case-split, recursively, each local integer type into its width and signedness, so that the
widths of matched values are variables that width equalities can substitute. -/
meta partial def casesIntegerTypes (goal : MVarId) : MetaM (List MVarId) :=
  goal.withContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      unless (← instantiateMVars decl.type).isConstOf ``IntegerType do continue
      let subgoals ← goal.cases decl.fvarId
      return (← subgoals.toList.mapM fun subgoal => casesIntegerTypes subgoal.mvarId).flatten
    return [goal]

open Lean Elab Tactic in
/-- Case-split every local integer type of a normalized Puddle validity goal. -/
elab "casesIntegerTypes" : tactic => do
  let goals ← getGoals
  setGoals (← goals.flatMapM fun goal => casesIntegerTypes goal)

open Lean Meta in
/-- Case-split, recursively, each local existential and conjunction, e.g. the choice of high bits
by which a matched `g_anyext` produced its result, or a width equation of a type check. -/
meta partial def casesExistsAnd (goal : MVarId) : MetaM (List MVarId) :=
  goal.withContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let type ← instantiateMVars decl.type
      unless type.isAppOfArity ``Exists 2 || type.isAppOfArity ``And 2 do continue
      let subgoals ← goal.cases decl.fvarId
      return (← subgoals.toList.mapM fun subgoal => casesExistsAnd subgoal.mvarId).flatten
    return [goal]

open Lean Elab Tactic in
/-- Case-split every local existential and conjunction. -/
elab "casesExistsAnd" : tactic => do
  let goals ← getGoals
  setGoals (← goals.flatMapM fun goal => casesExistsAnd goal)

open Lean Meta in
/-- Whether `c` compares two natural numbers. -/
meta def isNatGuard (c : Expr) : Bool :=
  !c.hasLooseBVars &&
    ((c.isAppOfArity ``Eq 3 && (c.getArg! 0).isConstOf ``Nat) ||
      (c.isAppOfArity ``LT.lt 4 && (c.getArg! 0).isConstOf ``Nat) ||
      (c.isAppOfArity ``LE.le 4 && (c.getArg! 0).isConstOf ``Nat) ||
      /- A boolean check of an interpreter, e.g. whether a division has undefined behavior. -/
      (c.isAppOfArity ``Eq 3 && (c.getArg! 0).isConstOf ``Bool &&
        (c.getArg! 2).isConstOf ``Bool.true))

open Lean Elab Tactic in
/-- Case-split on the condition of the first `if` of the goal that compares two natural numbers,
such as an interpreter's check that two operand widths agree, or that is a boolean check, such as
whether a division has undefined behavior. -/
elab "splitGuards" : tactic => withMainContext do
  let isGuarded (e : Expr) : Bool :=
    (e.isAppOfArity ``dite 5 || e.isAppOfArity ``ite 5) && isNatGuard (e.getArg! 1)
  /- Look in the goal first, then in the hypotheses, which describe the results of matched
  operations. -/
  let mut found := (← instantiateMVars (← getMainTarget)).find? isGuarded
  if found.isNone then
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if let some ite := (← instantiateMVars decl.type).find? isGuarded then
        found := some ite
        break
  let some ite := found | throwError "splitGuards: no width guard"
  let condition ← Term.exprToSyntax (ite.getArg! 1)
  evalTactic (← `(tactic| by_cases _guard : $condition))

open Lean Meta in
/-- Case-split, recursively, each local type `t : TypeAttr` whose attribute `t.val` an
interpreter matches on, into the constructors of `Attribute`. -/
meta partial def casesResultTypes (goal : MVarId) : MetaM (List MVarId) :=
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some val := target.find? fun e =>
        e.isAppOfArity ``Subtype.val 3 && (e.getArg! 2).isFVar
      | return [goal]
    let fvarId := (val.getArg! 2).fvarId!
    unless (← instantiateMVars (← fvarId.getType)).isConstOf ``TypeAttr do return [goal]
    let subgoals ← goal.cases fvarId
    let mut goals := []
    for subgoal in subgoals do
      let some (Expr.fvar attr) := (subgoal.fields[0]? : Option Expr)
        | goals := goals ++ [subgoal.mvarId]; continue
      for attrGoal in ← subgoal.mvarId.cases attr do
        goals := goals ++ (← casesResultTypes attrGoal.mvarId)
    return goals

open Lean Elab Tactic in
/-- Case-split the attribute of every local type that an interpreter matches on. -/
elab "casesResultTypes" : tactic => do
  let goals ← getGoals
  setGoals (← goals.flatMapM fun goal => casesResultTypes goal)

end Veir.Puddle.CTree
