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

/- Patterns parameterized by symbolic choices (for example, the operand orientation of a
commutative node) select their operand handles with `if`. These distribute the lookup over the
choice, so semantic normalization proceeds without splitting on it. -/
theorem SemanticAssignment.getValue_ite (assignment : SemanticAssignment) (c : Prop) [Decidable c]
    (h₁ h₂ : Handle OpCode .value) :
    assignment.getValue (if c then h₁ else h₂) =
      if c then assignment.getValue h₁ else assignment.getValue h₂ := by
  split <;> rfl

theorem SemanticAssignment.getValueType_ite (assignment : SemanticAssignment) (c : Prop)
    [Decidable c] (h₁ h₂ : Handle OpCode .value) :
    assignment.getValueType (if c then h₁ else h₂) =
      if c then assignment.getValueType h₁ else assignment.getValueType h₂ := by
  split <;> rfl

theorem ite_some_some {α : Type _} (c : Prop) [Decidable c] (x y : α) :
    (if c then some x else some y) = some (if c then x else y) := by
  split <;> rfl

/--
Discharge the structural CTree validity obligations, leaving semantic preservation.

`simpPuddleValid (split := [x, y])` runs `cases` on the listed variables when
checking structural well-formedness. Semantic preservation keeps the choices
symbolic. By default no variables are split. `simpPuddleValid (split := *)` splits
every `Bool` variable in the context.
-/
syntax "simpPuddleValid" (" (" &"split" " := " "[" ident,* "]" ")")? : tactic
/-- `simpPuddleValid (split := *)` splits every `Bool` variable in the context. -/
syntax "simpPuddleValid" " (" &"split" " := " "*" ")" : tactic

open Lean Elab Tactic in
meta def simpPuddleValidCore (splitChoices : TSyntax `tactic) : TacticM Unit := withMainContext do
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
    · /- When checking for structural validity,
         split the listed variables and prove each case. -/
      $splitChoices <;> open scoped Veir.Puddle.PuddleCbv in cbv
    /- Normalize semantic plumbing while keeping operation denotations opaque. -/
    simp only [↓SemanticAssignment.getValue_ite, ↓SemanticAssignment.getValueType_ite,
      ite_some_some, ite_self,
      Pattern.PreservesSemantics, MatchProg.Models,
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
      forall_exists_index, forall_apply_eq_imp_iff,
      /- Look up both branches of a conditional handle and keep the choice inside `some`. -/
      ↓apply_ite (SemanticAssignment.getValue _), ↓apply_ite (SemanticAssignment.getValueType _),
      ↓apply_ite (SemanticAssignment.getType _), ↓apply_ite (SemanticAssignment.getProperty _),
      ← apply_ite some, ite_self]
    checkPuddleSimpTactic)))

open Lean Elab Tactic in
elab_rules : tactic
| `(tactic| simpPuddleValid $[(split := [$choices:ident,*])]?) => do
  /- Create the tactic to split the listed variables. -/
  let mut splitChoices ← `(tactic| skip)
  if let some choices := choices then
    for choice in choices.getElems do
      splitChoices ← `(tactic| $splitChoices <;> cases $choice:ident)
  simpPuddleValidCore splitChoices
| `(tactic| simpPuddleValid (split := *)) => withMainContext do
  /- Split every user-visible `Bool` variable in the context. -/
  let mut splitChoices ← `(tactic| skip)
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && !decl.userName.hasMacroScopes &&
        (← instantiateMVars decl.type).isConstOf ``Bool then
      splitChoices ← `(tactic| $splitChoices <;> cases $(mkIdent decl.userName):ident)
  simpPuddleValidCore splitChoices

end

end Veir.Puddle.CTree
