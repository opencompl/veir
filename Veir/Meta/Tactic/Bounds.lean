module

public import Veir.Rewriter.InsertPoint
public import Lean.Elab.Tactic

public section
namespace Veir

open Lean Meta Elab Tactic

private meta def pointerView (type : Expr) : Option (Expr × Expr × Expr × Name) := do
  let name ← type.getAppFn.constName?
  let args := type.getAppArgs
  guard (args.size ≥ 2)
  let pointer := args[args.size - 2]!
  let context := args.back!
  if name == ``GenericPtr.InBounds then return (pointer, context, pointer, .anonymous)
  let (constructor, equivalence) ← match name with
    | ``OperationPtr.InBounds => some (``GenericPtr.operation, ``GenericPtr.iff_operation)
    | ``ValuePtr.InBounds => some (``GenericPtr.value, ``GenericPtr.iff_value)
    | ``OpResultPtr.InBounds => some (``GenericPtr.opResult, ``GenericPtr.iff_result)
    | ``OpOperandPtr.InBounds => some (``GenericPtr.opOperand, ``GenericPtr.iff_opOperand)
    | ``BlockPtr.InBounds => some (``GenericPtr.block, ``GenericPtr.iff_block)
    | ``RegionPtr.InBounds => some (``GenericPtr.region, ``GenericPtr.iff_region)
    | ``BlockArgumentPtr.InBounds => some (``GenericPtr.blockArgument, ``GenericPtr.iff_blockArgument)
    | _ => none
  return (pointer, context, mkApp (mkConst constructor) pointer, equivalence)

private meta def unwrapAutoParam (type : Expr) : Expr :=
  if type.isAppOf ``autoParam then type.getAppArgs[0]! else type

/-- Search only the supplied erased transport certificates, not the representation of `InBounds`. -/
private meta partial def certificate (target : Expr) (depth : Nat := 0)
    (visited : Array Expr := #[]) : MetaM (Option Expr) := do
  if depth > 64 || visited.contains target then return none
  let target := unwrapAutoParam target
  let locals := (← getLCtx).decls.toArray.filterMap id
  for localDecl in locals.reverse do
    let localType := unwrapAutoParam localDecl.type
    if localType.getAppFn == target.getAppFn then
      if ← withReducible <| isDefEq localType target then return some localDecl.toExpr
  if target.isAppOf ``InsertPoint.InBounds then
    let args := target.getAppArgs
    let context := args.back!
    for localDecl in locals.reverse do
      let .forallE _ domain body _ := unwrapAutoParam localDecl.type | continue
      if !domain.isConstOf ``GenericPtr then continue
      let .forallE _ oldType newType _ := body | continue
      if !oldType.isAppOf ``GenericPtr.InBounds || !newType.isAppOf ``GenericPtr.InBounds then continue
      let oldContext := oldType.getAppArgs.back!
      let newContext := newType.getAppArgs.back!
      if oldContext == newContext then continue
      if !(← withReducible <| isDefEq newContext context) then continue
      let oldTarget := mkAppN target.getAppFn (args.set! (args.size - 1) oldContext)
      let some proof ← certificate oldTarget (depth + 1) (visited.push target) | continue
      let transport ← mkConstWithFreshMVarLevels ``InsertPoint.inBounds_mono
      return some (mkAppN transport #[args[0]!, args[1]!, oldContext, context,
        localDecl.toExpr, args[args.size - 2]!, proof])
    return none
  let some (pointer, context, generic, equivalence) := pointerView target | return none
  for localDecl in locals.reverse do
    let localType := unwrapAutoParam localDecl.type
    let .forallE _ domain _ _ := localType | continue
    if !domain.isConstOf ``GenericPtr then continue
    let applied := mkApp localDecl.toExpr generic
    let appliedType ← inferType applied
    let mut alternatives : Array (Expr × Expr × Expr) := #[]
    match appliedType with
    | .forallE _ oldType newType _ =>
      alternatives := #[(oldType, newType, applied)]
    | _ =>
      if appliedType.isAppOfArity ``Iff 2 then
        let args := appliedType.getAppArgs
        alternatives := #[(args[0]!, args[1]!, ← mkAppM ``Iff.mp #[applied]),
                          (args[1]!, args[0]!, ← mkAppM ``Iff.mpr #[applied])]
    for (oldType, newType, transport) in alternatives do
      if !oldType.isAppOf ``GenericPtr.InBounds || !newType.isAppOf ``GenericPtr.InBounds then continue
      let oldContext := oldType.getAppArgs.back!
      let newContext := newType.getAppArgs.back!
      if oldContext == newContext then continue
      if !(← withReducible <| isDefEq newContext context) then continue
      let args := target.getAppArgs
      let oldTarget := mkAppN target.getAppFn (args.set! (args.size - 1) oldContext)
      let some proof ← certificate oldTarget (depth + 1) (visited.push target) | continue
      if equivalence.isAnonymous then return some (mkApp transport proof)
      let equivalenceFn ← mkConstWithFreshMVarLevels equivalence
      let oldIff := mkAppN equivalenceFn #[args[0]!, args[1]!, oldContext, pointer]
      let oldProof ← mkAppM ``Iff.mpr #[oldIff, proof]
      let newProof := mkApp transport oldProof
      let newIff := mkAppN equivalenceFn #[args[0]!, args[1]!, context, pointer]
      return some (← mkAppM ``Iff.mp #[newIff, newProof])
  return none

/-- Discharge bounds by transporting local certificates; never decide allocation at runtime. -/
syntax "bounds" : tactic

elab_rules : tactic
| `(tactic| bounds) => do
  let goal ← getMainGoal
  let proof? ← goal.withContext <| certificate (← goal.getType)
  if let some proof := proof? then
    goal.assign proof
    replaceMainGoal []
  else
    evalTactic (← `(tactic| try simp only [InsertPoint.inBounds_before,
      InsertPoint.inBounds_atEnd, Array.forall_mem_push,
      Array.forall_mem_singleton, Array.forall_mem_empty, List.mem_toArray,
      List.forall_mem_cons, List.forall_mem_nil]))
    evalTactic (← `(tactic| repeat' apply And.intro))
    let goals ← getGoals
    for subgoal in goals do
      setGoals [subgoal]
      let proof? ← subgoal.withContext <| certificate (← subgoal.getType)
      if let some proof := proof? then
        subgoal.assign proof
        replaceMainGoal []
      else
        evalTactic (← `(tactic| grind (splits := 0) (ematch := 10)))
    setGoals []

end Veir
