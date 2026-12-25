module

public meta import Veir.Meta.Tactic.PBVDecide.Config
public meta import Veir.Meta.Tactic.PBVDecide.Basic

open Lean Meta Std

namespace Veir.Meta.Tactic.PBVDecide

meta def Expr.isNat (e : Expr) : Bool := e.isConstOf ``Nat

public meta def getBitvecType? (e : Expr) : Option Expr :=
  match_expr e with
  | BitVec w => some w
  | _ => none

meta def getIdOrPush (width : Expr) : ReifyM Nat := do
  if let some id := (← get).env.idxOf? width then
    return id
  else
    modifyGet fun s => (s.env.size, { s with env := s.env.push width })

/--
Reify a `Nat` width: literals, `+`, `-` and `%` become the corresponding `WidthTm`
constructors, anything else (including a width variable) becomes an atom.
-/
public meta partial def WidthTm.reify (e : Expr) : ReifyM WidthTm := do
  if let some val := e.rawNatLit? <|> e.nat? then
    return .lit val
  match_expr e with
  | HAdd.hAdd ty _ _ _ ae be =>
    if Expr.isNat ty then
      return .bin (← WidthTm.reify ae) .add (← WidthTm.reify be)
  | HSub.hSub ty _ _ _ ae be =>
    if Expr.isNat ty then
      return .bin (← WidthTm.reify ae) .sub (← WidthTm.reify be)
  | HMod.hMod ty _ _ _ ae be =>
    if Expr.isNat ty then
      return .bin (← WidthTm.reify ae) .mod (← WidthTm.reify be)
  | _ => pure ()
  return .atom (← getIdOrPush e)

/--
Match a width relation over `Nat`, returning its `RelOp` together with the
`Expr`s on either side. `>` and `≥` are normalized into `lt` and `le` by
swapping the two sides. Returns `none` for anything else, including the same
relations at a type other than `Nat`.
-/
meta def matchWidthRel (e : Expr) :
    Option (RelOp × Expr × Expr) :=
  match_expr e with
  | LT.lt ty _inst ea eb => if Expr.isNat ty then some (.lt, ea, eb) else none
  | LE.le ty _inst ea eb => if Expr.isNat ty then some (.le, ea, eb) else none
  | GT.gt ty _inst ea eb => if Expr.isNat ty then some (.lt, eb, ea) else none
  | GE.ge ty _inst ea eb => if Expr.isNat ty then some (.le, eb, ea) else none
  | Eq ty ea eb          => if Expr.isNat ty then some (.eq, ea, eb) else none
  | _ => none

/--
Reify a proposition on widths: a relation between widths, or a conjunction of
them. Returns `none` for anything else.
-/
public meta partial def WidthProp.reify (e : Expr) : ReifyM (Option WidthProp) := do
  if let some (op, ea, eb) := matchWidthRel e then
    let wa ← WidthTm.reify ea
    let wb ← WidthTm.reify eb
    return some (.rel wa op wb)
  else
    match_expr e with
    | And ea eb => do
      let some pa ← WidthProp.reify ea | return none
      let some pb ← WidthProp.reify eb | return none
      return some (.and pa pb)
    | _ => return none

/-- Insert a `WidthProp`, checking that the type of `expr` matches the `WidthProp`. -/
meta def pushProp (prop : WidthProp) (expr : Expr) : ReifyM Unit := do
  let propExpr ← prop.toExprM
  unless ← isDefEq (← inferType expr) propExpr
    do throwError m!"Cannot insert prop {propExpr}: it doesn't match the type of the corresponding fvar: {← inferType expr}"
  modify fun s => { s with props := s.props.insert prop expr }

/--
Traverse the local context and try to reify `Prop`s on width terms.
-/
meta def reifyPreconditions (visitedFvars : HashMap FVarId LocalDecl) : ReifyM Unit := do
  (← getLCtx).forM fun ldecl => do
    unless visitedFvars.contains ldecl.fvarId do
      if let some prop ← WidthProp.reify (ldecl.type) then
        pushProp prop ldecl.toExpr

/--
Visit `e` without recursing into it. Returns the expressions the caller should visit
in place of the subterms of `e`, or `none`. If `e` is a `Nat`, reify it into a
`WidthTm` and record it in `natTms`. Return the `Expr`s of the atoms it is built
from, unless it is itself an atom. If `e` is of `BitVec w` type, create a `WidthTm`
for the width `w`. If it is also an FVar then it is a variable, and hence has to
be added to the set of FVars to be reverted. A let-bound FVar is not a variable:
its value is returned instead, for the caller to visit. -/
meta def visitExprNonrec (e : Expr) : ReifyM (Option (List Expr)) := do
  let type ← inferType e
  if Expr.isNat type then
    -- `Nat` exprs possibly built from widths without being the `w` in `BitVec w`
    let natTm ← WidthTm.reify e
    if !(← get).widthTms.contains natTm then
      modify fun s => { s with natTms := s.natTms.insert natTm }
    let env := (← get).env
    match natTm with
    | .atom _ => return none
    | _ => return some <| natTm.atoms.toList.filterMap (env[·]?)
  else if let some wExpr := getBitvecType? type then
    let widthTm ← WidthTm.reify wExpr
    modify fun s => { s with widthTms := s.widthTms.insert widthTm }
    if let some fvarId := e.fvarId? then
      if let some value ← fvarId.getValue? then
        return [value]
      else
        modify fun s => { s with bvs := s.bvs.insert fvarId widthTm }
  return none

/--
Visit an expression, collecting all widths and all bitvectors `FVars` that
correspond to individual bitvector variables.
-/
meta partial def visitExprRec (e : Expr) : ReifyM Unit := do
  if let some es ← visitExprNonrec e then
    for e' in es do
      visitExprRec e'
  else if e.isApp then
    let (f, args) := (e.getAppFn, e.getAppArgs)
    args.forM fun arg =>
      visitExprRec arg
    visitExprRec f
  else if let some (α, β) := e.arrow? then
    visitExprRec α
    visitExprRec β

/--
Collect the local declarations to revert into the goal: those that depend on the
collected `BitVec` variables, and those mentioning a `BitVec` whose width shares a
width variable or atom with the widths collected so far. The `BitVec`s and widths
they mention are collected too. Repeat until no new variables or widths are found.
-/
meta partial def getBvLocalDecls (visited : HashMap FVarId LocalDecl := {}) : ReifyM (HashMap FVarId LocalDecl) := do
  let oldState := (← get)
  let visited ← (← getLCtx).foldlM
    (init := visited) fun visited ldecl => do
      if ldecl.isImplementationDetail || visited.contains ldecl.fvarId then
        return visited
      if ← (← get).dependsOnBvs ldecl then
        trace[pbv_decide] m!"reverting {ldecl.toExpr}: it depends on a `BitVec` variable"
        visitExprRec ldecl.type
        return visited.insert ldecl.fvarId ldecl
      else
        -- Run reification on the local decl to extract width terms
        let (_, reified) ← (visitExprRec (ldecl.type)).run { (← get) with widthTms := {} }
        let newAtoms := reified.widthTms.atoms
        let oldAtoms := (← get).widthTms.atoms
        -- Only if the term contains widths variables which also exist in the main goal
        -- then it should be reverted into the goal and translated
        let shared := newAtoms.inter oldAtoms
        if shared.size > 0 then
          trace[pbv_decide] m!"reverting {ldecl.toExpr}: it mentions a `BitVec` whose width \
            shares {shared.toList.map (fun id => reified.env[id]?)} with the goal"
          modify fun s => { reified with widthTms := s.widthTms.union reified.widthTms }
          return visited.insert ldecl.fvarId ldecl
        else
          return visited
  if oldState.bvs.size != (← get).bvs.size || oldState.widthTms.size != (← get).widthTms.size then
    return ← getBvLocalDecls visited
  return visited

/--
Reify the goal: collect the widths of the `BitVec`s in the goal and in the
hypotheses that depend on them, and the props on widths in the local context.
Returns the local declarations to revert into the goal.
-/
public meta def reifyWidths (g : MVarId) : ReifyM (HashMap FVarId LocalDecl) := g.withContext do
  -- Find `BitVec`s and reify their widths
  visitExprRec (← g.getType)
  -- Find `BitVec`s in the hypotheses that will be reverted along with them
  let ldecls ← getBvLocalDecls
  -- Traverse the context to find props on widths (preconditions)
  reifyPreconditions ldecls
  -- Drop the `natTms` that are already in `widthTms`
  let s ← modifyGet fun s =>
    let s' := { s with natTms := s.natTms.filter (!s.widthTms.contains ·) };
    (s', s')
  trace[pbv_decide] m!"reified widths: {← s.widthTms.toList.mapM (·.toExprM)}\n\
    opaque width atoms: {s.env.toList.filter (!·.isFVar)}\n\
    `BitVec` variables: {s.bvs.keys.map mkFVar}\n\
    preconditions: {← s.props.toList.mapM (·.1.toExprM)}\n\
    non-width `Nat` terms: {← s.natTms.toList.mapM (·.toExprM)}\n\
    reverted hypotheses: {ldecls.keys.map mkFVar}"
  return ldecls

end Veir.Meta.Tactic.PBVDecide
