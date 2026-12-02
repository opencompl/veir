module

public import Lean.Elab.Tactic

public section
namespace Veir
open Lean Meta Elab Tactic

/-- Collect already elaborated allocation proofs carried by safe reads. This does
not inspect allocation tables or decide bounds: every collected term is an existing
kernel-checked proof argument. Bound variables and unfinished proofs are skipped. -/
private meta partial def collectReadCertificates (mode : Nat) (expr : Expr) (found : Array Expr) : MetaM (Array Expr) := do
  let expr ← instantiateMVars expr
  if !expr.hasLooseBVars && !expr.hasMVar then
    let type ← inferType expr
    if ← isProp type then
      let isAllocation := type.getAppFn.constName?.any fun name => name.toString.endsWith ".InBounds"
      let isIndex := ((type.isAppOf ``LT.lt || type.isAppOf ``LE.le) &&
        type.getAppArgs[0]?.any (·.isConstOf ``Nat)) || type.isAppOf ``Nat.lt || type.isAppOf ``Nat.le
      let reduced ← if mode == 2 then whnf type else pure type
      let isCondition := match reduced with
        | .forallE _ domain _ _ => domain.getAppFn.constName?.any fun name => name.toString.endsWith ".InBounds"
        | _ => false
      if !expr.isFVar && (if mode == 0 then isAllocation else if mode == 1 then isIndex else isCondition) then
        if !found.contains expr then return found.push expr
      return found
  match expr with
  | .app fn arg =>
    let found ← collectReadCertificates mode fn found
    collectReadCertificates mode arg found
  | .lam _ domain body _ | .forallE _ domain body _ =>
    let found ← collectReadCertificates mode domain found
    collectReadCertificates mode body found
  | .letE _ type value body _ =>
    let found ← collectReadCertificates mode type found
    let found ← collectReadCertificates mode value found
    collectReadCertificates mode body found
  | .mdata _ body | .proj _ _ body => collectReadCertificates mode body found
  | _ => return found

/-- Make the erased input certificates of reads in the goal explicit to proof
search. In particular, dependent record fields can carry a certificate whose proof
was constructed by an earlier constructor goal rather than named in the context. -/
elab "read_bounds" : tactic => withMainContext do
  let goal ← getMainGoal
  let proofs ← collectReadCertificates 0 (← goal.getType) #[]
  let mut goal := goal
  for proof in proofs do
    let (_, next) ← goal.note (← mkFreshUserName `readBound) proof
    goal := next
  replaceMainGoal [goal]

/-- Expose existing erased numerical index/range proofs carried by certified reads.
Like `read_bounds`, this only reifies elaborated, kernel-checked arguments. -/
elab "read_indices" : tactic => withMainContext do
  let goal ← getMainGoal
  let proofs ← collectReadCertificates 1 (← goal.getType) #[]
  let mut goal := goal
  for proof in proofs do
    let (_, next) ← goal.note (← mkFreshUserName `readIndex) proof
    goal := next
  replaceMainGoal [goal]

/-- Reify already checked erased structural conditions, such as parent/count
preconditions quantified over allocation evidence, from reads and mutation equations. -/
elab "read_conditions" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut proofs ← collectReadCertificates 2 (← goal.getType) #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      proofs ← collectReadCertificates 2 decl.type proofs
  let mut goal := goal
  for proof in proofs do
    let (_, next) ← goal.note (← mkFreshUserName `readCondition) proof
    goal := next
  replaceMainGoal [goal]

end Veir
