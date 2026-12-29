module

public meta import Veir.Meta.Tactic.PBVDecide.Config
import Lean.CoreM
import Lean.Meta.Basic


public section

open Lean Meta Std

namespace Veir.Meta.Tactic.PBVDecide

/--
Trace the decisions `pbv_decide` makes, grouped by phase: the reified widths and
preconditions, why each hypothesis is reverted, the blast width, the masks and the
side goals created, side goal discharging and counterexample checking.
-/
initialize registerTraceClass `pbv_decide

/-- Trace the goal after each step of `pbv_decide`. -/
initialize registerTraceClass `pbv_decide.goal

meta def mkNatLT (a b : Expr) : Expr :=
  mkApp2 (mkApp2 (mkConst ``LT.lt [0]) Nat.mkType Nat.mkInstLT) a b

meta inductive BinOp
| add | sub | mod
deriving BEq, Hashable, ToExpr, DecidableEq, Repr

/--
The `Nat` width terms this tactic handles: literals, atoms and binary operations.
-/
meta inductive WidthTm : Type
| lit (val : Nat)
| atom (id : Nat)
| bin (v : WidthTm) (op : BinOp) (w : WidthTm)
deriving BEq, Hashable, ToExpr, DecidableEq, Repr

meta inductive RelOp
| lt | le | eq
deriving BEq, Hashable, ToExpr, DecidableEq, Repr

/-- The propositions relating `WidthTm`s that this tactic handles. -/
meta inductive WidthProp : Type
| rel (v : WidthTm) (op : RelOp) (w : WidthTm)
| and (v w : WidthProp)
deriving BEq, Hashable, ToExpr, DecidableEq, Repr

meta def WidthTm.atoms : WidthTm → Std.HashSet Nat
  | .lit _ => {}
  | .atom id => {id}
  | .bin a _ b => a.atoms.union b.atoms

meta def WidthProp.atoms : WidthProp → Std.HashSet Nat
  | .rel v _ w
  | .and v w => v.atoms.union w.atoms

/-- Find the atoms which need to be bounded for the term to be bounded. -/
meta def WidthTm.boundAtoms (bound : Bool) : WidthTm → Std.HashSet Nat
  | .lit _ => {}
  | .atom id => if bound then {id} else {}
  | .bin a .add b => .union (a.boundAtoms false) (b.boundAtoms false)
  | .bin a .sub b => .union (a.boundAtoms true) (b.boundAtoms false)
  | .bin a .mod b => .union (a.boundAtoms true) (b.boundAtoms false)

meta def WidthProp.boundAtoms : WidthProp → Std.HashSet Nat
  | .rel v _ w => .union (v.boundAtoms true) (w.boundAtoms true)
  | .and v w => v.boundAtoms.union w.boundAtoms

/-- The `Expr`s of the width atoms of a `WidthTm`, indexed by the atom's id. -/
abbrev WidthEnv := Array Expr

/--
The `FVarId` of the atom `id` if it is a width variable, `none` if it is an
opaque atom.
-/
meta def WidthEnv.fvarId? (env : WidthEnv) (id : Nat) : Option FVarId :=
  env[id]? >>= Expr.fvarId?

meta def BinOp.toString : BinOp → String
  | .add => "add"
  | .sub => "sub"
  | .mod => "mod"

meta def BinOp.mkExpr : BinOp → Expr → Expr → Expr
  | .add => mkNatAdd
  | .sub => mkNatSub
  | .mod => mkNatMod

meta def RelOp.toString : RelOp → String
  | .lt => "lt"
  | .le => "le"
  | .eq => "eq"

meta def RelOp.mkExpr : RelOp → Expr → Expr → Expr
  | .lt => mkNatLT
  | .le => mkNatLE
  | .eq => mkNatEq

meta def WidthTm.toExpr (this : WidthTm) (env : WidthEnv) : MetaM Expr :=
  match this with
  | .lit val => return mkNatLit val
  | .atom id => do
    let some e := env[id]? | throwError m!"Trying to get expr of nonexisting atom? {id}"
    return e
  | .bin v op w => return op.mkExpr (← v.toExpr env) (← w.toExpr env)

meta def WidthProp.toExpr (this : WidthProp) (env : WidthEnv) : MetaM Expr :=
  match this with
  | .rel v op w => return op.mkExpr (← v.toExpr env) (← w.toExpr env)
  | .and a b => return mkAnd (← a.toExpr env) (← b.toExpr env)

/--
Generate a `Name` from a `WidthTm`. Width variables keep their user name (`w{id}` if
it is inaccessible), opaque atoms are named `a{id}` after their index.
-/
meta def WidthTm.toName (tm : WidthTm) (env : WidthEnv) : MetaM Name :=
  match tm with
  | .lit val => return Name.mkSimple s!"lit{val}"
  | .atom id => do
    if let some fvarid := env.fvarId? id then
      let name ← fvarid.getUserName
      if name.hasMacroScopes then
        return Name.mkSimple s!"w{id}"
      else return name
    return Name.mkSimple s!"a{id}"
  | .bin v op w => return Name.mkSimple s!"{← v.toName env}_{op.toString}_{← w.toName env}"

meta def WidthProp.toName (tm : WidthProp) (env : WidthEnv) : MetaM Name :=
  match tm with
  | .rel v op w => return Name.mkSimple s!"{← v.toName env}_{op.toString}_{← w.toName env}"
  | .and a b => return Name.mkSimple s!"{← a.toName env}_and_{← b.toName env}"

/--
Compute an upper bound on the widths in this term: an atom is bounded by
`bound` (the bmc bound), a sum by the sum of the bounds of its parts, and a prop by the
maximum of the bounds of its parts.
The maximum over all widths and width props gives the blast width used for the
whole goal.
-/
meta def WidthTm.getUpperBound (tm : WidthTm) (bound : Nat) : Nat :=
  match tm with
  | .lit val => val
  | .atom _ => bound
  | .bin wa .add wb => (wa.getUpperBound bound) + (wb.getUpperBound bound)
  | .bin wa .sub wb => (wa.getUpperBound bound).max (wb.getUpperBound bound)
  | .bin wa .mod wb => (1 + wa.getUpperBound bound).max (wb.getUpperBound bound)

meta def WidthProp.getUpperBound (tm : WidthProp) (bound : Nat) : Nat :=
  match tm with
  | .rel v _ w
  | .and v w => (v.getUpperBound bound).max (w.getUpperBound bound)

/-- The set of width terms found in the goal. -/
abbrev WidthTms := HashSet WidthTm

/-- The width variables and opaque atoms the width terms are built from. -/
meta def WidthTms.atoms (this : WidthTms) : HashSet Nat :=
  this.fold (init := {}) fun acc t => acc.union t.atoms

meta def WidthTms.getUpperBound (this : WidthTms) (bound : Nat) : Nat :=
  this.fold (init := bound) fun acc wTm =>
    acc.max <| wTm.getUpperBound bound

/-- A map from a `WidthProp` to the `Nat` proof it was reified from -/
abbrev WidthProps := HashMap WidthProp Expr

meta def WidthProps.getUpperBound (this : WidthProps) (bound : Nat) : Nat :=
  this.fold (init := bound) fun acc wTm _ =>
    acc.max <| wTm.getUpperBound bound

/-- The `BitVec` variables to eliminate, mapped to the width term of their type. -/
abbrev BitVecFVarsToRevert := HashMap FVarId WidthTm

structure ReifyState where
  /-- The `Expr` of each width atom, indexed by its id. -/
  env : WidthEnv := #[]
  /-- The widths of the `BitVec`s found in the goal. -/
  widthTms : WidthTms := {}
  /-- The `BitVec` variables to eliminate. -/
  bvs : BitVecFVarsToRevert := {}
  /-- The props on widths found in the local context. -/
  props : WidthProps := {}
  /-- The set of non-width Nat `Tm`s found in the goal. -/
  natTms : WidthTms := {}

meta def ReifyState.dependsOnBvs (self : ReifyState) (ldecl : LocalDecl) : MetaM Bool :=
  localDeclDependsOnPred ldecl (fun fvar => self.bvs.contains fvar)

abbrev ReifyM := StateRefT ReifyState MetaM

@[inline] meta def ReifyM.run (x : ReifyM α) (state : ReifyState := {}) : MetaM (α × ReifyState) :=
  StateRefT'.run x state

/-- Monads with a `WidthEnv` in scope, so terms can be turned into `Expr`s without passing it. -/
class MonadWidthEnv (m : Type → Type) where
  getWidthEnv : m WidthEnv

export MonadWidthEnv (getWidthEnv)

meta instance : MonadWidthEnv ReifyM where
  getWidthEnv := return (← get).env

/-- `WidthTm.toExpr` in the `WidthEnv` of the surrounding monad. -/
meta def WidthTm.toExprM [Monad m] [MonadLiftT MetaM m] [MonadWidthEnv m] (this : WidthTm) :
    m Expr := do
  this.toExpr (← getWidthEnv)

/-- `WidthProp.toExpr` in the `WidthEnv` of the surrounding monad. -/
meta def WidthProp.toExprM [Monad m] [MonadLiftT MetaM m] [MonadWidthEnv m] (this : WidthProp) :
    m Expr := do
  this.toExpr (← getWidthEnv)

/-- `WidthTm.toName` in the `WidthEnv` of the surrounding monad. -/
meta def WidthTm.toNameM [Monad m] [MonadLiftT MetaM m] [MonadWidthEnv m] (this : WidthTm) :
    m Name := do
  this.toName (← getWidthEnv)

/-- `WidthProp.toName` in the `WidthEnv` of the surrounding monad. -/
meta def WidthProp.toNameM [Monad m] [MonadLiftT MetaM m] [MonadWidthEnv m] (this : WidthProp) :
    m Name := do
  this.toName (← getWidthEnv)

/-- The mask a width term was translated into, and the hypotheses about it. -/
structure WidthInfo where
  /-- The FVarId of the generated mask. -/
  widthMaskFVar : FVarId
  /-- The FVarId of the pure-BV hypothesis that this width is a mask variable. -/
  widthMaskHypFvar : FVarId
  /-- The hypothesis that the width variable is less than or equal to the blast
      bound. -/
  hypWidthLeBoundNote : Option FVarId := none
deriving Inhabited

abbrev WidthInfos := HashMap WidthTm WidthInfo

/--
The `BitVec` variable that a parametric-width variable was converted into,
together with the hypothesis constraining it.
-/
meta structure BitVecInfo where
  /-- The FVarId corresponding to the new concrete-width variable. -/
  bvVar : FVarId
  /-- The FVarId of the hypothesis encoding the mask constraint on the variable. -/
  bvHyp : FVarId
  /-- The reified width of this bitvector. -/
  bvWidthTm : WidthTm
  /-- The FVarId of the original parametric-width variable, in the goal before
      the translation. -/
  origVar : FVarId

abbrev BitVecInfos := Array BitVecInfo

public structure TranslateState where
  /-- The side goals generated by the translation, proving that the widths are
      bounded by the blast width. -/
  freshMVars : HashMap WidthProp MVarId := {}
  /-- The widths converted to masks. -/
  widthInfos : WidthInfos := {}
  /-- The `BitVec` variables converted to masked form. -/
  bitvecInfos : BitVecInfos := #[]

meta def TranslateState.subgoals (self : TranslateState) : List MVarId := self.freshMVars.values

/-- The frozen output of reification, read throughout the translation. -/
structure Reified extends ReifyState where
  /-- The width every `BitVec` is lifted to: an upper bound on all the widths. -/
  blastWidth : Nat

abbrev TranslateM := ReaderT Reified <| StateRefT TranslateState MetaM

meta instance : MonadWidthEnv TranslateM where
  getWidthEnv := return (← read).env

structure Translated extends TranslateState, Reified

/--
Run a `TranslateM` computation from `translateState`, returning the `Reified`
input and the final state together as a `Translated`. -/
@[inline] meta def TranslateM.run (reifiedState : Reified) (x : TranslateM α)
    (translateState : TranslateState := {}) : MetaM (α × Translated) := do
  let (a, s) ← ReaderT.run x reifiedState |>.run translateState
  return (a, { toReified := reifiedState, toTranslateState := s })

end Veir.Meta.Tactic.PBVDecide
