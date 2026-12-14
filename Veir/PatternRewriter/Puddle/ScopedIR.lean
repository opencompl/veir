module

public import Veir.PatternRewriter.Puddle.Scoped
public import Veir.PatternRewriter.Puddle.Builders
public import Veir.Dominance.Lemmas.Dom
import all Veir.Dominance.Basic

/-!
# Scoped matchers for operations with typed results

A program describes the operands of one operation, left to right. Each `value`, `same`
or `producerAt` consumes one operand. A producer has a nested program for its own operands.
For example, to match `add x, (constant 0)`, bind a value, match a zero-operand producer,
and return the first binding. Supply the add as the root separately.

There are two ways to use the same data. Walk the IR from the root, or emit Puddle
declarations from the leaves up for the existing rewriter and validity predicate.
Only the former carries an explicit proof of where each value was found.
-/

namespace Veir.Puddle.Scoped.IR

public section

/-- The same scope can hold SSA pointers, Puddle handles, or symbolic values. -/
inductive Shape where
  | unit
  | value (ty : TypeAttr)
  | pair (left right : Shape)

@[expose, reducible]
def Shape.Values (V : Type) : Shape → Type
  | .unit => Unit
  | .value _ => V
  | .pair a b => a.Values V × b.Values V

/-- References can select or group existing bindings, but cannot introduce SSA values. -/
inductive Ref : Shape → Shape → Type where
  | input : Ref Γ Γ
  | unit : Ref Γ .unit
  | here : Ref (.pair α Γ) α
  | weaken (x : Ref Γ α) : Ref (.pair β Γ) α
  | pair (x : Ref Γ α) (y : Ref Γ β) : Ref Γ (.pair α β)
  | fst (x : Ref Γ (.pair α β)) : Ref Γ α
  | snd (x : Ref Γ (.pair α β)) : Ref Γ β

@[expose, puddle]
def Ref.eval {Γ α : Shape} {V : Type} (env : Γ.Values V) : Ref Γ α → α.Values V
  | .input => env
  | .unit => ()
  | .here => env.1
  | .weaken x => x.eval env.2
  | .pair x y => (x.eval env, y.eval env)
  | .fst x => (x.eval env).1
  | .snd x => (x.eval env).2

/-- A heterogeneous sequence of results, represented by nested pairs ending in unit. -/
@[expose, reducible]
def bundle : List TypeAttr → Shape
  | [] => .unit
  | t :: ts => .pair (.value t) (bundle ts)

@[expose, puddle]
def flatten {V : Type} : (ts : List TypeAttr) → (bundle ts).Values V → List V
  | [], _ => []
  | _ :: ts, x => x.1 :: flatten ts x.2

@[expose, puddle]
def select {V : Type} : (ts : List TypeAttr) → Fin ts.length → (bundle ts).Values V → V
  | _ :: _, ⟨0, _⟩, xs => xs.1
  | _ :: ts, ⟨i + 1, h⟩, xs => select ts ⟨i, Nat.lt_of_succ_lt_succ h⟩ xs.2

/-- Matched operations have at least one result. -/
structure Op where
  code : OpCode
  type : TypeAttr
  properties : Option (propertiesOf code) := none
  /-- Types of results after the first, in order. -/
  extra : List TypeAttr := []

@[expose, reducible, puddle]
def Op.types (op : Op) := op.type :: op.extra

@[expose, inline]
def Op.accepts (op : Op) (p : propertiesOf op.code) : Bool :=
  match op.properties with
  | none => true
  | some expected => decide (p = expected)

/-- A producer consumes an operand corresponding to `index` and exports a pair of
the full result bundle and the bindings returned by its operand program.
The root itself never appears as a binding. -/
inductive Args : Shape → Shape → Type where
  | value (ty : TypeAttr) : Args Γ (.value ty)
  | same (x : Ref Γ (.value ty)) : Args Γ (.value ty)
  | producerAt (op : Op) (index : Fin op.types.length) (args : Args Γ α) :
      Args Γ (.pair (bundle op.types) α)
  | ret (x : Ref Γ α) : Args Γ α
  | bind (first : Args Γ α) (body : Args (.pair α Γ) β) : Args Γ β

/-- Anchor a producer at result zero. All results remain available to the caller. -/
@[expose, inline, puddle]
def Args.producer (op : Op) (args : Args Γ α) : Args Γ (.pair (bundle op.types) α) :=
  .producerAt op ⟨0, Nat.zero_lt_succ _⟩ args

/-- Build a first-order bind with the same syntax as the small matcher language. -/
@[expose, inline, puddle]
def Args.letIn (first : Args Γ α)
    (body : Ref (.pair α Γ) α → (∀ {δ}, Ref Γ δ → Ref (.pair α Γ) δ) → Args (.pair α Γ) β) :
    Args Γ β :=
  .bind first (body .here Ref.weaken)

/-- Exactly one root, with a closed operand program. -/
structure Root (α : Shape) where
  op : Op
  args : Args .unit α

/-! ## Provenance and dominance -/

/-- A witness that the matcher reached a particular SSA value from the candidate
root through operand edges. No constructor for arbitrary pre-existing pointers. -/
inductive Captured (ctx : WfIRContext OpCode) : OperationPtr → ValuePtr → Prop where
  | operand {op v} (mem : v ∈ OperationPtr.getOperands! op ctx.raw) : Captured ctx op v
  | producer {op used defOp v} (mem : used ∈ OperationPtr.getOperands! op ctx.raw)
      (edge : ValuePtr.definingOp? used = some defOp)
      (path : Captured ctx defOp v) : Captured ctx op v

  /-- Other results of a captured producer are available at the same program point. -/
  | sibling {op used p i} (path : Captured ctx op used)
      (edge : used.definingOp? = some p) (bound : i < p.getNumResults! ctx.raw) :
      Captured ctx op (p.getResult i)

theorem Captured.available {ctx : WfIRContext OpCode} {top : IRNode} {op : OperationPtr}
    {v : ValuePtr} {region : RegionPtr} (path : Captured ctx op v)
    (dom : ctx.Dom top) (rooted : op.RootedAt top ctx)
    (reachable : op.HierarchicallyReachable ctx)
    (parent : op.getParentRegion! ctx.raw = some region) :
    v.DominatesIp (.before op) ctx := by
  induction path generalizing region with
  | sibling _ edge bound ih =>
    have avail := ih rooted reachable parent
    cases avail with
    | OpResult _ dom => exact .OpResult (by grind) (by grind)
    | BlockArg => grind
  | operand mem =>
    obtain ⟨_, localReach⟩ := reachable.exists_locallyReachable parent
    exact dom.operand_dominatesIp_before rooted.ancestor localReach mem
  | producer mem edge _ ih =>
    obtain ⟨_, localReach⟩ := reachable.exists_locallyReachable parent
    have before := dom.definingOp_properlyDominates_of_mem_operands rooted.ancestor localReach edge mem
    obtain ⟨_, producerParent⟩ := before.exists_parentRegion
    have producerReach := reachable.of_dominates (OperationPtr.dominates_of_properlyDominates before)
    have avail := ih (before.rootedAt_iff.mpr rooted) producerReach producerParent
    apply ValuePtr.DominatesIp.before_of_properlyDominates reachable avail
    cases before with
    | AncestorDominatedInRegion a b => exact .AncestorDominatedInRegion a b true

variable {ctx : WfIRContext OpCode} {root : OperationPtr}

theorem Captured.follow {v w : ValuePtr} {p : OperationPtr} (path : Captured ctx root v)
    (defOp : v.definingOp? = some p) (mem : w ∈ p.getOperands! ctx.raw) :
    Captured ctx root w := by
  induction path with
  | sibling _ edge _ ih => exact ih (by grind)
  | operand h => exact .producer h defOp (.operand mem)
  | producer h edge _ ih => exact .producer h edge (ih defOp)

/-- The provenance proof is erased during execution. -/
abbrev Capture (ctx : WfIRContext OpCode) (root : OperationPtr) :=
  {v : ValuePtr // Captured ctx root v}

/-! ## Top-down execution -/

/-- The current operation and a proof covering its operands. The iterator uses
`getOperand!` directly, avoiding materializing an array of all the operands. -/
private structure Source (ctx : WfIRContext OpCode) (root : OperationPtr) where
  op : OperationPtr
  path : ∀ v ∈ op.getOperands! ctx.raw, Captured ctx root v

@[inline]
private def Source.read (s : Source ctx root) (i : Nat) : Option (Capture ctx root) :=
  if h : i < s.op.getNumOperands! ctx.raw then
    some ⟨s.op.getOperand! ctx.raw i,
      s.path _ (OperationPtr.getOperands!.mem_iff_exists_index.mpr ⟨i, h, rfl⟩)⟩
  else none

@[inline]
private def Op.check (expected : Op) (ctx : WfIRContext OpCode) (op : OperationPtr) : Bool :=
  decide (op.getOpType! ctx.raw = expected.code) &&
  (if expected.extra.isEmpty then
    op.getNumResults! ctx.raw == 1 && decide ((op.getResult 0).getType! ctx.raw = expected.type)
   else decide (op.getResultTypes! ctx.raw = expected.types.toArray)) &&
  expected.accepts (op.getProperties! ctx.raw expected.code)

private def gather (x : Capture ctx root) {p : OperationPtr}
    (edge : x.val.definingOp? = some p) :
    (ts : List TypeAttr) → Nat → Option ((bundle ts).Values (Capture ctx root))
  | [], _ => some ()
  | _ :: ts, i => do
    if h : i < p.getNumResults! ctx.raw then
      let v : Capture ctx root := ⟨p.getResult i, x.property.sibling edge h⟩
      return (v, ← gather x edge ts (i + 1))
    else none

private def Args.run (source : Source ctx root) (env : Γ.Values (Capture ctx root))
    (i : Nat) : Args Γ α → Option (Nat × α.Values (Capture ctx root))
  | .value ty => do
    let x ← source.read i
    guard (x.val.getType! ctx.raw = ty)
    return (i + 1, x)
  | .same ref => do
    let x ← source.read i
    guard (x.val = (ref.eval env).val)
    return (i + 1, x)
  | .producerAt op index args => do
    let x ← source.read i
    match edge : x.val.definingOp? with
    | none => none
    | some p =>
      guard (op.check ctx p)
      guard (x.val = (p.getResult index.val : ValuePtr))
      let child : Source ctx root := ⟨p, fun _ mem => x.property.follow edge mem⟩
      let (j, values) ← args.run child env 0
      guard (j = p.getNumOperands! ctx.raw)
      return (i + 1, ← gather x edge op.types 0, values)
  | .ret ref => some (i, ref.eval env)
  | .bind first body => do
    let (j, x) ← first.run source env i
    body.run source (x, env) j

/-- Check the root and consume all its operands. Every exported pointer comes with a
path from the candidate root, even if it was captured inside a nested helper. -/
def Root.run (p : Root α) (ctx : WfIRContext OpCode) (root : OperationPtr) :
    Option (α.Values (Capture ctx root)) := do
  guard (p.op.check ctx root)
  let (n, values) ← p.args.run ⟨root, fun _ mem => .operand mem⟩ () 0
  guard (n = root.getNumOperands! ctx.raw)
  return values

/-! ## Lowering to the existing Puddle backend -/

abbrev ValueHandle := Handle OpCode .value

/-- Keep the decision procedure abstract until the expected type is known. -/
@[expose, inline]
def exactType (expected actual : TypeAttr) : Bool := decide (actual = expected)

namespace Layout

abbrev TypeHandle := Handle OpCode .type

@[expose]
def types : List TypeAttr → Nat → List TypeHandle
  | [], _ => []
  | _ :: ts, n => ⟨n⟩ :: types ts (n + 1)

@[expose]
def results : (ts : List TypeAttr) → Nat → (bundle ts).Values ValueHandle
  | [], _ => ()
  | _ :: ts, n => (⟨n⟩, results ts (n + 1))

/-- A scoped type is already a TypeAttr. No dynamic cast is necessary. -/
@[expose, inline]
def matchType (ty : TypeAttr) : MatchProg.Builder TypeHandle :=
  ⟨fun s => (⟨s.nextId⟩, { s with
    nextId := s.nextId + 1
    decls := .type (exactType ty) ⟨s.nextId⟩ :: s.decls })⟩

@[expose]
def matchTypes : List TypeAttr → Nat → List (MatchDecl OpCode)
  | [], _ => []
  | t :: ts, n => .type (exactType t) ⟨n⟩ :: matchTypes ts (n + 1)

theorem sizes (ts : List TypeAttr) (i j : Nat) :
    (flatten ts (results ts i)).toArray.size = (types ts j).toArray.size := by
  induction ts generalizing i j with
  | nil => rfl
  | cons t ts ih =>
    simpa [types, flatten, results] using ih (i + 1) (j + 1)

/-- Allocate result types, the operation, its results, and its properties in that order. -/
@[expose]
def decl (op : Op) (inputs : Array ValueHandle) (n : Nat) : MatchDecl OpCode :=
  let id := n + op.types.length
  .operation op.code inputs (types op.types n).toArray op.accepts
    ⟨id + 1 + op.types.length⟩ ⟨id⟩
    (flatten op.types (results op.types (id + 1))).toArray (sizes _ _ _)

@[expose]
def emit (op : Op) (inputs : Array ValueHandle) (s : MatchProg.BuilderState) :
    MatchProg.BuilderState :=
  let id := s.nextId + op.types.length
  { s with
    decls := decl op inputs s.nextId :: (matchTypes op.types s.nextId).reverse ++ s.decls
    nextId := id + 1 + op.types.length + 1 }

end Layout

/-- Emit children before their parent. The builder reverses the declarations, so
the existing Puddle interpreter checks each parent before discovering its children. -/
@[expose]
def Args.lower (env : Γ.Values ValueHandle) (inputs : Array ValueHandle) :
    Args Γ α → MatchProg.Builder (Array ValueHandle × α.Values ValueHandle)
  | .value ty => do
    let type ← Layout.matchType ty
    let value ← MatchProg.value type
    return (inputs.push value, value)
  | .same ref =>
    let value := ref.eval env
    pure (inputs.push value, value)
  | .producerAt op index args => do
    let (operands, exports) ← args.lower env #[]
    ⟨fun s =>
      let results := Layout.results op.types (s.nextId + op.types.length + 1)
      ((inputs.push (select op.types index results), results, exports), Layout.emit op operands s)⟩
  | .ret ref => pure (inputs, ref.eval env)
  | .bind first body => do
    let (inputs, x) ← first.lower env inputs
    body.lower (x, env) inputs

/-- Provide the original builder interface for creation and replacement. -/
@[expose]
def Root.lower (p : Root α) : MatchProg.Builder (α.Values ValueHandle) := do
  let (operands, exports) ← p.args.lower () #[]
  ⟨fun s =>
    let id := s.nextId + p.op.types.length
    (exports, { Layout.emit p.op operands s with root? := some ⟨id⟩, numRoots := s.numRoots + 1 })⟩

/-- Forward a single captured value of the root's result type. -/
@[expose]
def Root.forward (p : Root (.value ty)) (_sameType : p.op.types = [ty] := by rfl) :
    Pattern OpCode :=
  Pattern.Builder p.lower pure (fun value => (value : ValueHandle))

end

end Veir.Puddle.Scoped.IR
