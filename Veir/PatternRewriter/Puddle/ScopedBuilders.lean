module

public import Veir.PatternRewriter.Puddle.ScopedProgram

/-! # Two ways to author a scoped Puddle rule

Both builders produce the same first-order graph. A scope is extended at its
head. A frame stores the pending binds as a continuation so appending one
instruction does not copy the preceding program.

Open `Veir.Puddle.Scoped.Program.Monadic` for ordinary `pattern do` blocks.
For the macro, import `ScopedSyntax` and open `Veir.Puddle.Scoped.Program.Direct`.
In a Lean `module`, add `import all Veir.OpCode` so the kernel can compare
property types when resolving variables. For proofs import `ScopedPrepare`.
For the indexed backend, import `ScopedExecution` and use `p.compileDirect.run`.
Rewrite with `p.compileDirect_eq` to use a theorem about `p.lower.compile.run`.
The same correspondence holds for local rewrites via `p.interpretDirect_eq`
and matcher acceptance via `p.matchRoot_eq`.

Guards and contextual inspections are scheduled in source order after the
graph walk. Inspection results can feed later checks and creation, but cannot
determine a structural match. Use `matcher do` for a reusable helper and
`let x ← useMatcher helper` in either frontend. The same syntax works with
or without checks. Return `(value, metadata)` to export inspection outputs
and bind them with `let (x, md) ← useMatcher helper`. For two structural
values return `x.pair y` instead. An explicit `Graph Γ α` result still selects
the structural-only representation for `useGraph`.

For a helper introduced by `useMatcher m`, `prepare_scoped` followed by
`simp only [puddle_match]` gives a symbolic result `x` and `h : m.Accepted x`.
A metadata-producing helper gives `h : m.AcceptedWith x md`. Both results
belong to one match. No helper-specific lemma is required.

The same simp step resolves references, properties and result indices in the
rewrite. The goal compares the replacement and root CTrees, with each created
operation bound to its result. Use `simp [puddle]` to interpret the operations
once the relevant matcher facts are available. See `UnitTest.ScopedCreation`.

To prove a consequence, state it with these variables and hypothesis, then
use `prepare_scoped at h` to open just this helper. Prove only the facts
that callers need and pass them to simp, e.g. `simp [puddle, matchZero_value h]`.
For an exact specification, state `m.Accepted x ↔ ...` (or the two-output
version) and start with `prepare_scoped`. Use the resulting iff explicitly
when you want to expand the relation. An opaque `useGraph q` helper has
`q.Accepted env x` because the graph can read its surrounding environment.
See `UnitTest.ScopedMatchers` and `UnitTest.ScopedFrontends`.

In the rewrite block, `createType (RegisterType.mk .int none)` binds a fresh
type. Omit the final argument of `createOp` for default properties, pass an
existing reference (including `root.properties`) or use `.literal (.mk 0)`.

Both frontends accept the following lines in a matcher block:

```lean
let md ← inspectOperation (O := Addi) li readImmediate
matchNative (li.properties, md) (fun (p, q) => p.value == q.value)
inspectOperation (O := Unit) add.op checkRoot
```

`O` is a Puddle metadata handle type or tuple of handle types. An inspector
can reject the candidate. Its return value is universally quantified in the
proof, so use a guard to establish any required facts about it. A unit result
disappears during `simp only [puddle_match]`. See `UnitTest.ScopedChecks` for
complete examples.
-/

namespace Veir.Puddle.Scoped.Program

public section

/-- Package the inferred export scope with a checked rule. -/
structure PatternDef where
  scope : Slot
  exports : Slot
  rule : Rule scope exports

@[expose] def PatternDef.lower (p : PatternDef) := p.rule.lower

/-- A closed helper has structural results `α` and optional deferred results `β`.
Only the helper's own checks can see its private graph bindings. -/
structure Matcher (α : Slot) (β : Slot := .unit) where
  locals : Slot
  graph : Graph .unit (.pair α locals)
  checks : Checks locals β

/-- Retain the helper name in both phases until proof preparation. -/
@[expose, irreducible] def Matcher.start (m : Matcher α β) : Graph Γ (.pair α m.locals) :=
  .scope .unit m.graph

@[expose, irreducible] def Matcher.finish (m : Matcher α β) (input : Ref Γ m.locals) : Checks Γ β :=
  .scope input m.checks

namespace Author

abbrev Phase := Slot → Slot → Type 1

structure Frame (F : Phase) (Γ Δ : Slot) where
  wrap : ∀ {β}, F Δ β → F Γ β

@[expose, inline] def Frame.empty : Frame F Γ Γ := ⟨id⟩

@[expose, inline] def Frame.thenDo (x : Frame F Γ Δ) (y : Frame F Δ Θ) : Frame F Γ Θ :=
  ⟨fun k => x.wrap (y.wrap k)⟩

@[expose, inline] def frameMatch (x : Graph Γ α) : Frame Graph Γ (.pair α Γ) :=
  ⟨fun k => .bind x k⟩

@[expose, inline] def frameBuild (x : Build Γ α) : Frame Build Γ (.pair α Γ) :=
  ⟨fun k => .bind x k⟩

@[expose] def bundleRefs : (xs : List (Ref Γ .value)) → Ref Γ (many xs.length)
  | [] => .unit
  | x :: xs => .pair x (bundleRefs xs)

/-- The only graph exports are bindings in scope at the root. The root's
own results are never available to the replacement. -/
structure Draft where
  scope : Slot
  graph : Graph .unit scope
  root : Operation scope
  exports : Slot
  checks : Checks (.pair root.info scope) exports
  body : Build exports (many root.types.length)

@[expose] def Draft.check (d : Draft) := connected d.graph d.root

@[expose] def Draft.seal (d : Draft) (h : d.check = true := by decide +kernel +revert) :
    PatternDef :=
  ⟨d.scope, d.exports, d.graph, d.root, d.checks, d.body, h⟩

/-- The scope at the end of the checks is the input to creation. -/
structure Tail (Γ α : Slot) where
  exports : Slot
  checks : Checks Γ exports
  body : Build exports α

@[expose] def Tail.done (body : Build Γ α) : Tail Γ α := ⟨Γ, .ret .input, body⟩

@[expose] def Tail.push (x : Checks Γ β) (k : Ref (.pair β Γ) β →
    (∀ {δ}, Ref Γ δ → Ref (.pair β Γ) δ) → Tail (.pair β Γ) α) : Tail Γ α :=
  let t := k (.fst .input) Ref.lift
  ⟨t.exports, .bind x t.checks, t.body⟩

@[expose] def Draft.withChecks (m : Frame Graph .unit Γ) (o : Operation Γ)
    (k : Ref (.pair o.info Γ) o.info → (∀ {δ}, Ref Γ δ → Ref (.pair o.info Γ) δ) →
      Tail (.pair o.info Γ) (many o.types.length)) : Draft :=
  let t := k (.fst .input) Ref.lift
  ⟨Γ, m.wrap (.ret .input), o, t.exports, t.checks, t.body⟩

/-- An inspector can take an operation handle or the complete output of a producer. -/
class AsOp (s : Slot) where
  get : Ref Γ s → Ref Γ .op

instance : AsOp .op := ⟨id⟩
/-- A root provides just its operation and properties. A producer also has results. -/
class HasInfo (s : Slot) (c : outParam OpCode) where
  info : Ref Γ s → Ref Γ (.pair .op (.prop c))

instance : HasInfo (.pair .op (.prop c)) c := ⟨id⟩
instance : HasInfo (.pair (.pair .op (.prop c)) α) c := ⟨Ref.fst⟩
instance [HasInfo α c] : AsOp α := ⟨fun r => (HasInfo.info r).fst⟩

/-- Accept ordinary tuples as well as a single metadata reference. -/
class ToRefs (R : Slot → Type u) (X : Type u) (α : outParam Slot) where
  pack : X → R α

instance : ToRefs R (R α) α := ⟨id⟩

class PairRefs (R : Slot → Type u) where
  pair : R α → R β → R (.pair α β)

instance {R : Slot → Type u} {X Y : Type u} [PairRefs R] [ToRefs R X α] [ToRefs R Y β] :
    ToRefs R (X × Y) (.pair α β) :=
  ⟨fun (x,y) => PairRefs.pair (ToRefs.pack x) (ToRefs.pack y)⟩

instance : PairRefs (Ref Γ) := ⟨Ref.pair⟩

/-- Infer the ordinary Puddle handle tuple from the scoped metadata slots. -/
class Handles (α : Slot) (H : outParam Type) : Prop

instance [s : IsMetadataTuple OpCode I] : Handles (Meta.slot s.shape) I := ⟨⟩
instance : Handles .unit Unit := ⟨⟩
instance : Handles .type (Handle OpCode .type) := ⟨⟩
instance : Handles (.prop c) (Handle OpCode (.prop c)) := ⟨⟩
instance [Handles a A] [Handles b B] : Handles (.pair a b) (A × B) := ⟨⟩

/-- Give the predicate a concrete input type before Lean elaborates a
pattern-matching lambda such as `fun (p, q) => p.value == q.value`. -/
class Domain (H : Type) [s : IsMetadataTuple OpCode H] (T : outParam Type) where
  eq : s.shape.Values = T

instance [s : IsMetadataTuple OpCode H] : Domain H s.shape.Values := ⟨rfl⟩

/-- A literal requires a property declaration. A reference reuses an existing one. -/
inductive Properties (R : Slot → Type u) (code : OpCode) : Type u where
  | literal (p : propertiesOf code)
  | ref (p : R (.prop code))

instance : Coe (propertiesOf code) (Properties R code) := ⟨.literal⟩
instance : Coe (R (.prop code)) (Properties R code) := ⟨.ref⟩

/-- Emit a property only for literal and default properties. -/
@[expose] def buildOp (code : OpCode) (xs : List (Ref Γ .value)) (ts : List (Ref Γ .type))
    (p : Properties (Ref Γ) code) : Build Γ (many ts.length) :=
  match p with
  | .ref r => .op code xs ts r
  | .literal v =>
    let ts' := ts.map (@Ref.weaken Γ .type (.prop code))
    -- A decidable length comparison reduces on concrete result lists, so
    -- proof preparation sees the operation underneath the dependent cast.
    .bind (.prop code v) (if h : ts'.length = ts.length then
        h ▸ Build.op code (xs.map Ref.weaken) ts' .here
      else False.elim (h (List.length_map _)))

end Author

namespace Monadic
open Author

/-- Before the graph closes, checks have only an ordinal. Once it closes,
the root info occupies level `base` and the checks follow it. -/
structure Cursor where
  level : Nat
  root : Option Nat := none

structure Pending where
  slot : Slot
  action : ∀ Γ, Cursor → Option (Checks Γ slot)
  keep : Bool

structure State where
  cursor : Cursor := ⟨0, none⟩
  count : Nat := 0
  pending : List Pending := []

@[expose] def Cursor.next (c : Cursor) := { c with level := c.level + 1 }

/-- A variable resolves to a typed reference in a later scope. Lookup counts
back from the current depth to the level where the binding was allocated.
The counter starts at zero and increases once per emitted instruction. -/
structure Var (α : Slot) : Type 1 where
  read : ∀ (Γ : Slot), Cursor → Option (Ref Γ α)

abbrev Value := Var .value
abbrev Ty := Var .type
abbrev Property (c : OpCode) := Var (.prop c)

@[expose] section
deriving instance DecidableEq for Slot
end

/-- All levels read in the same scope share the path from the input.
Building a separate chain of weakenings per variable duplicates those paths. -/
@[expose] def prefixAt (Γ : Slot) : Nat → Option ((δ : Slot) × Ref Γ δ)
  | 0 => some ⟨Γ, .input⟩
  | n+1 => do
    let some ⟨.pair _ δ, r⟩ := prefixAt Γ n | none
    return ⟨δ, r.snd⟩

@[expose] def lookup (α Γ : Slot) (n : Nat) : Option (Ref Γ α) := do
  let some ⟨.pair β _, r⟩ := prefixAt Γ n | none
  if h : β = α then return h ▸ r.fst else none

@[expose] def level (α : Slot) (n : Nat) : Var α :=
  ⟨fun Γ depth => if n < depth.level then lookup α Γ (depth.level - (n+1)) else none⟩

@[expose] def Var.fst (v : Var (.pair x y)) : Var x :=
  ⟨fun Γ n => (v.read Γ n).map Ref.fst⟩

@[expose] def Var.snd (v : Var (.pair x y)) : Var y :=
  ⟨fun Γ n => (v.read Γ n).map Ref.snd⟩

@[expose] def Var.get (v : Var (many l)) (i : Nat) (h : i < l := by simp) : Value :=
  ⟨fun Γ n => (v.read Γ n).map (fun r => Ref.get r ⟨i, h⟩)⟩

/-- The scope and frame evolve together. The result is an ordinary Lean value,
so helpers can return tuples and use standard do-notation pattern matching. -/
structure Step (F : Phase) (Γ : Slot) (α : Type 1) where
  scope : Slot
  state : State
  frame : Frame F Γ scope
  result : α

structure Builder (F : Phase) (α : Type 1) where
  run : (Γ : Slot) → State → Option (Step F Γ α)

abbrev MatchM := Builder Graph
abbrev CreateM := Builder Build

instance : Monad (Builder F) where
  pure x := ⟨fun Γ n => some ⟨Γ, n, .empty, x⟩⟩
  bind ma f := ⟨fun Γ n => do
    let a ← ma.run Γ n
    let b ← (f a.result).run a.scope a.state
    return ⟨b.scope, b.state, a.frame.thenDo b.frame, b.result⟩⟩

@[expose] def emit (action : ∀ Γ, Cursor → Option (Graph Γ α)) : MatchM (Var α) :=
  ⟨fun Γ n => do
    let x ← action Γ n.cursor
    return ⟨.pair α Γ, { n with cursor := n.cursor.next }, frameMatch x, level α n.cursor.level⟩⟩

@[expose] def create (action : ∀ Γ, Cursor → Option (Build Γ α)) : CreateM (Var α) :=
  ⟨fun Γ n => do
    let x ← action Γ n.cursor
    return ⟨.pair α Γ, { n with cursor := n.cursor.next }, frameBuild x, level α n.cursor.level⟩⟩

/-- Import a scoped matcher as one binding, retaining its name for simp. -/
@[expose] def useGraph (g : ∀ {Γ}, Graph Γ α) : MatchM (Var α) :=
  emit fun _ _ => some g

@[expose] def attr (A : Type) [IsTypeAttr A] (test : A → Bool := fun _ => true) : MatchM Ty :=
  useGraph (.attr A test)

@[expose] def value (t : Ty) : MatchM Value :=
  emit fun Γ n => (t.read Γ n).map Match.value

@[expose] def resolve (Γ : Slot) (n : Cursor) (xs : List (Var α)) :=
  xs.mapM fun x => x.read Γ n

structure Root where
  code : OpCode
  inputs : List Value
  types : List Ty
  test : PropertyMatcher code

@[expose, reducible] def root (code : OpCode) (inputs : List Value) (types : List Ty)
    (test : PropertyMatcher code := fun _ => true) : Root :=
  ⟨code, inputs, types, test⟩

@[expose] def Root.resolve (r : Root) (Γ : Slot) (n : Cursor) : Option (Operation Γ) := do
  return ⟨r.code, ← Monadic.resolve Γ n r.inputs, ← Monadic.resolve Γ n r.types, r.test⟩

@[expose] def operation (code : OpCode) (inputs : List Value) (types : List Ty)
    (test : PropertyMatcher code := fun _ => true) :
    MatchM (Var (.pair (.pair .op (.prop code)) (many types.length))) :=
  emit fun Γ n => do
    let some xs := resolve Γ n inputs | none
    let some ts := resolve Γ n types | none
    if h : ts.length = types.length then
      return h ▸ (Match.op ⟨code, xs, ts, test⟩)
    else none

@[expose] def native {I O : Type} [s : IsMetadataTuple OpCode I] [t : IsMetadataTuple OpCode O]
    (xs : Var (Meta.slot s.shape)) (f : s.shape.Values → Option t.shape.Values) :
    CreateM (Var (Meta.slot t.shape)) :=
  create fun Γ n => (xs.read Γ n).map fun r => .native (I := I) (O := O) r f

@[expose] def createType {A : Type} [IsTypeAttr A] (ty : A) : CreateM Ty :=
  create fun _ _ => some (.type (TypeAttr.of A ty))

@[expose] def property (code : OpCode) (p : propertiesOf code := default) : CreateM (Property code) :=
  create fun _ _ => some (.prop code p)

@[expose] def createOp (code : OpCode) (inputs : List Value) (types : List Ty)
    (p : Properties Var code := .literal default) : CreateM (Var (many types.length)) :=
  create fun Γ n => do
    let some xs := resolve Γ n inputs | none
    let some ts := resolve Γ n types | none
    let some prop := (match p with
      | .literal v => some (.literal v)
      | .ref r => (r.read Γ n).map Properties.ref : Option (Properties (Ref Γ) code)) | none
    if h : ts.length = types.length then
      return h ▸ buildOp code xs ts prop
    else none

structure Rewrite where
  root : Root
  body : CreateM (List Value)

@[expose] def rewriteRoot (r : Root) (body : CreateM (List Value)) : MatchM Rewrite :=
  pure ⟨r, body⟩

@[expose] def replace (xs : List Value) : CreateM (List Value) := pure xs

/-- Reserve a position without changing the graph scope. A check result
cannot resolve until the root has been bound. -/
@[expose] def deferCheck (action : ∀ Γ, Cursor → Option (Checks Γ α)) : MatchM (Var α) :=
  ⟨fun Γ s =>
    let result : Var α := ⟨fun Δ c => do
      let base ← c.root
      (level α (base + 1 + s.count)).read Δ c⟩
    let s' := { s with count := s.count + 1, pending := ⟨α, action, true⟩ :: s.pending }
    some ⟨Γ, s', .empty, result⟩⟩

/-- Schedule a check without allocating a level for its result. -/
@[expose] def deferTest (action : ∀ Γ, Cursor → Option (Checks Γ α)) : MatchM PUnit :=
  ⟨fun Γ s =>
    let s' := { s with pending := ⟨α, action, false⟩ :: s.pending }
    some ⟨Γ, s', .empty, ⟨⟩⟩⟩

/-- The root descriptor names the matched operation during checks and creation.
Lookup verifies its opcode and gives no access to the root's results. -/
@[expose] def Root.info (r : Root) : Var (.pair .op (.prop r.code)) :=
  ⟨fun Γ c => do
    let base ← c.root
    (level (.pair .op (.prop r.code)) base).read Γ c⟩

@[expose] def Root.op (r : Root) : Var .op := r.info.fst
@[expose] def Root.properties (r : Root) : Property r.code := r.info.snd

/-- Unit inspectors act like ordinary do-statements. Metadata-producing
inspectors provide a reference for subsequent checks and creation. -/
class InspectionResult (O : Type) [s : IsMetadataTuple OpCode O] (R : outParam (Type 1)) where
  result : Var (Meta.slot s.shape) → R

instance (priority := low) [s : IsMetadataTuple OpCode O] :
    InspectionResult O (Var (Meta.slot s.shape)) := ⟨id⟩

instance : InspectionResult Unit PUnit := ⟨fun _ => ⟨⟩⟩

@[expose] def inspectOperation {O : Type} [s : IsMetadataTuple OpCode O]
    [AsOp α] {R : Type 1} [r : InspectionResult O R]
    (op : Var α) (f : IRContext OpCode → OperationPtr → Option s.shape.Values) : MatchM R := do
  let v ← deferCheck (α := Meta.slot s.shape) fun Γ c =>
    (op.read Γ c).map fun ref => .inspect (O := O) (AsOp.get ref) f
  return r.result v

@[expose] def finish (body : CreateM (List Value)) (l : Nat) (Γ : Slot) (c : Cursor) :
    Option (Build Γ (many l)) := do
  let b ← body.run Γ { cursor := c }
  let some xs := resolve b.scope b.state.cursor b.result | none
  if h : xs.length = l then
    return b.frame.wrap (.ret (h ▸ bundleRefs xs))
  else none

/-- Resolve the checks once, in declaration order, against the completed
graph. The same walk closes a whole pattern or a reusable matcher. -/
@[expose] def runChecks (Γ : Slot) (c : Cursor) : List Pending → Option (Step Checks Γ PUnit)
  | [] => some ⟨Γ, { cursor := c }, .empty, ⟨⟩⟩
  | p :: ps => do
    let check ← p.action Γ c
    -- A discarded result adds no binding. The next check can read the
    -- same scope and share its projections with all previous guards.
    if !p.keep then
      let t ← runChecks Γ c ps
      return ⟨t.scope, t.state, ⟨fun k => .bind check (.scope (.snd .input) (t.frame.wrap k))⟩, ⟨⟩⟩
    let t ← runChecks (.pair p.slot Γ) c.next ps
    return ⟨t.scope, t.state, ⟨fun k => .bind check (t.frame.wrap k)⟩, ⟨⟩⟩

@[expose] def reify (q : MatchM Rewrite) : Option Draft := do
  let a ← q.run .unit {}
  let c := a.state.cursor
  let some op := a.result.root.resolve a.scope c | none
  -- Creation sees the root info even if the check program is empty.
  let start : Cursor := ⟨c.level + 1, some c.level⟩
  let t ← runChecks (.pair op.info a.scope) start a.state.pending.reverse
  let body ← finish a.result.body op.types.length t.scope t.state.cursor
  return ⟨a.scope, a.frame.wrap (.ret .input), op, t.scope, t.frame.wrap (.ret .input), body⟩

/-- Check scope, arity and connectivity in one kernel reduction. -/
@[expose] def checked : Option Draft → Bool
  | none => false
  | some d => d.check

@[expose] def sealChecked : (d : Option Draft) → checked d = true → PatternDef
  | none, h => nomatch h
  | some d, h => d.seal h

/-- Close the two phases and require successful reification, reachability
and replacement arity. No builder state is used during matching. -/
@[expose] def pattern (q : MatchM Rewrite)
    (ok : checked (reify q) = true := by decide +kernel +revert) : PatternDef :=
  sealChecked (reify q) ok

@[expose] def Var.res (v : Var (.pair info (many l))) (i : Nat) (h : i < l := by simp) : Value :=
  v.snd.get i h

@[expose] def Var.op (v : Var (.pair (.pair .op (.prop c)) xs)) : Var .op :=
  v.fst.fst

@[expose] def Var.properties (v : Var (.pair (.pair .op (.prop c)) xs)) : Property c :=
  v.fst.snd

/-- Group existing variables for a compound matcher result or native input. -/
@[expose] def Var.pair (x : Var α) (y : Var β) : Var (.pair α β) :=
  ⟨fun Γ d => return .pair (← x.read Γ d) (← y.read Γ d)⟩

instance : PairRefs Var := ⟨Var.pair⟩

/-- A predicate may depend on metadata from multiple operations or inspections.
A successful match supplies the predicate as a hypothesis. -/
@[expose] def matchNative {X : Type 1} (inputs : X) {α : Slot} [ToRefs Var X α]
    {I : Type} [Handles α I] [s : IsMetadataTuple OpCode I] {T : Type} [d : Domain I T] (test : T → Bool)
    (ok : α = Meta.slot s.shape := by rfl) : MatchM PUnit := do
  let v : Var (Meta.slot s.shape) := ok ▸ (ToRefs.pack inputs : Var α)
  let _ ← deferCheck (α := .unit) fun Γ c =>
    (v.read Γ c).map fun r => .guard (I := I) r (d.eq.symm ▸ test)
  return ⟨⟩

@[expose] def buildGraph (q : MatchM (Var α)) (Γ : Slot) : Option (Graph Γ α) := do
  let a ← q.run Γ {}
  let [] := a.state.pending | none
  let some x := a.result.read a.scope a.state.cursor | none
  return a.frame.wrap (.ret x)

/-- Close a matcher independently of any root. A unit placeholder at the
root level makes attempts to inspect a caller's root fail during reification. -/
@[expose] def buildMatcher (q : MatchM (Var α × Var β)) : Option (Matcher α β) := do
  let a ← q.run .unit {}
  let c := a.state.cursor
  let some x := a.result.1.read a.scope c | none
  let start : Cursor := ⟨c.level + 1, some c.level⟩
  let t ← runChecks (.pair .unit a.scope) start a.state.pending.reverse
  let some y := a.result.2.read t.scope t.state.cursor | none
  return ⟨a.scope, a.frame.wrap (.ret (.pair x .input)),
    .scope (.pair .unit .input) (t.frame.wrap (.ret y))⟩

@[expose] def Var.unit : Var .unit := ⟨fun _ _ => some .unit⟩

/-- The shape of the return value determines which results are available
during graph matching. A pair exports its second element after checks. -/
class ReifyMatcher (Result Output : Type 1) where
  build : MatchM Result → Option Output

@[default_instance] instance : ReifyMatcher (Var α) (Matcher α) :=
  ⟨fun q => buildMatcher (do return (← q, Var.unit))⟩

@[default_instance] instance : ReifyMatcher (Var α × Var β) (Matcher α β) :=
  ⟨buildMatcher⟩

/-- An explicit Graph result requests the lightweight structural representation. -/
instance : ReifyMatcher (Var α) (Graph Γ α) := ⟨fun q => buildGraph q Γ⟩

@[expose] def matcher {R S : Type 1} [r : ReifyMatcher R S] (q : MatchM R)
    (ok : (r.build q).isSome = true := by rfl') : S :=
  (r.build q).get ok

/-- Expose a single result for ordinary helpers or a pair for helpers that
return additional checked metadata. -/
@[expose, reducible] def Results (α : Slot) : Slot → Type 1
  | .unit => Var α
  | β => Var α × Var β

@[expose] def results (x : Var α) : (β : Slot) → Var β → Results α β
  | .unit, _ => x
  | .op, y | .prop _, y | .type, y | .value, y | .pair _ _, y => (x, y)

@[expose] def useMatcher (m : Matcher α β) : MatchM (Results α β) := do
  let x ← useGraph m.start
  let action := fun Δ c => (x.snd.read Δ c).map m.finish
  if h : β = .unit then
    deferTest action
    return results x.fst β (h.symm ▸ Var.unit)
  let y ← deferCheck action
  return results x.fst β y

end Monadic

@[expose] def Ref.res (v : Ref Γ (.pair info (many l))) (i : Nat) (h : i < l := by simp) :
    Ref Γ .value := v.snd.get ⟨i, h⟩

@[expose] def Ref.properties [Author.HasInfo α c] (v : Ref Γ α) : Ref Γ (.prop c) :=
  (Author.HasInfo.info v).snd

@[expose] def Ref.op [Author.HasInfo α c] (v : Ref Γ α) : Ref Γ .op :=
  (Author.HasInfo.info v).fst

namespace Direct
open Author

@[expose] def inspectOperation {O : Type} [s : IsMetadataTuple OpCode O] [AsOp α]
    (op : Ref Γ α) (f : IRContext OpCode → OperationPtr → Option s.shape.Values) :
    Checks Γ (Meta.slot s.shape) :=
  .inspect (O := O) (AsOp.get op) f

@[expose] def matchNative {X : Type} (inputs : X) {α : Slot} [ToRefs (Ref Γ) X α]
    {I : Type} [Handles α I] [s : IsMetadataTuple OpCode I] {T : Type} [d : Domain I T] (test : T → Bool)
    (ok : α = Meta.slot s.shape := by rfl) : Checks Γ .unit :=
  .guard (I := I) (ok ▸ (ToRefs.pack inputs : Ref Γ α)) (d.eq.symm ▸ test)

export Match (attr)
abbrev value {Γ : Slot} := @Match.value Γ

@[expose, reducible] def root (code : OpCode) (inputs : List (Ref Γ .value)) (types : List (Ref Γ .type))
    (test : PropertyMatcher code := fun _ => true) : Operation Γ := ⟨code, inputs, types, test⟩

@[expose] def operation (code : OpCode) (inputs : List (Ref Γ .value)) (types : List (Ref Γ .type))
    (test : PropertyMatcher code := fun _ => true) :
    Graph Γ (.pair (.pair .op (.prop code)) (many types.length)) :=
  Match.op (root code inputs types test)

@[expose] def createType {A : Type} [IsTypeAttr A] (ty : A) : Build Γ .type :=
  .type (TypeAttr.of A ty)

@[expose] def property (code : OpCode) (p : propertiesOf code := default) : Build Γ (.prop code) :=
  .prop code p

@[expose] def createOp (code : OpCode) (inputs : List (Ref Γ .value)) (types : List (Ref Γ .type))
    (p : Properties (Ref Γ) code := .literal default) : Build Γ (many types.length) :=
  buildOp code inputs types p

abbrev native {Γ : Slot} := @Build.native Γ

@[expose] def push (m : Frame Graph .unit Γ) (x : Graph Γ α)
    (body : Frame Graph .unit (.pair α Γ) → Ref (.pair α Γ) α →
      (∀ {δ}, Ref Γ δ → Ref (.pair α Γ) δ) → Draft) : Draft :=
  body (m.thenDo (frameMatch x)) (.fst .input) Ref.lift

end Direct
end
end Veir.Puddle.Scoped.Program
