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

Guards and contextual inspections are scheduled in source order after the
graph walk. Inspection results can feed later checks and creation, but cannot
determine a structural match. Use `matcher` for a purely structural graph.
For a reusable helper with checks, define it once in ordinary Lean do-notation
with `mixedMatcher` and call it with `useMatcher` in either frontend. If a
caller needs inspection outputs, use `mixedMatcherWith` and bind the two
results with `let (value, metadata) ← useMatcherWith helper`.

Prove one `@[puddle_match]` lemma for `helper.Models k` or `helper.ModelsWith k`.
The latter continuation takes the structural and deferred outputs separately.
See `UnitTest.ScopedMatchers` for proofs with irreducible and nested helpers.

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

@[expose] def Draft.make (m : Frame Graph .unit Γ) (o : Operation Γ)
    (c : Build Γ (many o.types.length)) : Draft :=
  ⟨Γ, m.wrap (.ret .input), o, Γ, .ret (.snd .input), c⟩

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
  let t := k .here Ref.weaken
  ⟨t.exports, .bind x t.checks, t.body⟩

@[expose] def Draft.withChecks (m : Frame Graph .unit Γ) (o : Operation Γ)
    (k : Ref (.pair o.info Γ) o.info → (∀ {δ}, Ref Γ δ → Ref (.pair o.info Γ) δ) →
      Tail (.pair o.info Γ) (many o.types.length)) : Draft :=
  let t := k .here Ref.weaken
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

@[expose] def lookup (α : Slot) : (Γ : Slot) → Nat → Option (Ref Γ α)
  | .pair β _, 0 => if h : β = α then some (h ▸ Ref.here) else none
  | .pair _ Γ, i+1 => (lookup α Γ i).map Ref.weaken
  | _, _ => none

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

@[expose] def root (code : OpCode) (inputs : List Value) (types : List Ty)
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

@[expose] def property (code : OpCode) (p : propertiesOf code := default) : CreateM (Property code) :=
  create fun _ _ => some (.prop code p)

@[expose] def createOp (code : OpCode) (inputs : List Value) (types : List Ty)
    (p : Property code) : CreateM (Var (many types.length)) :=
  create fun Γ n => do
    let some xs := resolve Γ n inputs | none
    let some ts := resolve Γ n types | none
    let some prop := p.read Γ n | none
    if h : ts.length = types.length then
      return h ▸ (Build.op code xs ts prop)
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
    let s' := { s with count := s.count + 1, pending := ⟨α, action⟩ :: s.pending }
    some ⟨Γ, s', .empty, result⟩⟩

/-- The root descriptor names the matched operation in the check phase.
Lookup verifies its opcode and gives no access to the root's results. -/
@[expose] def Root.info (r : Root) : Var (.pair .op (.prop r.code)) :=
  ⟨fun Γ c => do
    let base ← c.root
    (level (.pair .op (.prop r.code)) base).read Γ c⟩

@[expose] def Root.op (r : Root) : Var .op := r.info.fst
@[expose] def Root.properties (r : Root) : Property r.code := r.info.snd

/-- Unit inspectors act like ordinary do-statements. Metadata-producing
inspectors provide a reference for subsequent checks and creation. -/
@[expose, reducible] def InspectionResult : Meta.Shape H → Type 1
  | .unit => PUnit
  | .atom a => Var (Meta.slot (.atom a))
  | .cons a t => Var (Meta.slot (.cons a t))

@[expose] def inspectionResult : (s : Meta.Shape H) → Var (Meta.slot s) → InspectionResult s
  | .unit, _ => ⟨⟩
  | .atom _, v => v
  | .cons _ _, v => v

@[expose] def inspectOperation {O : Type} [s : IsMetadataTuple OpCode O] [AsOp α]
    (op : Var α) (f : IRContext OpCode → OperationPtr → Option s.shape.Values) :
    MatchM (InspectionResult s.shape) := do
  let v ← deferCheck (α := Meta.slot s.shape) fun Γ c =>
    (op.read Γ c).map fun r => .inspect (O := O) (AsOp.get r) f
  return inspectionResult s.shape v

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
    let t ← runChecks (.pair p.slot Γ) c.next ps
    return ⟨t.scope, t.state, ⟨fun k => .bind check (t.frame.wrap k)⟩, ⟨⟩⟩

@[expose] def reify (q : MatchM Rewrite) : Option Draft := do
  let a ← q.run .unit {}
  let c := a.state.cursor
  let some op := a.result.root.resolve a.scope c | none
  match a.state.pending with
  | [] => return Draft.make a.frame op (← finish a.result.body op.types.length a.scope c)
  | ps =>
    let start : Cursor := ⟨c.level + 1, some c.level⟩
    let t ← runChecks (.pair op.info a.scope) start ps.reverse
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

/-- Reify a closed helper once. It is polymorphic over the surrounding scope
and can be imported by either frontend. -/
@[expose] def matcher (q : MatchM (Var α)) (ok : ∀ Γ, (buildGraph q Γ).isSome = true := by intro; rfl)
    {Γ : Slot} : Graph Γ α :=
  (buildGraph q Γ).get (ok Γ)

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

/-- Return the structural and deferred exports separately. -/
@[expose] def mixedMatcherWith (q : MatchM (Var α × Var β))
    (ok : (buildMatcher q).isSome = true := by rfl') : Matcher α β :=
  (buildMatcher q).get ok

@[expose] def Var.unit : Var .unit := ⟨fun _ _ => some .unit⟩

/-- A matcher with guards or inspections and only structural exports. -/
@[expose] def mixedMatcher (q : MatchM (Var α))
    (ok : (buildMatcher (do return (← q, Var.unit))).isSome = true := by rfl') : Matcher α :=
  mixedMatcherWith (do return (← q, Var.unit)) ok

@[expose] def useMatcherWith (m : Matcher α β) : MatchM (Var α × Var β) := do
  let x ← useGraph m.start
  let y ← deferCheck fun Γ c => (x.snd.read Γ c).map m.finish
  return (x.fst, y)

@[expose] def useMatcher (m : Matcher α) : MatchM (Var α) := do
  return (← useMatcherWith m).1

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

@[expose] def root (code : OpCode) (inputs : List (Ref Γ .value)) (types : List (Ref Γ .type))
    (test : PropertyMatcher code := fun _ => true) : Operation Γ := ⟨code, inputs, types, test⟩

@[expose] def operation (code : OpCode) (inputs : List (Ref Γ .value)) (types : List (Ref Γ .type))
    (test : PropertyMatcher code := fun _ => true) :
    Graph Γ (.pair (.pair .op (.prop code)) (many types.length)) :=
  Match.op (root code inputs types test)

abbrev property {Γ : Slot} := @Build.prop Γ
abbrev createOp {Γ : Slot} := @Build.op Γ
abbrev native {Γ : Slot} := @Build.native Γ

@[expose] def push (m : Frame Graph .unit Γ) (x : Graph Γ α)
    (body : Frame Graph .unit (.pair α Γ) → Ref (.pair α Γ) α →
      (∀ {δ}, Ref Γ δ → Ref (.pair α Γ) δ) → Draft) : Draft :=
  body (m.thenDo (frameMatch x)) .here Ref.weaken

end Direct
end
end Veir.Puddle.Scoped.Program
