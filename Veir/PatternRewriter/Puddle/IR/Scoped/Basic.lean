module

public import Veir.PatternRewriter.Puddle.Definitions

/-!
# Scoped Puddle Patterns

A scoped Puddle pattern describes how to match a graph of operations and replace
its root with multiple new operations. Each program's type records which bindings it can
read and the shape of its result. This lets Lean check several properties of a rewrite as
it is defined.

* A reference can only select bindings in scope and must have the expected shape.
* During matching, only the structural phase can introduce SSA bindings. Deferred
  checks can inspect matched operations and compute metadata.
* The replacement must return exactly one SSA value per result of the root.

This also allows the definition of reusable `Matcher` patterns that can be called from
other patterns. This is useful for matching common subgraphs without exposing their internal
bindings to the caller.
-/

namespace Veir.Puddle.Scoped

public section

/-! ## Shapes and references -/

/-- The shape of a binding, a result or a whole scope. -/
inductive Shape where
  /-- A unit value, representing no value. -/
  | unit
  /-- A VeIR type. -/
  | type
  /-- The property of an operation with a given opcode. -/
  | prop (code : OpCode)
  /-- An operation. -/
  | op
  /-- An SSA value. -/
  | value
  /-- A pair of shapes. -/
  | pair (a b : Shape)
deriving Inhabited

instance : Coe Unit Shape where
  coe _ := .unit

instance : Coe (Shape × Shape) Shape where
  coe := fun (a, b) => .pair a b

/-- A shape of exactly `n` SSA values. -/
@[expose, reducible]
def many : Nat → Shape
  | 0 => .unit
  | n + 1 => .pair .value (many n)

/--
A `Ref Γ α` describes how to obtain a result of shape `α` from the bindings
in a scope of shape `Γ`. The reference records which bindings to use. Their
actual values are supplied when the pattern runs.
-/
inductive Ref : Shape → Shape → Type where
  | input : Ref Γ Γ
  | unit : Ref Γ .unit
  | pair (x : Ref Γ α) (y : Ref Γ β) : Ref Γ (.pair α β)
  | fst (x : Ref Γ (.pair α β)) : Ref Γ α
  | snd (x : Ref Γ (.pair α β)) : Ref Γ β

/--
Adapt a reference to a scope extended with a new binding.
The reference still selects the same values, ignoring the new binding.
-/
@[expose]
def Ref.weaken {Γ α β : Shape} : Ref Γ α → Ref (.pair β Γ) α
  | .input => .snd .input
  | .unit => .unit
  | .pair x y => .pair x.weaken y.weaken
  | .fst x => .fst x.weaken
  | .snd x => .snd x.weaken

/-- Select a value in a tuple of values by its index. -/
@[expose]
def Ref.get : {n : Nat} → Ref Γ (many n) → Fin n → Ref Γ .value
  | _+1, xs, ⟨0, _⟩ => .fst xs
  | _+1, xs, ⟨i+1, h⟩ => get (.snd xs) ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Translate a Puddle metadata shape into a Puddle scope shape. -/
@[expose, reducible]
def _root_.Veir.Puddle.MetadataTuple.Shape.toScopedShape :
    MetadataTuple.Shape OpCode H → Scoped.Shape
  | .unit => .unit
  | .atom .type => .type
  | .atom (.property c) => .prop c
  | .cons .type t => .pair .type t.toScopedShape
  | .cons (.property c) t => .pair (.prop c) t.toScopedShape

/-! ## Operation patterns -/

/-- A pattern for matching an operation. -/
structure OperationPattern (Γ : Shape) where
  /-- The opcode to match. -/
  code : OpCode
  /-- One reference per operand, in operand order. Repeating a reference
  requires the corresponding operands to be the same SSA value. -/
  operands : List (Ref Γ .value)
  /-- One type reference per result, in result order. -/
  resultTypes : List (Ref Γ .type)
  /-- A predicate on the operation's properties. By default, all properties are accepted. -/
  propPred : PropertyMatcher code := fun _ => true

/-- A root operation exposes its identity and properties. Deferred checks can
inspect its SSA results, but the replacement cannot refer to those results
directly as operands of newly created operations. -/
abbrev OperationPattern.rootOutputs (o : OperationPattern Γ) :=
  Shape.pair .op (.prop o.code)

/-- A non-root operation exposes its identity, properties, and SSA results. -/
abbrev OperationPattern.nonRootOutputs (o : OperationPattern Γ) :=
  Shape.pair o.rootOutputs (many o.resultTypes.length)

/-! ## Matching programs -/

/--
The structural phase matches the graph of operations and values. The deferred phase
runs guards and inspections on the matched bindings.
-/
inductive MatchPhase where
  | structural
  | deferred

/--
A `MatchProg g Γ α` describes a fragment of a pattern's matching program.
It can refer to bindings in the input scope `Γ` and, on success, returns
a result of shape `α`. The phase `g` determines which instructions are available.

* `MatchProg .structural Γ α` describes the graph of operations and values to match.
* `MatchProg .deferred Γ α` runs guards and inspections after the graph has matched.

Both phases use `bind`, `scope` and `ret` to control which bindings are visible.
-/
inductive MatchProg : MatchPhase → Shape → Shape → Type 1 where
  /-- Match a type that satisfies `pred`. By default, any type matches. -/
  | type (pred : TypeMatcher := fun _ => true) : MatchProg .structural Γ .type
  /-- Match an SSA value of type `ty`. -/
  | value (ty : Ref Γ .type) : MatchProg .structural Γ .value
  /-- Match a non-root operation given `constraints`. -/
  | op (constraints : OperationPattern Γ) : MatchProg .structural Γ constraints.nonRootOutputs
  /-- Apply `pred` to the metadata selected by `xs`.
  Return the empty bundle on success and reject the match on failure. -/
  | guard {I : Type} [s : IsMetadataTuple OpCode I] (xs : Ref Γ s.shape.toScopedShape)
      (pred : s.shape.Values → Bool) : MatchProg .deferred Γ .unit
  /-- Inspect the matched operation `op` in the IR context. Returning `none` from
  `f` rejects the match. On success, only the returned metadata is bound, even
  if `f` inspected the operation's SSA results. -/
  | inspect {O : Type} [s : IsMetadataTuple OpCode O] (op : Ref Γ .op)
      (f : IRContext OpCode → OperationPtr → Option s.shape.Values) :
      MatchProg .deferred Γ s.shape.toScopedShape
  /-- Give `body` access only to the bindings selected by `args` and return its result. -/
  | scope (args : Ref Γ δ) (body : MatchProg g δ α) : MatchProg g Γ α
  /-- Return the bindings selected by `value` without performing another check. -/
  | ret (value : Ref Γ α) : MatchProg g Γ α
  /-- Make the result of `first` available to `body` and return the result of `body`. -/
  | bind (first : MatchProg g Γ α) (body : MatchProg g (.pair α Γ) β) : MatchProg g Γ β

/-- Match a type attribute of type `A` and apply `pred` to the cast attribute. -/
@[expose, inline]
def MatchProg.typeOf (A : Type) [IsTypeAttr A] (pred : A → Bool := fun _ => true) :
    MatchProg .structural Γ .type :=
  .type fun t => ((t.cast? A).map pred).getD false

/-! ## Creation programs -/

/--
A `BuildProg Γ α` describes a fragment of a program builder. It can read
bindings from the input scope `Γ` and returns a result of shape `α`. It can
only change the IR by creating a sequence of new operations. Multiple
instructions can be combined into a single `BuildProg` using `bind`.
-/
inductive BuildProg : Shape → Shape → Type 1 where
  /-- Return the type `ty`. -/
  | type (ty : TypeAttr) : BuildProg Γ .type
  /-- Return the properties `p` for opcode `c`. -/
  | prop (c : OpCode) (p : propertiesOf c) : BuildProg Γ (.prop c)
  /-- Apply the pure function `f` to the types and properties selected by `xs`.
  Return the computed metadata on success. If `f` returns `none`, the builder fails
  and the IR is invalidated. -/
  | native {I O : Type} [s : IsMetadataTuple OpCode I] [t : IsMetadataTuple OpCode O]
      (xs : Ref Γ s.shape.toScopedShape) (f : s.shape.Values → Option t.shape.Values) :
      BuildProg Γ t.shape.toScopedShape
  /-- Create an operation with opcode `c`, operands `xs`, result types `ts` and
  properties `p`. Return its SSA results in the order given by `ts`. -/
  | op (c : OpCode) (xs : List (Ref Γ .value)) (ts : List (Ref Γ .type))
      (p : Ref Γ (.prop c)) : BuildProg Γ (many ts.length)
  /-- Return `value`. -/
  | ret (value : Ref Γ α) : BuildProg Γ α
  /-- Run `first`, extend the scope with its result, then run `body` and return its result.
  In `body`, `.fst .input` selects the new binding and `.snd .input` selects the original scope. -/
  | bind (first : BuildProg Γ α) (body : BuildProg (.pair α Γ) β) : BuildProg Γ β

/-! ## Rewrite patterns -/

/--
A Puddle scoped pattern.

It consists of 4 distinct phases:
* `root` matches the root operation.
* `graph` matches the graph of operations and values from the operands of the root operation.
* `checks` runs guards and additional checks on the matched DAG, without matching new operations.
* `create` builds the replacement graph, returning one value per root result.
-/
structure Pattern (Γ Δ : Shape) where
  /-- Describe the types, SSA values and producers to match, in binding order.
  The program starts with an empty scope and exports the bindings in `Γ`
  for use by `root` and `checks`. -/
  graph : MatchProg .structural .unit Γ
  /-- Describe the root operation that will be replaced. Its operands and result types refer to
  bindings in `Γ`. Matching starts here and follows operands back to their producers. -/
  root : OperationPattern Γ
  /-- Run guards and inspections after the graph matches. The input pairs the root's identity and
  properties with the graph exports. Return the bindings in `Δ` that `create` may use. -/
  checks : MatchProg .deferred (.pair root.rootOutputs Γ) Δ
  /-- Build the replacement from `Δ`. Return one SSA value per root result, in order,
  using existing values or results of newly created operations. For a zero-result
  root, return the empty bundle to erase the root. -/
  create : BuildProg Δ (many root.resultTypes.length)

/-- Bundles a `Veir.Puddle.Scoped.Pattern` pattern with its inferred scopes. -/
structure PatternDef where
  /-- The scope returned by the structural matcher. -/
  scope : Shape
  /-- The scope returned by the matcher after additional non-structural checks. -/
  exports : Shape
  /-- The pattern itself. -/
  rule : Pattern scope exports

/-! ## Reusable matchers -/

/--
A reusable matcher for a subgraph. The caller supplies bindings of shape `ι`.
Use `.unit` for a matcher with no inputs. The matcher exposes `α` after structural
matching and `β` after deferred checks, keeping its other bindings private.
-/
structure Matcher (ι α : Shape) (β : Shape := .unit) where
  /-- The bindings retained for deferred checks, including any inputs they need. -/
  locals : Shape
  /-- Match using only the supplied inputs and return the public result and private bindings. -/
  graph : MatchProg .structural ι (.pair α locals)
  /-- Run deferred checks on the private bindings. -/
  checks : MatchProg .deferred locals β

/-- Retain the helper name in both phases until proof preparation. -/
@[expose, irreducible] def Matcher.start (m : Matcher ι α β) (args : Ref Γ ι) :
    MatchProg .structural Γ (.pair α m.locals) :=
  .scope args m.graph

@[expose, irreducible] def Matcher.finish (m : Matcher ι α β) (args : Ref Γ m.locals) :
    MatchProg .deferred Γ β :=
  .scope args m.checks

end
end Veir.Puddle.Scoped
