module

public import Veir.PatternRewriter.Puddle.Scoped
public import Veir.PatternRewriter.Puddle.Builders
public import Veir.Interpreter.RuntimeValue.Basic

/-!
# Scoped Puddle programs with symbolic metadata

A rule consists of a graph, one root, optional checks and a creation program.
The graph is written in binding order. The executor visits it backwards from
the root, then runs the checks in their original order. Only checks can inspect
operations. Neither inspection nor native computation can introduce SSA values.

The exact-type frontend in `ScopedIR` uses a stronger index for fixed signatures.
Here types can be unknown until match time. We index replacement bundles by arity
and keep the concrete type of each symbolic value in the proof environment.
-/

public section

/-- Normalize matcher predicates and creation bindings before interpreting CTrees. -/
register_simp_attr puddle_match

end

namespace Veir.Puddle.Scoped.Program

public section

inductive Slot where
  | unit
  | type
  | prop (code : OpCode)
  | op
  | value
  | pair (a b : Slot)

inductive Mode where
  | handles
  | symbolic
  | runtime

@[expose, reducible]
def Slot.Env (m : Mode) : Slot → Type
  | .unit => Unit
  | .type => match m with
    | .handles => Handle OpCode .type
    | .symbolic | .runtime => TypeAttr
  | .prop c => match m with
    | .handles => Handle OpCode (.prop c)
    | .symbolic | .runtime => propertiesOf c
  | .op => match m with
    | .handles => Handle OpCode .op
    | .symbolic => Unit
    | .runtime => OperationPtr
  | .value => match m with
    | .handles => Handle OpCode .value
    | .symbolic => RuntimeValue × TypeAttr
    | .runtime => ValuePtr
  | .pair a b => a.Env m × b.Env m

abbrev Slot.H (s : Slot) := s.Env .handles
abbrev Slot.V (s : Slot) := s.Env .symbolic
abbrev Slot.R (s : Slot) := s.Env .runtime

inductive Ref : Slot → Slot → Type where
  | input : Ref Γ Γ
  | unit : Ref Γ .unit
  | here : Ref (.pair α Γ) α
  | weaken (x : Ref Γ α) : Ref (.pair β Γ) α
  | pair (x : Ref Γ α) (y : Ref Γ β) : Ref Γ (.pair α β)
  | fst (x : Ref Γ (.pair α β)) : Ref Γ α
  | snd (x : Ref Γ (.pair α β)) : Ref Γ β

@[expose, puddle]
def Ref.eval {Γ α : Slot} {m : Mode} (env : Γ.Env m) : Ref Γ α → α.Env m
  | .input => env
  | .unit => ()
  | .here => env.1
  | .weaken x => x.eval env.2
  | .pair x y => (x.eval env, y.eval env)
  | .fst x => (x.eval env).1
  | .snd x => (x.eval env).2

@[expose, reducible]
def many : Nat → Slot
  | 0 => .unit
  | n + 1 => .pair .value (many n)

@[expose, puddle]
def flatten {m : Mode} : (n : Nat) → (many n).Env m → List (Slot.value.Env m)
  | 0, _ => []
  | n + 1, vs => vs.1 :: flatten n vs.2

@[expose]
def fresh : Nat → (n : Nat) → (many n).H
  | _, 0 => ()
  | i, n + 1 => (⟨i⟩, fresh (i+1) n)

theorem fresh_length (i n : Nat) : (flatten n (fresh i n)).length = n := by
  induction n generalizing i <;> simp_all [flatten, fresh]

namespace Meta

abbrev Shape := MetadataTuple.Shape OpCode

@[expose, reducible]
def slot : Shape H → Slot
  | .unit => .unit
  | .atom .type => .type
  | .atom (.property c) => .prop c
  | .cons .type t => .pair .type (slot t)
  | .cons (.property c) t => .pair (.prop c) (slot t)

@[expose]
def handles : (s : Shape H) → (slot s).H → H
  | .unit, _ => ()
  | .atom .type, x => x
  | .atom (.property _), x => x
  | .cons .type t, x => (x.1, handles t x.2)
  | .cons (.property _) t, x => (x.1, handles t x.2)

@[expose, puddle]
def values : (s : Shape H) → (slot s).V → s.Values
  | .unit, _ => ()
  | .atom .type, x => x
  | .atom (.property _), x => x
  | .cons .type t, x => (x.1, values t x.2)
  | .cons (.property _) t, x => (x.1, values t x.2)

@[expose, puddle]
def unpack : (s : Shape H) → s.Values → (slot s).V
  | .unit, _ => ()
  | .atom .type, x => x
  | .atom (.property _), x => x
  | .cons .type t, x => (x.1, unpack t x.2)
  | .cons (.property _) t, x => (x.1, unpack t x.2)

@[expose]
def alloc : (s : Shape H) → Nat → (slot s).H × Nat
  | .unit, n => ((), n)
  | .atom .type, n => (⟨n⟩, n+1)
  | .atom (.property _), n => (⟨n⟩, n+1)
  | .cons .type t, n =>
    let (x, m) := alloc t (n+1)
    ((⟨n⟩, x), m)
  | .cons (.property _) t, n =>
    let (x, m) := alloc t (n+1)
    ((⟨n⟩, x), m)

end Meta

structure Operation (Γ : Slot) where
  code : OpCode
  inputs : List (Ref Γ .value)
  types : List (Ref Γ .type)
  test : PropertyMatcher code := fun _ => true

abbrev Operation.info (o : Operation Γ) := Slot.pair .op (.prop o.code)
/-- A non-root operation exposes its identity, property and all result values. -/
abbrev Operation.outputs (o : Operation Γ) := Slot.pair o.info (many o.types.length)

/-- Select a result by index without inspecting the other results. -/
@[expose, puddle]
def Ref.get : {n : Nat} → Ref Γ (many n) → Fin n → Ref Γ .value
  | _+1, xs, ⟨0, _⟩ => .fst xs
  | _+1, xs, ⟨i+1, h⟩ => get (.snd xs) ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Guards cannot introduce SSA values or affect the graph's structure. -/
inductive Match : Bool → Slot → Slot → Type 1 where
  | type (test : TypeMatcher := fun _ => true) : Match false Γ .type
  | value (ty : Ref Γ .type) : Match false Γ .value
  | op (o : Operation Γ) : Match false Γ o.outputs
  | guard {I : Type} [s : IsMetadataTuple OpCode I] (xs : Ref Γ (Meta.slot s.shape))
      (test : s.shape.Values → Bool) : Match true Γ .unit
  | inspect {O : Type} [s : IsMetadataTuple OpCode O] (op : Ref Γ .op)
      (f : IRContext OpCode → OperationPtr → Option s.shape.Values) :
      Match true Γ (Meta.slot s.shape)
  /-- Run a fragment in precisely the scope selected by the caller. -/
  | scope (input : Ref Γ δ) (body : Match g δ α) : Match g Γ α
  | ret (value : Ref Γ α) : Match g Γ α
  | bind (first : Match g Γ α) (body : Match g (.pair α Γ) β) : Match g Γ β

@[expose, inline]
def Match.attr (A : Type) [IsTypeAttr A] (test : A → Bool := fun _ => true) : Match false Γ .type :=
  .type fun t => ((t.cast? A).map test).getD false

abbrev Graph := Match false
abbrev Checks := Match true

-- Use the same projections as the monadic builder. For example, references
-- to the second and third bindings share the projection to the first tail.
@[expose, puddle]
def Ref.lift : Ref Γ α → Ref (.pair β Γ) α
  | .input => .snd .input
  | .fst x => .fst x.lift
  | .snd x => .snd x.lift
  | x => .weaken x

@[expose, inline, puddle]
def Match.letIn (first : Match g Γ α)
    (body : Ref (.pair α Γ) α → (∀ {δ}, Ref Γ δ → Ref (.pair α Γ) δ) → Match g (.pair α Γ) β) :
    Match g Γ β := .bind first (body (.fst .input) Ref.lift)

inductive Build : Slot → Slot → Type 1 where
  | type (ty : TypeAttr) : Build Γ .type
  | prop (c : OpCode) (p : propertiesOf c) : Build Γ (.prop c)
  | native {I O : Type} [s : IsMetadataTuple OpCode I] [t : IsMetadataTuple OpCode O]
      (xs : Ref Γ (Meta.slot s.shape)) (f : s.shape.Values → Option t.shape.Values) :
      Build Γ (Meta.slot t.shape)
  | op (c : OpCode) (xs : List (Ref Γ .value)) (ts : List (Ref Γ .type))
      (p : Ref Γ (.prop c)) : Build Γ (many ts.length)
  | ret (value : Ref Γ α) : Build Γ α
  | bind (first : Build Γ α) (body : Build (.pair α Γ) β) : Build Γ β

@[expose, inline, puddle]
def Build.letIn (first : Build Γ α)
    (body : Ref (.pair α Γ) α → (∀ {δ}, Ref Γ δ → Ref (.pair α Γ) δ) → Build (.pair α Γ) β) :
    Build Γ β := .bind first (body (.fst .input) Ref.lift)

structure Fragment (D : Type 1) (α : Slot) where
  out : α.H
  next : Nat
  decls : List D

@[expose]
def Operation.decl (o : Operation Γ) (env : Γ.H) (n : Nat) : MatchDecl OpCode :=
  .operation o.code (o.inputs.map (·.eval env)).toArray (o.types.map (·.eval env)).toArray
    o.test ⟨n+1⟩ ⟨n⟩ (flatten o.types.length (fresh (n+2) o.types.length)).toArray
    (by simp only [List.size_toArray, List.length_map]; exact fresh_length _ _)

@[expose]
def Match.lower (env : Γ.H) (n : Nat) : Match g Γ α → Fragment (MatchDecl OpCode) α
  | .type test => ⟨⟨n⟩, n+1, [.type test ⟨n⟩]⟩
  | .value ty => ⟨⟨n⟩, n+1, [.value (ty.eval env) ⟨n⟩]⟩
  | .op o => ⟨((⟨n⟩, ⟨n+1⟩), fresh (n+2) o.types.length), n+2+o.types.length, [o.decl env n]⟩
  | .guard (s := s) xs test => ⟨(), n, [.applyNative (Meta.handles s.shape (xs.eval env)) test]⟩
  | .inspect (s := s) source f =>
    let (x, m) := Meta.alloc s.shape n
    ⟨x, m, [.inspectOperation (source.eval env) f (Meta.handles s.shape x)]⟩
  | .scope input body => body.lower (input.eval env) n
  | .ret r => ⟨r.eval env, n, []⟩
  | .bind first body =>
    let x := first.lower env n
    let y := body.lower (x.out, env) x.next
    ⟨y.out, y.next, x.decls ++ y.decls⟩

@[expose]
def Build.lower (env : Γ.H) (n : Nat) : Build Γ α → Fragment (CreateDecl OpCode) α
  | .type ty => ⟨⟨n⟩, n+1, [.type ty ⟨n⟩]⟩
  | .prop c p => ⟨⟨n⟩, n+1, [.property c p ⟨n⟩]⟩
  | .native (s := s) (t := t) xs f =>
    let (y, m) := Meta.alloc t.shape n
    ⟨y, m, [.applyNative (Meta.handles s.shape (xs.eval env)) f (Meta.handles t.shape y)]⟩
  | .op c xs ts p =>
    let ys := fresh (n+1) ts.length
    ⟨ys, n+1+ts.length, [.operation c (xs.map (·.eval env)).toArray (ts.map (·.eval env)).toArray
      (p.eval env) ⟨n⟩ (flatten ts.length ys).toArray]⟩
  | .ret r => ⟨r.eval env, n, []⟩
  | .bind first body =>
    let x := first.lower env n
    let y := body.lower (x.out, env) x.next
    ⟨y.out, y.next, x.decls ++ y.decls⟩

/-- Track the handles discovered by the reverse walk from the root. A producer
must have at least one previously discovered result. In particular an inspector
cannot make a disconnected operation available to the rewrite. The bit set is
used only when constructing a rule, never during execution. -/
@[expose]
def anchored : Nat → List (MatchDecl OpCode) → Bool
  | _, [] => true
  | known, .type _ t :: ds => known.testBit t.id && anchored known ds
  | known, .value t x :: ds =>
    known.testBit x.id && anchored (known ||| (1 <<< t.id)) ds
  | known, .operation _ xs ts _ _ _ ys _ :: ds =>
    ys.toList.any (fun y => known.testBit y.id) &&
      anchored (ts.toList.foldl (fun k t => k ||| (1 <<< t.id))
        (xs.toList.foldl (fun k x => k ||| (1 <<< x.id)) known)) ds
  | _, _ => false

@[expose]
def connected (graph : Graph .unit Γ) (root : Operation Γ) : Bool :=
  let x := graph.lower () 0
  let known := root.inputs.foldl (fun k v => k ||| (1 <<< (v.eval x.out).id)) 0
  let known := root.types.foldl (fun k t => k ||| (1 <<< (t.eval x.out).id)) known
  anchored known x.decls.reverse

/-- The root's own results never enter the scope. -/
structure Rule (Γ Δ : Slot) where
  /-- Exports are the scope of the root operation's operands and result types. -/
  graph : Graph .unit Γ
  root : Operation Γ
  /-- The first input is the root operation and its property, followed by graph exports.
  Use `.ret (.snd .input)` to pass graph exports straight through. -/
  checks : Checks (.pair root.info Γ) Δ
  /-- Return one value per root result. An empty bundle erases a zero-result root. -/
  create : Build Δ (many root.types.length)
  reachable : connected graph root = true := by first | rfl | decide +kernel +revert

@[expose]
def Rule.lower (r : Rule Γ Δ) : Pattern OpCode :=
  let x := r.graph.lower () 0
  let y := r.checks.lower ((⟨x.next⟩, ⟨x.next+1⟩), x.out) (x.next+2+r.root.types.length)
  let z := r.create.lower y.out y.next
  ⟨Unit, ⟨⟨x.next⟩, r.root.decl x.out x.next :: (x.decls.reverse ++ y.decls), y.next, ()⟩,
    Unit, ⟨z.decls, z.next, ()⟩, ⟨(flatten r.root.types.length z.out).toArray⟩⟩

end
end Veir.Puddle.Scoped.Program
