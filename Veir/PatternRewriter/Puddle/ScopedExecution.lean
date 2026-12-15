module

public import Veir.PatternRewriter.Puddle.ScopedBuilders
public import Veir.PatternRewriter.Basic

/-! # Direct execution of scoped rules

Compile the structural matcher once, in two passes. First name the leaves of
the scoped graph, collecting actions in reverse binding order. Then walk from
the root, resolving each name to a concrete operand or result position. Only
operation pointers need storage during the walk. Repeated occurrences become
equality tests, including when two different consumers constrain one producer.

Checks and creation run in source order. Compile a pattern once with
`let e := pattern.compileDirect`, then use `e.run` as a `RewritePattern`.
For matching alone use `e.matchRoot ctx.raw root`. The captures are private
to the compiled rule and include the context in which they were obtained.

This is an opt-in alternative to `pattern.lower.compile`. The two execution
paths are compared in tests, but their equivalence has not been proved.
-/

namespace Veir.Puddle.Scoped.Program

namespace Execution

abbrev Context := IRContext OpCode
abbrev Ops := Array OperationPtr

/-- Both value variables and type variables have a representative SSA value. -/
inductive Source where
  | operand (op index : Nat)
  | result (op index : Nat)

@[inline] def Source.read (ctx : Context) (ops : Ops) : Source → ValuePtr
  | .operand op i => ops[op]!.getOperand! ctx i
  | .result op i => ops[op]!.getResult i

abbrev Step := Context → Ops → Option Ops

structure Plan where
  origins : Std.HashMap Nat Source := {}
  steps : Array Step := #[]

abbrev Planner := StateT Plan Option

def emit (step : Step) : Planner Unit :=
  modify fun p => { p with steps := p.steps.push step }

def bindType (id : Nat) (src : Source) : Planner Unit := do
  if let some prev := (← get).origins[id]? then
    emit fun ctx ops => do
      guard ((prev.read ctx ops).getType! ctx = (src.read ctx ops).getType! ctx)
      return ops
  else
    modify fun p => { p with origins := p.origins.insert id src }

def bindValue (id : Nat) (src : Source) : Planner Unit := do
  if let some prev := (← get).origins[id]? then
    emit fun ctx ops => do
      guard (prev.read ctx ops = src.read ctx ops)
      return ops
  else
    modify fun p => { p with origins := p.origins.insert id src }

def origin (id : Nat) : Planner Source := do
  let some src := (← get).origins[id]? | failure
  return src

/-- Arity checks precede every indexed read, including reads of sibling results. -/
def accepts (code : OpCode) (inputs results : Nat) (test : PropertyMatcher code)
    (op : Veir.Operation OpCode) (h : op.opType = code) : Bool :=
  op.operands.size == inputs && op.results.size == results && test (h ▸ op.properties)

def ports (id : Nat) (inputs types : List Nat) : Planner Unit := do
  for t in types, i in [:types.length] do bindType t (.result id i)
  for x in inputs, i in [:inputs.length] do bindValue x (.operand id i)

/-- Follow the first result constrained by a consumer. Check the result index
even for the anchor, and check all other previously constrained results too. -/
def producer (id first : Nat) (code : OpCode) (test : PropertyMatcher code)
    (inputs types : List Nat) : Planner Unit := do
  let count := types.length
  let known := (← get).origins
  let some i := (List.range count).find? (fun i => known.contains (first + i))
    | failure
  let src ← origin (first + i)
  let check := accepts code inputs.length count test
  emit fun ctx ops => do
    let .opResult r := src.read ctx ops | none
    guard (r.index == i)
    let op := ctx.operations[r.op]!
    if h : op.opType = code then
      guard (check op h)
      return ops.set! id r.op
    else none
  for j in [:count] do
    if j != i then bindValue (first + j) (.result id j)
  ports id inputs types

/-- The compile-time names for values and types share one counter (`next`).
Operation indices address the run-time array. Properties use the same index
as their operation, so no separate storage is needed for them. -/
structure Layout where
  next : Nat := 0
  ops : Nat := 0
  actions : List (Planner Unit) := []

def schedule (env : Γ.H) : Graph Γ α → StateM Layout α.H
  | .type test => do
    let s ← get
    let n := s.next
    let action : Planner Unit := do
      let src ← origin n
      emit fun ctx ops => do
        guard (test ((src.read ctx ops).getType! ctx))
        return ops
    set { s with next := n+1, actions := action :: s.actions }
    return ⟨n⟩
  | .value ty => do
    let s ← get
    let n := s.next
    let t := (ty.eval env).id
    let action : Planner Unit := do bindType t (← origin n)
    set { s with next := n+1, actions := action :: s.actions }
    return ⟨n⟩
  | .op o => do
    let s ← get
    let action := producer s.ops s.next o.code o.test
      (o.inputs.map fun r => (r.eval env).id) (o.types.map fun r => (r.eval env).id)
    set (⟨s.next + o.types.length, s.ops + 1, action :: s.actions⟩ : Layout)
    return ((⟨s.ops⟩, ⟨s.ops⟩), fresh s.next o.types.length)
  | .scope input body => schedule (input.eval env) body
  | .ret r => pure (r.eval env)
  | .bind first body => do
    let x ← schedule env first
    schedule (x, env) body

/-- A pair of projections can be split at compile time, without ever loading
the unused half of the pair. A leaf reads from the run-time captures σ. -/
inductive View (σ : Type) : Slot → Type where
  | read (get : σ → α.R) : View σ α
  | pair (x : View σ α) (y : View σ β) : View σ (.pair α β)

namespace View

def load : View σ α → σ → α.R
  | .read f => f
  | .pair x y =>
    let l := x.load
    let r := y.load
    fun s => (l s, r s)

def map (f : τ → σ) : View σ α → View τ α
  | .read get => .read (get ∘ f)
  | .pair x y => .pair (x.map f) (y.map f)

def left : View σ (.pair α β) → View σ α
  | .pair x _ => x
  | .read f => .read fun s => (f s).1

def right : View σ (.pair α β) → View σ β
  | .pair _ y => y
  | .read f => .read fun s => (f s).2

def select (env : View σ Γ) : Ref Γ α → View σ α
  | .input => env
  | .unit => .read fun _ => ()
  | .here => env.left
  | .weaken r => env.right.select r
  | .pair x y => .pair (env.select x) (env.select y)
  | .fst r => (env.select r).left
  | .snd r => (env.select r).right

end View

abbrev Captures := Context × Ops

def reader : (s : Slot) → s.H → Planner (View Captures s)
  | .unit, _ => pure (.read fun _ => ())
  | .op, x => pure (.read fun (_, ops) => ops[x.id]!)
  | .prop c, x => pure (.read fun (ctx, ops) => ops[x.id]!.getProperties! ctx c)
  | .value, x => do
    let src ← origin x.id
    return .read fun (ctx, ops) => src.read ctx ops
  | .type, x => do
    let src ← origin x.id
    return .read fun (ctx, ops) => (src.read ctx ops).getType! ctx
  | .pair a b, (x, y) => do
    return .pair (← reader a x) (← reader b y)

def metadata : (s : Meta.Shape H) → (Meta.slot s).R → s.Values
  | .unit, _ => ()
  | .atom .type, x => x
  | .atom (.property _), x => x
  | .cons .type t, x => (x.1, metadata t x.2)
  | .cons (.property _) t, x => (x.1, metadata t x.2)

def unpack : (s : Meta.Shape H) → s.Values → (Meta.slot s).R
  | .unit, _ => ()
  | .atom .type, x => x
  | .atom (.property _), x => x
  | .cons .type t, x => (x.1, unpack t x.2)
  | .cons (.property _) t, x => (x.1, unpack t x.2)

/-- Only inspections extend the captures. Scope changes, helper returns and
tupling simply redirect the projections used by later instructions. -/
structure Checked (σ : Type) (α : Slot) where
  Output : Type
  run : Context → σ → Option Output
  previous : Output → σ
  out : View Output α

def checks (env : View σ Γ) : Checks Γ α → Checked σ α
  | .guard (s := s) xs test =>
    let read := (env.select xs).load
    ⟨σ, fun _ x => if test (metadata s.shape (read x)) then some x else none,
      id, .read fun _ => ()⟩
  | .inspect (s := s) op f =>
    let read := (env.select op).load
    ⟨(Meta.slot s.shape).R × σ, fun ctx x => do
      return (unpack s.shape (← f ctx (read x)), x), Prod.snd, .read Prod.fst⟩
  | .scope input body => checks (env.select input) body
  | .ret r => ⟨σ, fun _ x => some x, id, env.select r⟩
  | .bind first body =>
    let a := checks env first
    let b := checks (.pair a.out (env.map a.previous)) body
    ⟨b.Output, fun ctx x => (a.run ctx x).bind (b.run ctx), a.previous ∘ b.previous, b.out⟩

def results (op : OperationPtr) : (n : Nat) → Nat → (many n).R
  | 0, _ => ()
  | n+1, i => ((op.getResult i : ValuePtr), results op n (i+1))

abbrev State := WfIRContext OpCode × Ops

-- Keep the closure in a structure and keep bind and finish out of line.
-- Otherwise Lean can delay compiling the projections until each application.
structure Creation (σ : Type) (α : Slot) where
  run : σ → State → Option (State × α.R)

@[noinline] def Creation.bind (first : Creation σ α) (body : Creation (α.R × σ) β) :
    Creation σ β :=
  ⟨fun x st => do
    let (st, y) ← first.run x st
    body.run (y, x) st⟩

@[noinline] def Creation.finish (n : Nat) (build : Creation σ (many n))
    (ctx : WfIRContext OpCode) (x : σ) : Option (WfIRContext OpCode × Ops × Array ValuePtr) := do
  let ((ctx, ops), vs) ← build.run x (ctx, #[])
  return (ctx, ops, (flatten n vs).toArray)

def create (env : View σ Γ) : Build Γ α → Creation σ α
  | .type ty => ⟨fun _ st => some (st, ty)⟩
  | .prop _ p => ⟨fun _ st => some (st, p)⟩
  | .native (s := s) (t := t) xs f =>
    let read := (env.select xs).load
    ⟨fun x st => do
      let y ← f (metadata s.shape (read x))
      return (st, unpack t.shape y)⟩
  | .op c xs ts p =>
    let values := (xs.map fun x => (env.select x).load).toArray
    let types := (ts.map fun t => (env.select t).load).toArray
    let prop := (env.select p).load
    let count := ts.length
    ⟨fun x (ctx, ops) => do
      let vs := values.map (· x)
      if h : ∀ v ∈ vs, v.InBounds ctx.raw then
        let (ctx, op) ← WfRewriter.createOp ctx c (types.map (· x)) vs #[] #[] (prop x) none h
        return ((ctx, ops.push op), results op count 0)
      else none⟩
  | .ret r =>
    let read := (env.select r).load
    ⟨fun x st => some (st, read x)⟩
  | .bind (α := a) first body =>
    let start := create env first
    let next := create (View.pair (.read Prod.fst) (env.map (Prod.snd (α := a.R)))) body
    start.bind next

end Execution

public section

/-- A compiled matcher and the creation program consuming its private captures. -/
structure Executable where
  code : OpCode
  Captured : Type
  private visit : IRContext OpCode → OperationPtr →
    (op : Veir.Operation OpCode) → op.opType = code → Option Captured
  private rewrite : WfIRContext OpCode → Captured →
    Option (WfIRContext OpCode × Array OperationPtr × Array ValuePtr)

/-- Reject unrelated opcodes before entering the compiled matcher. -/
@[inline] def Executable.matchRoot (e : Executable) (ctx : IRContext OpCode)
    (root : OperationPtr) : Option e.Captured :=
  let op := ctx.operations[root]!
  if h : op.opType = e.code then e.visit ctx root op h else none

/-- A rejected match leaves the input unchanged. Failure after matching is fatal. -/
def Executable.interpret (e : Executable) : LocalRewritePattern OpCode := fun ctx op => do
  let some env := e.matchRoot ctx.raw op | return (ctx, none)
  let (ctx, ops, vs) ← e.rewrite ctx env
  return (ctx, some (ops, vs))

def Executable.run (e : Executable) : RewritePattern OpCode :=
  RewritePattern.fromLocalRewrite e.interpret

end

namespace Execution

def compileGraph (r : Rule Γ Δ) : Option Executable := do
  let (out, layout) := (schedule () r.graph).run {}
  let init : Planner (View Captures Γ) := do
    ports layout.ops (r.root.inputs.map fun x => (x.eval out).id)
      (r.root.types.map fun t => (t.eval out).id)
    for action in layout.actions do action
    reader Γ out
  let some (read, plan) := init.run {} | none
  let steps := plan.steps
  let count := layout.ops + 1
  let root := r.root
  let check := accepts root.code root.inputs.length root.types.length root.test
  let info : View Captures r.root.info := .pair (.read fun x => x.2[layout.ops]!)
    (.read fun x => x.2[layout.ops]!.getProperties! x.1 root.code)
  let post := checks (.pair info read) r.checks
  let build := create post.out r.create
  let n := root.types.length
  return ⟨root.code, post.Output, (fun ctx op data h => do
    guard (check data h)
    let mut ops := Array.replicate count op
    for step in steps do ops ← step ctx ops
    post.run ctx (ctx, ops)), Creation.finish n build⟩

end Execution

public section

/-- Compile once, outside the rewrite loop. The connectivity check on a rule
ensures the reverse walk can resolve every variable. -/
def Rule.compileDirect (r : Rule Γ Δ) : Executable :=
  letI : Inhabited Executable :=
    ⟨⟨r.root.code, Empty, fun _ _ _ _ => none, fun _ _ => none⟩⟩
  match Execution.compileGraph r with
  | some compiled => compiled
  | none => panic! "direct compilation failed to resolve a connected graph"

def PatternDef.compileDirect (p : PatternDef) : Executable :=
  p.rule.compileDirect

end
end Veir.Puddle.Scoped.Program
