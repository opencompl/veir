module

public import Veir.PatternRewriter.Puddle.Conversion.ScopedToFlat
public import Veir.PatternRewriter.Puddle.Execution

import all Veir.PatternRewriter.Puddle.Conversion.ScopedToFlat
import all Veir.PatternRewriter.Puddle.Execution
import all Veir.PatternRewriter.Basic
import all Veir.IR.Basic
import all Veir.IR.OpCode

/-! # Shared execution machinery for scoped rules

Use the handle numbers from lowering during preparation only. Compile the
structural declarations to a flat instruction stream. Each capture stores
its pointer and the operation fetched for validation. Resolving a handle
is then a constant-time indexed read, even across a large helper.
-/

namespace Veir.Puddle.Scoped

namespace Execution

abbrev Context := IRContext OpCode

/-- The operation lookup needed to check each opcode also gives us the
operands and results. Cache that immutable record for subsequent reads. -/
abbrev Matches := Array (OperationPtr × Veir.Operation OpCode)

/-- Both value variables and type variables have a representative SSA value. -/
inductive Source where
  | operand (op index : Nat)
  | result (op index : Nat)
  deriving DecidableEq

@[inline] def Source.read (ops : Matches) : Source → ValuePtr
  | .operand op i => ops[op]!.2.operands[i]!.value
  | .result op i => ops[op]!.1.getResult i

abbrev Captures := Context × Matches

inductive TypeSource where
  | result (op index : Nat)
  | ofValue (src : Source)

@[inline] def TypeSource.read (ctx : Context) (ops : Matches) : TypeSource → TypeAttr
  | .result op i => ops[op]!.2.results[i]!.type
  | .ofValue src => (src.read ops).getType! ctx

inductive Entry where
  | op (slot : Nat)
  | property (code : OpCode) (slot : Nat)
  | value (src : Source)
  | type (src : TypeSource)

def Entry.eval (e : Entry) (ctx : Context) (ops : Matches) : Binding OpCode :=
  match e with
  | .op i => .op ops[i]!.1
  | .property c i => .property c (ops[i]!.1.getProperties! ctx c)
  | .value s => .value (s.read ops)
  | .type s => .type (s.read ctx ops)

inductive Pick where
  | known (i : Nat)
  | follow (src : Source)
  | missing

@[inline] def Pick.read (ops : Matches) : Pick → Option OperationPtr
  | .known i => some ops[i]!.1
  | .follow src => match src.read ops with
    | .opResult r => some r.op
    | _ => none
  | .missing => none

inductive Step where
  | sameType (lhs rhs : TypeSource)
  | sameValue (lhs rhs : Source)
  | compare (lhs rhs : Entry)
  | typeTest (src : TypeSource) (test : TypeMatcher)
  | reject
  | follow (src : Source) (index : Nat) (code : OpCode) (results inputs : Nat) (test : PropertyMatcher code)
  | load (src : Pick) (code : OpCode) (results inputs : Nat) (test : PropertyMatcher code)

@[inline] def capture (ctx : Context) (ops : Matches) (o : OperationPtr)
    (c : OpCode) (n m : Nat) (test : PropertyMatcher c) : Option Matches :=
  let data := o.get! ctx
  if h : data.opType = c then
    if data.results.size == n && data.operands.size == m && test (h ▸ data.properties) then
      some (ops.push (o, data))
    else none
  else none

@[inline] def Step.run (ctx : Context) (ops : Matches) : Step → Option Matches
  | .sameType l r => if l.read ctx ops = r.read ctx ops then some ops else none
  | .sameValue l r => if l.read ops = r.read ops then some ops else none
  | .compare l r => if l.eval ctx ops = r.eval ctx ops then some ops else none
  | .typeTest src test => if test (src.read ctx ops) then some ops else none
  | .reject => none
  | .load src c n m test => do
    let o ← src.read ops
    capture ctx ops o c n m test
  | .follow src i c n m test => do
    let .opResult r := src.read ops | none
    guard (r.index == i)
    capture ctx ops r.op c n m test

def Source.slot : Source → Nat
  | .operand i _ | .result i _ => i

def Step.next (s : Step) (i : Nat) : Nat :=
  match s with
  | .load .. | .follow .. => i + 1
  | _ => i

/-- Fuse a producer lookup and the check of the result used to reach it.
The source must precede the captured operation so that the push cannot
change its value. Other result bindings still run in order. -/
def prepend (i : Nat) (s : Step) (ss : List Step) : List Step :=
  match s, ss with
  | .load (.follow src) c n m test, .sameValue l (.result j k) :: rest =>
    if i = j ∧ src = l ∧ src.slot < i then .follow src k c n m test :: rest else s :: ss
  | _, _ => s :: ss

/-- The index is the size of the capture array just before the next step. -/
def optimize : List Step → Nat → List Step
  | [], _ => []
  | s :: ss, i => prepend i s (optimize ss (s.next i))

structure Plan where
  origins : Std.HashMap Nat Entry := {}
  steps : Array Step := #[]
  count : Nat := 1

def Plan.emit (p : Plan) (s : Step) : Plan := { p with steps := p.steps.push s }

def compare : Entry → Entry → Step
  | .value l, .value r => .sameValue l r
  | .type l, .type r => .sameType l r
  | l, r => .compare l r

def Plan.put (p : Plan) (h : Handle OpCode k) (e : Entry) : Plan :=
  match p.origins[h.id]? with
  | none => { p with origins := p.origins.insert h.id e }
  | some old => p.emit (compare old e)

def Plan.putList (p : Plan) (f : Nat → Entry) : List (Handle OpCode k) → Nat → Plan
  | [], _ => p
  | h :: hs, i => (p.put h (f i)).putList f hs (i+1)

def Plan.ports (p : Plan) (i : Nat) (c : OpCode)
    (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (ph : Handle OpCode (.prop c)) : Plan :=
  let p := p.put ph (.property c i)
  let p := p.putList (fun j => .type (.result i j)) ts.toList 0
  p.putList (fun j => .value (.operand i j)) xs.toList 0

def Plan.bindOp (p : Plan) (i : Nat) (c : OpCode)
    (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (ph : Handle OpCode (.prop c)) (rs : Array (Handle OpCode .value)) : Plan :=
  let p := p.putList (fun j => .value (.result i j)) rs.toList 0
  p.ports i c xs ts ph

def Plan.value (p : Plan) (h : Handle OpCode .value) : Option Source :=
  match p.origins[h.id]? with
  | some (.value src) => some src
  | _ => none

def Plan.pick (p : Plan) (h : Handle OpCode .op) (rs : Array (Handle OpCode .value)) : Pick :=
  match p.origins[h.id]? with
  | some (.op i) => .known i
  | _ => match rs.toList.findSome? p.value with
    | some src => .follow src
    | none => .missing

def Plan.load (p : Plan) (c : OpCode)
    (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (test : PropertyMatcher c) (oh : Handle OpCode .op) (rs : Array (Handle OpCode .value)) : Plan :=
  { p with
    count := p.count + 1
    steps := p.steps.push (.load (p.pick oh rs) c ts.size xs.size test) }

/-- The structural prefix can fail to resolve a handle. Emit a rejection in
that case, just as the reference matcher fails a missing lookup. -/
def Plan.step (p : Plan) : MatchDecl OpCode → Plan
  | .operation c xs ts test ph oh rs _ =>
    let q := p.load c xs ts test oh rs
    (q.put oh (.op p.count)).bindOp p.count c xs ts ph rs
  | .value th vh =>
    match p.value vh with
    | some src => p.put th (.type (.ofValue src))
    | none => p.emit .reject
  | .type test h =>
    match p.origins[h.id]? with
    | some (.type src) => p.emit (.typeTest src test)
    | _ => p.emit .reject
  | _ => p.emit .reject

def initial (h : Handle OpCode .op) : Plan :=
  { origins := ({} : Std.HashMap Nat Entry).insert h.id (.op 0) }

def plan (c : OpCode) (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (ph : Handle OpCode (.prop c)) (oh : Handle OpCode .op) (rs : Array (Handle OpCode .value))
    (ds : List (MatchDecl OpCode)) : Plan :=
  ds.foldl Plan.step ((initial oh).bindOp 0 c xs ts ph rs)

def start (o : OperationPtr) (data : Veir.Operation OpCode) (count : Nat) : Matches :=
  (Array.emptyWithCapacity count).push (o, data)

end Execution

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
  let op := root.get! ctx
  if h : op.opType = e.code then e.visit ctx root op h else none

/-- The cyclic SSA guard is a range check on a producer's result number.
Preserve it even on unreachable code. -/
@[inline] private def aliases (o : OperationPtr) (n : Nat) : ValuePtr → Bool
  | .blockArgument _ => false
  | .opResult v => v.op == o && v.index < n

-- Keep the count as an argument across this non-inlined boundary. Otherwise
-- Lean can postpone the read and retain the pre-rewrite IR through creation.
@[noinline] private def Executable.applyHit (e : Executable) (before : Nat) (env : e.Captured)
    (rw : PatternRewriter OpCode) (o : OperationPtr) :
    Option (PatternRewriter OpCode) := do
  let (ctx, inserted, vals) ← e.rewrite rw.ctx env
  guard (vals.size == o.getNumResults! ctx.raw)
  let mut next := {rw with ctx, hasDoneAction := true}
  if vals.size == 1 then
    let val := vals[0]!
    guard (!aliases o before val)
    for op in inserted do
      next := next.insertOp! op (.before o)
    return (next.replaceValue! (o.getResult 0) val).eraseOp! o
  guard (!vals.any (aliases o before))
  for op in inserted do
    next := next.insertOp! op (.before o)
  for i in [:vals.size] do
    next := next.replaceValue! (o.getResult i) vals[i]!
  return next.eraseOp! o

/-- Apply a single compiled rule directly, including the worklist updates. -/
def Executable.run (e : Executable) : RewritePattern OpCode := fun rw o _ =>
  match e.matchRoot rw.ctx.raw o with
  | none => some {rw with hasDoneAction := false}
  | some env => e.applyHit (o.getNumResults! rw.ctx.raw) env rw o

namespace Execution

-- Borrow the entire spine so the inlined interpreter can read each step
-- without retaining and releasing its fields. Only the captures are mutable.
private def walkSteps (ctx : @& Context) (ops : Matches) : (@& List Step) → Option Matches
  | [] => some ops
  | s :: ss => do walkSteps ctx (← s.run ctx ops) ss

private def runSteps (steps : @& List Step) (ctx : @& Context) (seed : Matches) :=
  walkSteps ctx seed steps

end Execution
end Veir.Puddle.Scoped
