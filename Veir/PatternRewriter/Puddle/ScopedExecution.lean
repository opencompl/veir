module

public import Veir.PatternRewriter.Puddle.ScopedBuilders
public import Veir.PatternRewriter.Puddle.Execution

import all Veir.PatternRewriter.Puddle.FastExecution
import all Veir.IR.Basic
import all Veir.IR.OpCode

/-! # Direct execution of scoped rules

Use the handle numbers from lowering during preparation only. Compile the
structural declarations to a flat instruction stream. Each capture stores
its pointer and the operation fetched for validation. Resolving a handle
is then a constant-time indexed read, even across a large helper.

At the boundary to inspections and creation, turn the symbolic locations
into projections for the verified Puddle compiler. No assignment array is
constructed at run time. See `Rule.compileDirect_eq` for the simulation.
-/

namespace Veir.Puddle.Scoped.Program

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
abbrev Env := Assignment OpCode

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

def Entry.project : Entry → Fast.Entry OpCode Captures
  | .op i => .op (.base fun x => x.2[i]!.1)
  | .property c i => .property c (.base fun x => x.2[i]!.1.getProperties! x.1 c)
  | .value s => .value (.base fun x => s.read x.2)
  | .type s => .type (.base fun x => s.read x.1 x.2)

abbrev Entry.eval (e : Entry) (ctx : Context) (ops : Matches) :=
  e.project.eval (ctx, ops)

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

theorem capture_eq (o : OperationPtr) (c : OpCode) (n m : Nat) (test : PropertyMatcher c) :
    capture ctx ops o c n m test = (do
      guard (Fast.accepts ctx o c n m test)
      return ops.push (o, o.get! ctx)) := by
  simp only [capture, Fast.accepts]
  split <;> simp [guard, failure]
  split <;> rfl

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

def visit (steps : Array Step) (ctx : Context) (seed : Matches) : Option Matches := do
  let mut ops := seed
  for s in steps do
    ops ← s.run ctx ops
  return ops

theorem visit_eq (steps : Array Step) (ctx : Context) (seed : Matches) :
    visit steps ctx seed = steps.foldlM (Step.run ctx) seed := by
  simp [visit]
  have eq (x : Option Matches) :
      (x.bind fun y => some (ForInStep.yield y)) = ForInStep.yield <$> x := by
    cases x <;> rfl
  simp only [eq]
  simpa using (Array.forIn_yield_eq_foldlM (xs := steps) (init := seed)
    (fun s ops => s.run ctx ops) (fun _ _ x => x))

def Source.slot : Source → Nat
  | .operand i _ | .result i _ => i

theorem Source.read_push (s : Source) (ops : Matches) (v : OperationPtr × Veir.Operation OpCode)
    (h : s.slot < ops.size) : s.read (ops.push v) = s.read ops := by
  have old (i : Nat) (hi : i < ops.size) : (ops.push v)[i]! = ops[i]! := by
    rw [getElem!_pos _ _ (by simp; omega), getElem!_pos ops i hi, Array.getElem_push_lt hi]
  cases s with
  | operand i j => simp only [read, old i h]
  | result i j => simp only [read, old i h]

theorem follow_eq (ctx : Context) (ops : Matches) (src : Source) (index : Nat)
    (c : OpCode) (n m : Nat) (test : PropertyMatcher c) (lt : src.slot < ops.size) :
    Step.run ctx ops (.follow src index c n m test) =
      (Step.run ctx ops (.load (.follow src) c n m test)).bind fun ys =>
        Step.run ctx ys (.sameValue src (.result ops.size index)) := by
  cases hs : src.read ops with
  | blockArgument => simp [Step.run, Pick.read, hs]
  | opResult r =>
    have read : src.read (ops.push (r.op, r.op.get! ctx)) = .opResult r :=
      (src.read_push ops _ lt).trans hs
    have eq : r = r.op.getResult index ↔ r.index = index := by
      cases r; simp [OperationPtr.getResult_def]
    simp only [Step.run, Pick.read, hs, Option.bind_eq_bind, Option.bind_some, capture_eq, guard]
    by_cases pass : Fast.accepts ctx r.op c n m test = true
    · simp only [pass, ↓reduceIte, Option.pure_def, Option.bind_some, read]
      by_cases hi : r.index = index <;> simp [hi, Source.read, getElem!_pos, eq, failure]
    · simp [pass, failure]

def Step.next (s : Step) (i : Nat) : Nat :=
  match s with
  | .load .. | .follow .. => i + 1
  | _ => i

theorem Step.size (s : Step) {ctx : Context} {ops ys : Matches} (h : s.run ctx ops = some ys) :
    ys.size = s.next ops.size := by
  cases s <;> simp only [Step.run, next, capture_eq, guard, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def] at *
  case follow => split at h <;> simp [failure] at h <;> grind
  all_goals grind [Array.size_push, failure]

/-- Fuse a producer lookup and the check of the result used to reach it.
The source must precede the captured operation so that the push cannot
change its value. Other result bindings still run in order. -/
def prepend (i : Nat) (s : Step) (ss : List Step) : List Step :=
  match s, ss with
  | .load (.follow src) c n m test, .sameValue l (.result j k) :: rest =>
    if i = j ∧ src = l ∧ src.slot < i then .follow src k c n m test :: rest else s :: ss
  | _, _ => s :: ss

theorem prepend_eq (ctx : Context) (ops : Matches) (s : Step) (ss : List Step) :
    (prepend ops.size s ss).foldlM (Step.run ctx) ops =
      (s :: ss).foldlM (Step.run ctx) ops := by
  unfold prepend
  split
  next src c n m test l j k rest =>
    split
    next h =>
      obtain ⟨rfl, rfl, lt⟩ := h
      simp only [List.foldlM_cons, follow_eq ctx ops src k c n m test lt,
        Option.bind_eq_bind, Option.bind_assoc]
    · rfl
  · rfl

/-- The index is the size of the capture array just before the next step. -/
def optimize : List Step → Nat → List Step
  | [], _ => []
  | s :: ss, i => prepend i s (optimize ss (s.next i))

theorem optimize_eq (ctx : Context) (ops : Matches) (ss : List Step) :
    (optimize ss ops.size).foldlM (Step.run ctx) ops = ss.foldlM (Step.run ctx) ops := by
  induction ss generalizing ops with
  | nil => rfl
  | cons s ss ih =>
    rw [optimize, prepend_eq, List.foldlM_cons, List.foldlM_cons]
    cases h : Step.run ctx ops s with
    | none => rfl
    | some ys => rw [← s.size h]; exact ih ys

structure Plan where
  origins : Std.HashMap Nat Entry := {}
  steps : Array Step := #[]
  count : Nat := 1

def Plan.table (p : Plan) : Fast.Table OpCode Captures :=
  fun i => p.origins[i]?.map Entry.project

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

/-- A successful prefix agrees at every handle, even after appending
arbitrary captures. This lets a producer add a slot without reindexing
or copying the previous projections. A failed prefix stays failed. -/
def Stable (p : Plan) (ctx : Context) (ops : Matches) (a : Env) : Prop :=
  ∀ tail : Matches, Fast.Agrees p.table (ctx, ops ++ tail) a

def Works (p : Plan) (ctx : Context) (seed ops : Matches) : Option Env → Prop
  | none => visit p.steps ctx seed = none
  | some a => visit p.steps ctx seed = some ops ∧ ops.size = p.count ∧ Stable p ctx ops a

variable {p : Plan} {ctx : Context} {seed ops : Matches} {res : Option Env} {a : Env}

theorem Stable.get (ok : Stable p ctx ops a) (i : Nat) (tail : Matches) :
    p.origins[i]?.map (fun e => e.eval ctx (ops ++ tail)) = Fast.lookup a i := by
  simpa only [Plan.table, Option.map_map, Function.comp_def] using ok tail i

theorem Stable.now (ok : Stable p ctx ops a) : Fast.Agrees p.table (ctx, ops) a := by
  simpa using ok #[]

theorem visit_push (steps : Array Step) (s : Step) :
    visit (steps.push s) ctx seed = (visit steps ctx seed).bind (fun x => s.run ctx x) :=
  by rw [visit_eq, visit_eq, Array.foldlM_push]; rfl

theorem compare_run (l r : Entry) :
    (compare l r).run ctx ops =
      if l.eval ctx ops = r.eval ctx ops then some ops else none := by
  cases l <;> cases r <;> simp [compare, Step.run, Entry.eval, Entry.project, Fast.Entry.eval, Fast.Access.eval]

theorem Works.put (ok : Works p ctx seed ops res) (h : Handle OpCode k) (e : Entry)
    (b : Binding OpCode) (ev : ∀ tail, e.eval ctx (ops ++ tail) = b) :
    Works (p.put h e) ctx seed ops (res.bind fun a => a.bind h b) := by
  unfold Plan.put
  cases res with
  | none =>
    simp only [Works] at ok
    split <;> simp [Works, Plan.emit, visit_push, ok]
  | some a =>
    obtain ⟨run, size, stable⟩ := ok
    have hb := Fast.bind_spec a h b
    rw [← stable.get h.id #[]] at hb
    simp only [Option.bind_some]
    split
    next he =>
      simp [he] at hb
      obtain ⟨a', ha, eq⟩ := hb
      rw [ha]
      refine ⟨run, size, fun tail i => ?_⟩
      rw [eq]
      by_cases hi : i = h.id
      · subst i
        simpa [Plan.table] using congrArg some (ev tail)
      · simp [Plan.table, hi, Std.HashMap.getElem?_insert, Ne.symm hi, Function.comp_def,
          ← stable.get i tail, Entry.eval]
    next old he =>
      simp [he] at hb
      have ev' : e.eval ctx ops = b := by simpa using ev #[]
      by_cases eq : old.eval ctx ops = b
      · rw [hb, ite_eq_left eq]
        refine ⟨?_, size, stable⟩
        simp [Plan.emit, visit_push, run, compare_run, ev', eq]
      · rw [hb, ite_eq_right eq]
        simp [Works, Plan.emit, visit_push, run, compare_run, ev', eq]

theorem Works.values (ok : Works p ctx seed ops res) (hs : List (Handle OpCode .value))
    (f : Nat → Entry) (vs : List ValuePtr) (i : Nat)
    (len : vs.length = hs.length)
    (get : ∀ j (h : j < vs.length), ∀ tail, (f (i + j)).eval ctx (ops ++ tail) = .value vs[j]) :
    Works (p.putList f hs i) ctx seed ops (res.bind fun a => a.bindValues hs vs) := by
  induction hs generalizing p res i vs with
  | nil =>
    cases vs <;> simp_all [Plan.putList, Assignment.bindValues]
  | cons h hs ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      simp only [Plan.putList, Assignment.bindValues, Assignment.bindValue]
      simp only [Option.bind_eq_bind]
      rw [← Option.bind_assoc]
      apply ih (ok.put h (f i) (.value v) (get 0 (by simp))) vs _ (by simpa using len)
      intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact get (j+1) (by simpa using hj)

theorem Works.types (ok : Works p ctx seed ops res) (hs : List (Handle OpCode .type))
    (f : Nat → Entry) (vs : List TypeAttr) (i : Nat)
    (len : vs.length = hs.length)
    (get : ∀ j (h : j < vs.length), ∀ tail, (f (i + j)).eval ctx (ops ++ tail) = .type vs[j]) :
    Works (p.putList f hs i) ctx seed ops (res.bind fun a => a.bindTypes hs vs) := by
  induction hs generalizing p res i vs with
  | nil =>
    cases vs <;> simp_all [Plan.putList, Assignment.bindTypes]
  | cons h hs ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      simp only [Plan.putList, Assignment.bindTypes, Assignment.bindType]
      simp only [Option.bind_eq_bind]
      rw [← Option.bind_assoc]
      apply ih (ok.put h (f i) (.type v) (get 0 (by simp))) vs _ (by simpa using len)
      intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact get (j+1) (by simpa using hj)

def Plan.ports (p : Plan) (i : Nat) (c : OpCode)
    (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (ph : Handle OpCode (.prop c)) : Plan :=
  let p := p.put ph (.property c i)
  let p := p.putList (fun j => .type (.result i j)) ts.toList 0
  p.putList (fun j => .value (.operand i j)) xs.toList 0

theorem Works.results (ok : Works p ctx seed ops res) (i : Nat) (o : OperationPtr)
    (cache : ∀ tail : Matches, (ops ++ tail)[i]! = (o, o.get! ctx))
    (rs : Array (Handle OpCode .value)) (len : o.getNumResults! ctx = rs.size) :
    Works (p.putList (fun j => .value (.result i j)) rs.toList 0) ctx seed ops
      (res.bind fun a => a.bindValues rs.toList (o.getResults! ctx).toList) := by
  apply ok.values _ _ _ _ (by simp [len])
  intro j hj tail
  simp only [Entry.eval, Entry.project, Fast.Entry.eval, Fast.Access.eval, Source.read, cache,
    Array.getElem_toList, Nat.zero_add]
  rw [OperationPtr.getResults!.getElem_eq_getResult (by simpa using hj)]

theorem Works.ports (ok : Works p ctx seed ops res) (i : Nat) (o : OperationPtr)
    (cache : ∀ tail : Matches, (ops ++ tail)[i]! = (o, o.get! ctx))
    (c : OpCode) (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (ph : Handle OpCode (.prop c))
    (len : o.getNumResults! ctx = ts.size) (arity : o.getNumOperands! ctx = xs.size) :
    Works (p.ports i c xs ts ph) ctx seed ops (do
      let a ← res
      let a ← a.bindProperty ph (o.getProperties! ctx c)
      let a ← a.bindTypes ts.toList (o.getResultTypes! ctx).toList
      a.bindValues xs.toList (o.getOperands! ctx).toList) := by
  have h := ok.put ph (.property c i) (.property c (o.getProperties! ctx c)) (by
    intro tail
    simp only [Entry.eval, Entry.project, Fast.Entry.eval, Fast.Access.eval, cache])
  have h := h.types ts.toList (fun j => .type (.result i j)) (o.getResultTypes! ctx).toList 0
    (by simp [OperationPtr.getResultTypes!.size_eq_getNumResults!, len]) (by
      intro j hj tail
      simp only [Entry.eval, Entry.project, Fast.Entry.eval, Fast.Access.eval, TypeSource.read, cache,
        Array.getElem_toList, Nat.zero_add, OperationPtr.getResultTypes!.getElem_eq]
      rfl)
  have h := h.values xs.toList (fun j => .value (.operand i j)) (o.getOperands! ctx).toList 0
    (by simp [arity]) (by
      intro j hj tail
      simp only [Entry.eval, Entry.project, Fast.Entry.eval, Fast.Access.eval, Source.read, cache,
        Array.getElem_toList, Nat.zero_add, OperationPtr.getOperands!.getElem_eq_getOperand!]
      rfl)
  simpa only [Plan.ports, Assignment.bindProperty, Option.bind_assoc, Option.bind_eq_bind] using h

def Plan.bindOp (p : Plan) (i : Nat) (c : OpCode)
    (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (ph : Handle OpCode (.prop c)) (rs : Array (Handle OpCode .value)) : Plan :=
  let p := p.putList (fun j => .value (.result i j)) rs.toList 0
  p.ports i c xs ts ph

def Failed (ctx : Context) (seed : Matches) (p : Plan) := visit p.steps ctx seed = none

theorem Failed.emit (h : Failed ctx seed p) (s : Step) : Failed ctx seed (p.emit s) := by
  simp [Failed, Plan.emit, visit_push, show visit p.steps ctx seed = none from h]

theorem Failed.put (h : Failed ctx seed p) (x : Handle OpCode k) (e : Entry) :
    Failed ctx seed (p.put x e) := by
  unfold Plan.put
  split
  · exact h
  · exact h.emit _

theorem Failed.putList (h : Failed ctx seed p) (f : Nat → Entry) (hs : List (Handle OpCode k))
    (i : Nat) : Failed ctx seed (p.putList f hs i) := by
  induction hs generalizing p i with
  | nil => exact h
  | cons x xs ih => exact ih (h.put x _) _

theorem Failed.bindOp (h : Failed ctx seed p) (i : Nat) (c : OpCode)
    (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (ph : Handle OpCode (.prop c)) (rs : Array (Handle OpCode .value)) :
    Failed ctx seed (p.bindOp i c xs ts ph rs) :=
  ((((h.putList _ _ _).put _ _).putList _ _ _).putList _ _ _)

/-- The compiled matcher checks arities and properties before reading any
ports. The reference first binds results, so failure of either phase has
to imply failure of the whole operation in both orders. -/
theorem bindOp_ok (i : Nat) (o : OperationPtr)
    (cache : ∀ tail : Matches, (ops ++ tail)[i]! = (o, o.get! ctx))
    (c : OpCode) (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (test : PropertyMatcher c) (ph : Handle OpCode (.prop c)) (oh : Handle OpCode .op)
    (rs : Array (Handle OpCode .value)) (size : rs.size = ts.size)
    (found : a.findOp oh rs = some o)
    (ok : if Fast.accepts ctx o c ts.size xs.size test then Works p ctx seed ops (a.bindOp oh o)
          else Failed ctx seed p) :
    Works (p.bindOp i c xs ts ph rs) ctx seed ops
      ((MatchDecl.operation c xs ts test ph oh rs size).run ctx a) := by
  simp only [Fast.accepts_eq] at ok
  simp only [MatchDecl.run, found, Option.bind_eq_bind, Option.bind_some]
  by_cases len : o.getNumResults! ctx = ts.size
  · by_cases arity : o.getNumOperands! ctx = xs.size
    · by_cases code : o.getOpType! ctx = c
      · cases hp : test (o.getProperties! ctx c) with
        | false =>
          simp [len, arity, code, hp] at ok
          simp [code, guard, failure]
          exact ok.bindOp _ _ _ _ _ _
        | true =>
          simp [len, arity, code, hp] at ok
          have h := (ok.results i o cache rs (len.trans size.symm)).ports i o cache c xs ts ph len arity
          simpa [Plan.bindOp, len, arity, code, hp, guard, OperationPtr.getResultTypes!.size_eq_getNumResults!,
            Option.bind_assoc] using h
      · simp [code] at ok
        simp [code, guard, failure]
        exact ok.bindOp _ _ _ _ _ _
    · simp [arity] at ok
      simp [arity, guard, failure]
      exact ok.bindOp _ _ _ _ _ _
  · have bad (b : Env) := Fast.badLength b rs.toList (o.getResults! ctx).toList
      (by simpa [size] using len)
    simp [len] at ok
    simp [bad, guard, failure]
    exact ok.bindOp _ _ _ _ _ _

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

theorem Stable.value (ok : Stable p ctx ops a) (h : Handle OpCode .value) (tail : Matches) :
    a.getValue h = (p.value h).map (·.read (ops ++ tail)) := by
  rw [Assignment.getValue, show a.getBinding h = Fast.lookup a h.id from rfl]
  rw [← ok.get h.id tail]
  unfold Plan.value
  cases p.origins[h.id]? with
  | none => rfl
  | some e => cases e <;> rfl

theorem Stable.pick (ok : Stable p ctx ops a) (h : Handle OpCode .op)
    (rs : Array (Handle OpCode .value)) : (p.pick h rs).read ops = a.findOp h rs := by
  have find (xs : List (Handle OpCode .value)) :
      xs.findSome? a.getValue = (xs.findSome? p.value).map (·.read ops) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.findSome?_cons, ok.value x #[], Array.append_empty, ih]
      cases p.value x <;> rfl
  rw [Assignment.findOp, Assignment.getOp, ← Array.findSome?_toList, find]
  unfold Plan.pick
  have he := ok.get h.id #[]
  rw [Array.append_empty] at he
  rw [show a.getBinding h = Fast.lookup a h.id from rfl]
  rw [← he]
  cases p.origins[h.id]?
  case' some e => cases e <;> try rfl
  all_goals
    cases rs.toList.findSome? p.value with
    | none => rfl
    | some src => cases hv : src.read ops <;> simp [Pick.read, hv] <;> rfl

def Plan.load (p : Plan) (c : OpCode)
    (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (test : PropertyMatcher c) (oh : Handle OpCode .op) (rs : Array (Handle OpCode .value)) : Plan :=
  { p with
    count := p.count + 1
    steps := p.steps.push (.load (p.pick oh rs) c ts.size xs.size test) }

/-- The structural prefix can fail to resolve a handle. Emit a rejection in
that case, just as the reference matcher fails a missing lookup. The proof
requires no extra hypotheses about reachability or unique handle IDs. -/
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

def structural : MatchDecl OpCode → Bool
  | .operation .. | .value .. | .type .. => true
  | _ => false

theorem Failed.step (h : Failed ctx seed p) (d : MatchDecl OpCode) :
    Failed ctx seed (p.step d) := by
  cases d with
  | value =>
    simp only [Plan.step]
    split
    · exact h.put _ _
    · exact h.emit _
  | type => simp only [Plan.step]; split <;> exact h.emit _
  | operation c xs ts test ph oh rs =>
    have bad : Failed ctx seed (p.load c xs ts test oh rs) :=
      h.emit (.load (p.pick oh rs) c ts.size xs.size test)
    exact (bad.put _ _).bindOp _ _ _ _ _ _
  | _ => exact h.emit _

def Correct (p : Plan) (ctx : Context) (seed : Matches) (res : Option Env) :=
  ∃ ops, Works p ctx seed ops res

theorem operation_ok (run : visit p.steps ctx seed = some ops) (size : ops.size = p.count)
    (ok : Stable p ctx ops a)
    (c : OpCode) (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (test : PropertyMatcher c) (ph : Handle OpCode (.prop c)) (oh : Handle OpCode .op)
    (rs : Array (Handle OpCode .value)) (len : rs.size = ts.size) :
    let d := MatchDecl.operation c xs ts test ph oh rs len
    Correct (p.step d) ctx seed (d.run ctx a) := by
  let q := p.load c xs ts test oh rs
  have load : visit q.steps ctx seed = do
      let o ← a.findOp oh rs
      guard (Fast.accepts ctx o c ts.size xs.size test)
      return ops.push (o, o.get! ctx) := by
    simp only [q, Plan.load, visit_push, run, Option.bind_some, Step.run, ok.pick, capture_eq]
  cases found : a.findOp oh rs with
  | none =>
    simp [found] at load
    have bad : Failed ctx seed q := load
    simp only [MatchDecl.run, found, Option.bind_eq_bind, Option.bind_none]
    exact ⟨ops, (bad.put _ _).bindOp _ _ _ _ _ _⟩
  | some o =>
    let ys := ops.push (o, o.get! ctx)
    have cache (tail : Matches) : (ys ++ tail)[p.count]! = (o, o.get! ctx) := by
      rw [← size, getElem!_pos _ _ (by simp [ys]; omega), Array.getElem_append_left (by simp [ys])]
      exact Array.getElem_push_eq
    refine ⟨ys, bindOp_ok p.count o cache c xs ts test ph oh rs len found
      (p := q.put oh (.op p.count)) ?_⟩
    split
    next pass =>
      have hw : Works q ctx seed ys (some a) := by
        refine ⟨by simpa [found, pass, guard, ys] using load, by simp [ys, q, Plan.load, size], ?_⟩
        intro tail
        change Fast.Agrees p.table (ctx, ys ++ tail) a
        simpa only [ys, Array.push_eq_append, Array.append_assoc] using
          ok (#[(o, o.get! ctx)] ++ tail)
      exact hw.put oh (.op p.count) (.op o) (by
        intro tail
        simp only [Entry.eval, Entry.project, Fast.Entry.eval, Fast.Access.eval, cache])
    next fail =>
      have bad : Failed ctx seed q := by simpa [Failed, found, fail, guard, failure] using load
      exact bad.put _ _

theorem Correct.step (ok : Correct p ctx seed res) (d : MatchDecl OpCode)
    (hd : structural d = true) :
    Correct (p.step d) ctx seed (res.bind (d.run ctx)) := by
  obtain ⟨ops, hw⟩ := ok
  cases res with
  | none => exact ⟨ops, Failed.step hw d⟩
  | some a =>
    obtain ⟨run, size, ok⟩ := hw
    cases d with
    | operation c xs ts test ph oh rs len => exact operation_ok run size ok c xs ts test ph oh rs len
    | value th vh =>
      simp only [Option.bind_some, Plan.step, MatchDecl.run, ok.value vh #[], Array.append_empty]
      cases he : p.value vh with
      | none => exact ⟨ops, by simp [Works, Plan.emit, visit_push, run, Step.run]⟩
      | some src =>
        have hw : Works p ctx seed ops (some a) := ⟨run, size, ok⟩
        refine ⟨ops, hw.put th (.type (.ofValue src)) (.type ((src.read ops).getType! ctx)) ?_⟩
        intro tail
        have e := (ok.value vh tail).symm.trans (ok.value vh #[])
        simp [he] at e
        simp [Entry.eval, Entry.project, Fast.Entry.eval, Fast.Access.eval, TypeSource.read, e]
    | type test h =>
      have eq := ok.get h.id #[]
      rw [Array.append_empty] at eq
      simp only [Option.bind_some, MatchDecl.run, Assignment.getType,
        show a.getBinding h = Fast.lookup a h.id from rfl, ← eq, Plan.step]
      refine ⟨ops, ?_⟩
      cases p.origins[h.id]? with
      | none => simp [Works, Plan.emit, visit_push, run, Step.run]
      | some e =>
        cases e <;> simp [Works, Plan.emit, visit_push, run, Step.run, Entry.eval, Entry.project,
          Fast.Entry.eval, Fast.Access.eval]
        rename_i src
        cases test (src.read ctx ops) <;> simp [guard, failure, size]
        exact ok
    | _ => contradiction

theorem Correct.walk (ok : Correct p ctx seed res) (ds : List (MatchDecl OpCode))
    (hd : ds.all structural = true) :
    Correct (ds.foldl Plan.step p) ctx seed (res.bind (MatchProg.runDecls ds ctx)) := by
  induction ds generalizing p res with
  | nil => simpa [MatchProg.runDecls] using ok
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hd
    simpa only [List.foldl_cons, MatchProg.runDecls, Option.bind_eq_bind, Option.bind_assoc]
      using ih (ok.step d hd.1) hd.2

theorem structural_lower (g : Match flag Γ α) (env : Γ.H) (n : Nat) (h : flag = false) :
    (g.lower env n).decls.all structural = true := by
  induction g generalizing n with
  | scope _ _ ih => exact ih _ _ h
  | bind _ _ ih₁ ih₂ =>
    simp only [Match.lower, List.all_append, ih₁ _ _ h, ih₂ _ _ h, Bool.and_self]
  | guard | inspect => contradiction
  | _ => rfl

theorem run_append (ds tail : List (MatchDecl OpCode)) :
    MatchProg.runDecls (ds ++ tail) ctx a =
      (MatchProg.runDecls ds ctx a).bind (MatchProg.runDecls tail ctx) := by
  induction ds generalizing a <;> simp [MatchProg.runDecls, Option.bind_assoc, *]

def initial (h : Handle OpCode .op) : Plan :=
  { origins := ({} : Std.HashMap Nat Entry).insert h.id (.op 0) }

def plan (c : OpCode) (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (ph : Handle OpCode (.prop c)) (oh : Handle OpCode .op) (rs : Array (Handle OpCode .value))
    (ds : List (MatchDecl OpCode)) : Plan :=
  ds.foldl Plan.step ((initial oh).bindOp 0 c xs ts ph rs)

def start (o : OperationPtr) (data : Veir.Operation OpCode) (count : Nat) : Matches :=
  (Array.emptyWithCapacity count).push (o, data)

theorem root_ok (ctx : Context) (o : OperationPtr) (n : Nat)
    (c : OpCode) (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (test : PropertyMatcher c) (ph : Handle OpCode (.prop c)) (oh : Handle OpCode .op)
    (rs : Array (Handle OpCode .value)) (len : rs.size = ts.size)
    (ds : List (MatchDecl OpCode)) (hd : ds.all structural = true) :
    let p := plan c xs ts ph oh rs ds
    let seed := start o (o.get! ctx) p.count
    let d := MatchDecl.operation c xs ts test ph oh rs len
    let ref := ((Assignment.empty OpCode n).bindOp oh o).bind (MatchProg.runDecls (d :: ds) ctx)
    if Fast.accepts ctx o c ts.size xs.size test then Correct p ctx seed ref else ref = none := by
  obtain ⟨a, ha, ok⟩ := Fast.initial_ok ctx o n oh
  have hr : Fast.initial oh oh.id = some (.op .snd) := by simp [Fast.initial]
  have found : a.findOp oh rs = some o := by
    rw [Assignment.findOp, Assignment.getOp, ok.get, hr]; rfl
  have hb := Fast.bind_spec a oh (.op o)
  simp [← ok oh.id, hr, Fast.Entry.eval, Fast.Access.eval] at hb
  simp only [ha, Option.bind_some, MatchProg.runDecls, Option.bind_eq_bind]
  split
  next pass =>
    let seed := start o (o.get! ctx) (plan c xs ts ph oh rs ds).count
    have cache (tail : Matches) : (seed ++ tail)[0]! = (o, o.get! ctx) := by
      rw [getElem!_pos _ _ (by simp [seed, start]; omega), Array.getElem_append_left (by simp [seed, start])]
      rfl
    apply Correct.walk _ ds hd
    refine ⟨seed, bindOp_ok 0 o cache c xs ts test ph oh rs len found ?_⟩
    rw [ite_eq_left pass, Assignment.bindOp, hb]
    refine ⟨by simp [initial, visit_eq, seed], by simp [initial, seed, start], fun tail i => ?_⟩
    rw [← ok i]
    by_cases hi : i = oh.id
    · subst i
      simp [initial, Plan.table, hr, Entry.project, Fast.Entry.eval, Fast.Access.eval, cache]
    · simp [initial, Plan.table, Fast.initial, hi, Ne.symm hi]
  next fail =>
    have hw : Fast.Works (Fast.start (Fast.initial oh)) (ctx, o) (a.bindOp oh o) := by
      rw [Assignment.bindOp, hb]; exact ok.start
    have hp := Fast.ports_ok (x := (ctx, o)) Prod.snd .fst c xs ts test ph oh rs len found
      (hw.results rs Prod.snd ctx)
    simp only [Fast.Access.eval, fail, Bool.false_eq_true, ↓reduceIte] at hp
    rw [hp]; rfl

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
  let op := root.get! ctx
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

/-- The split between the structural walk and the contextual checks is
known from the scoped syntax. Keep it through lowering for compilation. -/
structure Recipe where
  code : OpCode
  inputs : Array (Handle OpCode .value)
  types : Array (Handle OpCode .type)
  test : PropertyMatcher code
  prop : Handle OpCode (.prop code)
  root : Handle OpCode .op
  results : Array (Handle OpCode .value)
  arity : results.size = types.size
  graph : List (MatchDecl OpCode)
  checks : List (MatchDecl OpCode)
  handles : Nat
  creation : CreateProg OpCode Unit
  replacement : Replacement OpCode

/-- Keep the two declaration lists separate. The reference pattern reconstructed
by `Recipe.pattern` must be definitionally equal to `Rule.lower`, as checked
by `Rule.interpretDirect_eq`. -/
def recipe (r : Rule Γ Δ) : Recipe :=
  let x := r.graph.lower () 0
  let y := r.checks.lower ((⟨x.next⟩, ⟨x.next+1⟩), x.out) (x.next+2+r.root.types.length)
  let z := r.create.lower y.out y.next
  ⟨r.root.code, (r.root.inputs.map (·.eval x.out)).toArray, (r.root.types.map (·.eval x.out)).toArray,
    r.root.test, ⟨x.next+1⟩, ⟨x.next⟩,
    (flatten r.root.types.length (fresh (x.next+2) r.root.types.length)).toArray,
    by simp only [List.size_toArray, List.length_map]; exact fresh_length _ _,
    x.decls.reverse, y.decls, y.next, ⟨z.decls, z.next, ()⟩,
    ⟨(flatten r.root.types.length z.out).toArray⟩⟩

def Recipe.pattern (r : Recipe) : Pattern OpCode :=
  ⟨Unit, ⟨r.root, .operation r.code r.inputs r.types r.test r.prop r.root r.results r.arity ::
    (r.graph ++ r.checks), r.handles, ()⟩, Unit, r.creation, r.replacement⟩

def Recipe.prefix (r : Recipe) := plan r.code r.inputs r.types r.prop r.root r.results r.graph

@[inline] def Recipe.post (r : Recipe) := Fast.walk r.prefix.table .fst r.checks

/-- A match retains the original context for reading types and properties.
Before a write, resolve the projections used by creation so that the rewriter
can take exclusive ownership of the context. Only requested bindings are read. -/
@[noinline] def snapshot (x : σ) (e : Fast.Entry OpCode σ) : Fast.Entry OpCode Unit :=
  match e.eval x with
  | .op o => .op (.base fun _ => o)
  | .value v => .value (.base fun _ => v)
  | .type t => .type (.base fun _ => t)
  | .property c p => .property c (.base fun _ => p)

def snapshotTable (t : Fast.Table OpCode σ) (x : σ) : Fast.Table OpCode Unit :=
  fun i => (t i).map (snapshot x)

theorem snapshot_agrees {t : Fast.Table OpCode σ} {x : σ} (h : Fast.Agrees t x a) :
    Fast.Agrees (snapshotTable t x) () a := by
  intro i
  rw [← h]
  unfold snapshotTable
  cases t i with
  | none => rfl
  | some e => cases e <;> rfl

/-- Forwarding has no writes and needs no snapshot. Keep the call boundary
between resolving the creation inputs and performing the first mutation. -/
@[noinline] def prepareBuild (t : Fast.Table OpCode σ) (r : Replacement OpCode)
    (ds : List (CreateDecl OpCode)) : Fast.Build OpCode σ :=
  match ds with
  | [] => Fast.build t r []
  | _ :: _ => ⟨fun ctx x => (Fast.build (snapshotTable t x) r ds).apply ctx ()⟩

theorem prepareBuild_eq {t : Fast.Table OpCode σ} {x : σ} (h : Fast.Agrees t x a)
    (ctx : WfIRContext OpCode) (r : Replacement OpCode) (ds : List (CreateDecl OpCode)) :
    (prepareBuild t r ds).run ctx x = (CreateProg.runDecls ds ctx a).bind (Fast.replace r) := by
  cases ds with
  | nil => exact h.build ctx r []
  | cons d ds => exact (snapshot_agrees h).build ctx r (d :: ds)

/-- Keep the optimized instructions available for multi-rule discrimination
without lowering the same graph twice. The executable retains only the array. -/
def Recipe.compileWithSteps (r : Recipe) : Executable × List Step :=
  let plan := r.prefix
  let instructions := optimize plan.steps.toList 1
  let steps := instructions.toArray
  let count := plan.count
  let post := r.post
  let build := prepareBuild post.table r.replacement r.creation.decls
  let test := r.test
  let n := r.types.size
  let m := r.inputs.size
  (⟨r.code, post.Output, (fun ctx o data h => do
    guard (data.results.size == n && data.operands.size == m && test (h ▸ data.properties))
    let ops ← visit steps ctx (start o data count)
    post.run (ctx, ops)), build.apply⟩, instructions)

def Recipe.compile (r : Recipe) : Executable := r.compileWithSteps.1

theorem Correct.post (ok : Correct p ctx seed res) (checks : List (MatchDecl OpCode)) :
    let w := Fast.walk p.table .fst checks
    Fast.Related w.table ((visit p.steps ctx seed).bind fun ops => w.run (ctx, ops))
      (res.bind (MatchProg.runDecls checks ctx)) := by
  obtain ⟨ops, hw⟩ := ok
  cases res with
  | none => simp only [Works] at hw; simp only [hw, Option.bind_none]; exact .miss
  | some a =>
    obtain ⟨run, _, stable⟩ := hw
    simp only [run, Option.bind_some]
    exact stable.now.walk .fst checks

theorem visit_optimize (ctx : Context) (o : OperationPtr) (data : Veir.Operation OpCode) (count : Nat)
    (steps : Array Step) :
    visit (optimize steps.toList 1).toArray ctx (start o data count) =
      visit steps ctx (start o data count) := by
  rw [visit_eq, List.foldlM_toArray, visit_eq, ← Array.foldlM_toList]
  simpa only [start, Array.size_push, Array.emptyWithCapacity_eq, Array.size_empty] using
    optimize_eq ctx (start o data count) steps.toList

theorem Recipe.match_ok (r : Recipe) (hg : r.graph.all structural = true)
    (ctx : Context) (o : OperationPtr) :
    Fast.Related r.post.table (r.compile.matchRoot ctx o) (r.pattern.matcher.run ctx o) := by
  have h := root_ok ctx o r.handles r.code r.inputs r.types r.test r.prop r.root r.results
    r.arity r.graph hg
  simp only [Executable.matchRoot, compile, compileWithSteps, pattern, MatchProg.run, OperationPtr.getOpType!]
  by_cases code : (o.get! ctx).opType = r.code
  · simp only [code, ↓reduceDIte, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    simp only [Fast.accepts, code, ↓reduceDIte] at h
    split at h
    next pass =>
      have ok := h.post r.checks
      simpa only [pass, ↓reduceIte, Option.bind_some, Option.pure_def, post, Recipe.prefix,
        visit_optimize, MatchProg.runDecls, run_append, Option.bind_eq_bind, Option.bind_assoc] using ok
    next fail =>
      simp only [fail, failure]
      rw [← List.cons_append]
      simp only [run_append, ← Option.bind_assoc, h, Option.bind_none]
      exact .miss
  · simp [guard, code, failure]
    exact .miss

theorem Recipe.interpret_eq (r : Recipe) (hg : r.graph.all structural = true) :
    r.compile.interpret = r.pattern.interpret := by
  funext ctx o
  have h := r.match_ok hg ctx.raw o
  simp only [Executable.interpret, Pattern.interpret]
  generalize r.compile.matchRoot ctx.raw o = m, r.pattern.matcher.run ctx.raw o = n at h ⊢
  cases h with
  | miss => rfl
  | hit x a ok =>
    simp only [Recipe.compile, Recipe.compileWithSteps, Fast.Build.apply, Recipe.pattern, CreateProg.run]
    erw [prepareBuild_eq ok ctx r.replacement r.creation.decls]
    cases CreateProg.runDecls r.creation.decls ctx a with
    | none => rfl
    | some v =>
      obtain ⟨ctx', ops, b⟩ := v
      simp only [Option.bind_some, Fast.replace, Option.bind_eq_bind]
      cases b.getValues r.replacement.values <;> rfl

end Execution

public section

/-- Compile the scoped graph to indexed reads, with one slot per operation.
Reuse the executable across roots. -/
def Rule.compileDirect (r : Rule Γ Δ) : Executable :=
  (Execution.recipe r).compile

def PatternDef.compileDirect (p : PatternDef) : Executable :=
  p.rule.compileDirect

open Execution

private theorem graph_structural (r : Rule Γ Δ) :
    (recipe r).graph.all structural = true := by
  simp only [recipe, List.all_reverse]
  exact structural_lower r.graph () 0 rfl

/-- The fast probe accepts exactly the roots accepted by the Puddle matcher. -/
theorem Rule.matchRoot_eq (r : Rule Γ Δ) (ctx : IRContext OpCode) (o : OperationPtr) :
    (r.compileDirect.matchRoot ctx o).isSome = (r.lower.matcher.run ctx o).isSome := by
  change ((recipe r).compile.matchRoot ctx o).isSome =
    ((recipe r).pattern.matcher.run ctx o).isSome
  have h := (recipe r).match_ok (graph_structural r) ctx o
  generalize (recipe r).compile.matchRoot ctx o = xs,
    (recipe r).pattern.matcher.run ctx o = ys at h ⊢
  cases h <;> rfl

/-- Includes match rejection, creation failure and the entire replacement context. -/
theorem Rule.interpretDirect_eq (r : Rule Γ Δ) :
    r.compileDirect.interpret = r.lower.interpret :=
  (recipe r).interpret_eq (graph_structural r)

/-- Transfer correctness of the reference rewrite to the indexed executor. -/
theorem Rule.compileDirect_eq (r : Rule Γ Δ) :
    r.compileDirect.run = r.lower.compile.run := by
  rw [Executable.run, interpretDirect_eq, Pattern.compile]

theorem PatternDef.matchRoot_eq (p : PatternDef) (ctx : IRContext OpCode) (o : OperationPtr) :
    (p.compileDirect.matchRoot ctx o).isSome = (p.lower.matcher.run ctx o).isSome :=
  p.rule.matchRoot_eq ctx o

theorem PatternDef.interpretDirect_eq (p : PatternDef) :
    p.compileDirect.interpret = p.lower.interpret :=
  p.rule.interpretDirect_eq

theorem PatternDef.compileDirect_eq (p : PatternDef) :
    p.compileDirect.run = p.lower.compile.run :=
  p.rule.compileDirect_eq

end
end Veir.Puddle.Scoped.Program
