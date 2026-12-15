module

public import Veir.PatternRewriter.Puddle.Execution
import all Veir.IR.Basic
import all Veir.IR.OpCode

/-! # Compiling Puddle's assignment away

Each handle denotes a projection from the current captures. The compiler
resolves projections while walking the declarations. Fresh bindings extend
this compile-time table. Repeated bindings emit a run-time equality test.
The interpreter can also accept sparse or aliased handle IDs, so the
simulation invariant is pointwise, with no hypothesis on the pattern.

`Agrees` relates successful captures to a reference assignment. `Works`
also accounts for binding failure. The matching walk preserves this
relation, and creation consumes the final captures to produce exactly
the reference context, operations and replacements.

For a structural match, the only captures are the root context and
operation pointers. Value and type declarations compile to projections
and guards. Contextual inspections can additionally capture metadata.

Table lookup walks previously installed bindings during preparation. At
run time, accessing an earlier capture walks intervening captures.
Long patterns with many distant references can still take quadratic time.
-/

namespace Veir.Puddle.Fast

variable {I : Type} [HasOpInfo I] {σ τ α β : Type} {k : HandleType I}

/-- A projection through the captures introduced by intervening declarations.
An explicit spine lets the evaluator follow all the tails in one loop. -/
inductive Access (α : Type) : Type → Type 1 where
  | fst {σ : Type} : Access α (α × σ)
  | snd {σ : Type} : Access α (σ × α)
  | base {σ : Type} (f : σ → α) : Access α σ
  | up {σ τ : Type} (r : Access α σ) : Access α (τ × σ)

def Access.eval {σ : Type} (r : @& Access α σ) (x : @& σ) : α :=
  match r with
  | .fst => x.1
  | .snd => x.2
  | .base f => f x
  | .up r => r.eval x.2

/-- Store the binding kind in the compiler. A read can select a projection
without allocating or inspecting a tagged binding at run time. -/
inductive Entry (I : Type) [HasOpInfo I] (σ : Type) where
  | op (r : Access OperationPtr σ)
  | value (r : Access ValuePtr σ)
  | type (r : Access TypeAttr σ)
  | property (c : I) (r : Access (propertiesOf c) σ)

def Entry.eval (e : Entry I σ) (x : σ) : Binding I :=
  match e with
  | .op r => .op (r.eval x)
  | .value r => .value (r.eval x)
  | .type r => .type (r.eval x)
  | .property c r => .property c (r.eval x)

def Entry.up : Entry I σ → Entry I (τ × σ)
  | .op r => .op r.up
  | .value r => .value r.up
  | .type r => .type r.up
  | .property c r => .property c r.up

theorem Entry.eval_up (e : Entry I σ) (v : τ) (x : σ) :
    e.up.eval (v, x) = e.eval x := by cases e <;> rfl

abbrev Table (I : Type) [HasOpInfo I] (σ : Type) := Nat → Option (Entry I σ)

def lookup (a : Assignment I) (i : Nat) := a.bindings[i]?.join

def Agrees (t : Table I σ) (x : σ) (a : Assignment I) : Prop :=
  ∀ i, (t i).map (·.eval x) = lookup a i

theorem bind_spec (a : Assignment I) (h : Handle I k) (b : Binding I) :
    match lookup a h.id with
    | some old => a.bind h b = if old = b then some a else none
    | none => ∃ a', a.bind h b = some a' ∧
        ∀ i, lookup a' i = if i = h.id then some b else lookup a i := by
  unfold lookup Assignment.bind
  by_cases hi : h.id < a.bindings.size
  · rw [dite_eq_left hi]
    rw [Array.getElem?_eq_getElem hi]
    cases a.bindings[h.id] <;> simp
    intro i
    by_cases e : i = h.id
    · subst i; simp [hi]
    · simp [e, Ne.symm e]
  · rw [dite_eq_right hi, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
    simp only [Option.join_none, Option.some.injEq, exists_eq_left']
    intro i
    simp only [Array.getElem?_push, Array.getElem?_append, Array.getElem?_replicate,
      Array.size_append, Array.size_replicate]
    by_cases lt : i < a.bindings.size
    · rw [ite_eq_right (by omega), ite_eq_left lt, ite_eq_right (by omega)]
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt lt), ite_eq_right lt]
      split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

/-- A declaration with only fresh bindings has no run-time guard. -/
inductive Check (σ : Type) where
  | always
  | test (f : σ → Bool)

@[inline] def Check.run (c : Check σ) (x : σ) : Bool :=
  match c with
  | .always => true
  | .test f => f x

@[local simp] theorem Check.always_eq (x : σ) : Check.always.run x = true := rfl
@[local simp] theorem Check.test_eq (f : σ → Bool) (x : σ) : (Check.test f).run x = f x := rfl

structure Plan (I : Type) [HasOpInfo I] (σ : Type) where
  table : Table I σ
  check : Check σ := .always

def Works (p : Plan I σ) (x : σ) (res : Option (Assignment I)) : Prop :=
  if p.check.run x then ∃ a, res = some a ∧ Agrees p.table x a else res = none

variable {p : Plan I σ} {t : Table I σ} {x : σ} {a : Assignment I}
  {res : Option (Assignment I)}

/-- Compare repeated bindings directly at their known kind. A property
may have a different opcode, so retain the dependent equality check there. -/
def Plan.compare (p : Plan I σ) (a b : Entry I σ) : Plan I σ :=
  match a, b with
  | .op l, .op r => { p with check := .test fun x => p.check.run x && decide (l.eval x = r.eval x) }
  | .type l, .type r => { p with check := .test fun x => p.check.run x && decide (l.eval x = r.eval x) }
  | .value l, .value r => { p with check := .test fun x => p.check.run x && decide (l.eval x = r.eval x) }
  | .property .., .property .. => { p with check := .test fun x => p.check.run x && decide (a.eval x = b.eval x) }
  | _, _ => { p with check := .test fun _ => false }

theorem Plan.compare_eq (p : Plan I σ) (a b : Entry I σ) :
    p.compare a b = { p with check := .test fun x => p.check.run x && decide (a.eval x = b.eval x) } := by
  cases a <;> cases b <;> simp [Plan.compare, Entry.eval]

def Plan.put (p : Plan I σ) (h : Handle I k) (b : Entry I σ) : Plan I σ :=
  match p.table h.id with
  | some old => p.compare old b
  | none => { p with table := fun i => if i = h.id then some b else p.table i }

theorem Works.put (ok : Works p x res) (h : Handle I k) (b : Entry I σ) :
    Works (p.put h b) x (res.bind fun a => a.bind h (b.eval x)) := by
  unfold Works at *
  unfold Plan.put
  simp only [Plan.compare_eq]
  split at ok
  next htest =>
    obtain ⟨a, rfl, ha⟩ := ok
    have hb := bind_spec a h (b.eval x)
    rw [← ha] at hb
    split
    next old he =>
      simp [he] at hb
      by_cases e : old.eval x = b.eval x <;> simp [hb, htest, e, ha]
    next he =>
      simp [he] at hb
      obtain ⟨a', hb, agree⟩ := hb
      simp [htest, hb]
      intro i
      rw [agree]
      by_cases e : i = h.id <;> simp [e, ha i]
  next htest => split <;> simp [htest, ok]

theorem Agrees.start (h : Agrees t x a) : Works ⟨t, .always⟩ x (some a) :=
  by simp [Works, h]

def liftTable (t : Table I σ) : Table I (τ × σ) :=
  fun i => (t i).map Entry.up

theorem Agrees.lift (h : Agrees t x a) (v : τ) : Agrees (liftTable t) (v, x) a := by
  intro i
  simp [liftTable, ← h i, Function.comp_def, Entry.eval_up]

/-- Resolve a handle once, before receiving any captures. -/
inductive Read (σ α : Type) where
  | missing
  | fetch (f : σ → Option α)

@[inline] def Read.run (r : Read σ α) (x : σ) : Option α :=
  match r with
  | .missing => none
  | .fetch f => f x

@[local simp] theorem Read.fetch_eq (f : σ → Option α) (x : σ) : (Read.fetch f).run x = f x := rfl

def op (t : Table I σ) (h : Handle I .op) : Read σ OperationPtr :=
  match t h.id with
  | some (.op r) => .fetch fun x => some (r.eval x)
  | _ => .missing

def value (t : Table I σ) (h : Handle I .value) : Read σ ValuePtr :=
  match t h.id with
  | some (.value r) => .fetch fun x => some (r.eval x)
  | _ => .missing

def ty (t : Table I σ) (h : Handle I .type) : Read σ TypeAttr :=
  match t h.id with
  | some (.type r) => .fetch fun x => some (r.eval x)
  | _ => .missing

def prop (t : Table I σ) {c : I} (h : Handle I (.prop c)) : Read σ (propertiesOf c) :=
  match t h.id with
  | some (.property d r) =>
    if e : d = c then .fetch fun x => some (e ▸ r.eval x) else .missing
  | _ => .missing

theorem Agrees.get (ok : Agrees t x a) (h : Handle I k) :
    a.getBinding h = (t h.id).map (·.eval x) := (ok h.id).symm

theorem Agrees.op (ok : Agrees t x a) (h : Handle I .op) :
    (op t h).run x = a.getOp h := by
  rw [Fast.op, Assignment.getOp, ok.get]
  cases t h.id with
  | none => rfl
  | some b => cases b <;> rfl

theorem Agrees.value (ok : Agrees t x a) (h : Handle I .value) :
    (value t h).run x = a.getValue h := by
  rw [Fast.value, Assignment.getValue, ok.get]
  cases t h.id with
  | none => rfl
  | some b => cases b <;> rfl

theorem Agrees.ty (ok : Agrees t x a) (h : Handle I .type) :
    (ty t h).run x = a.getType h := by
  rw [Fast.ty, Assignment.getType, ok.get]
  cases t h.id with
  | none => rfl
  | some b => cases b <;> rfl

theorem Agrees.prop (ok : Agrees t x a) {c : I} (h : Handle I (.prop c)) :
    (prop t h).run x = a.getProperty h := by
  rw [Fast.prop, Assignment.getProperty, ok.get]
  cases t h.id with
  | none => rfl
  | some b =>
    cases b with
    | property d r => by_cases he : d = c <;> simp [he, Entry.eval, Read.run]
    | _ => rfl

def atom (t : Table I σ) : (s : MetadataTuple.Atom I α) → α → Read σ s.Value
  | .type, h => ty t h
  | .property _, h => prop t h

def resolve (t : Table I σ) {α : Type} : (s : MetadataTuple.Shape I α) → α → Read σ s.Values
  | .unit, _ => .fetch fun _ => some ()
  | .atom s, h => atom t s h
  | .cons s u, (h, hs) =>
    let l := atom t s h
    let r := resolve t u hs
    .fetch fun x => do return (← l.run x, ← r.run x)

theorem Agrees.atom (ok : Agrees t x a) (s : MetadataTuple.Atom I α) (h : α) :
    (atom t s h).run x = s.resolve a h := by
  cases s
  · exact ok.ty h
  · exact ok.prop h

theorem Agrees.resolve (ok : Agrees t x a) (s : MetadataTuple.Shape I α) (h : α) :
    (resolve t s h).run x = s.resolve a h := by
  induction s with
  | unit => rfl
  | atom s => exact ok.atom s h
  | cons s u ih => simp [Fast.resolve, MetadataTuple.Shape.resolve, ok.atom, ih]

def Plan.putAtom (p : Plan I σ) :
    (s : MetadataTuple.Atom I α) → α → (σ → s.Value) → Plan I σ
  | .type, h, f => p.put h (.type (.base f))
  | .property c, h, f => p.put h (.property c (.base f))

def Plan.putMeta (p : Plan I σ) {α : Type} :
    (s : MetadataTuple.Shape I α) → α → (σ → s.Values) → Plan I σ
  | .unit, _, _ => p
  | .atom s, h, f => p.putAtom s h f
  | .cons s u, (h, hs), f =>
    (p.putAtom s h (fun x => (f x).1)).putMeta u hs (fun x => (f x).2)

theorem Works.putAtom (ok : Works p x res) (s : MetadataTuple.Atom I α) (h : α)
    (f : σ → s.Value) :
    Works (p.putAtom s h f) x (res.bind fun a => s.bind a h (f x)) := by
  cases s
  · exact ok.put h (.type (.base f))
  · exact ok.put h (.property _ (.base f))

theorem Works.putMeta (ok : Works p x res) (s : MetadataTuple.Shape I α) (h : α)
    (f : σ → s.Values) :
    Works (p.putMeta s h f) x (res.bind fun a => s.bind a h (f x)) := by
  induction s generalizing p res with
  | unit => simpa [Plan.putMeta, MetadataTuple.Shape.bind] using ok
  | atom s => exact ok.putAtom s h f
  | cons s u ih =>
    simpa [Plan.putMeta, MetadataTuple.Shape.bind, Option.bind_assoc] using
      ih (ok.putAtom s h.1 fun x => (f x).1) h.2 (fun x => (f x).2)

def Plan.putList (p : Plan I σ) (wrap : Access α σ → Entry I σ) (f : σ → Nat → α) :
    List (Handle I k) → Nat → Plan I σ
  | [], _ => p
  | h :: hs, i => (p.put h (wrap (.base fun x => f x i))).putList wrap f hs (i + 1)

theorem Works.values (ok : Works p x res) (hs : List (Handle I .value))
    (f : σ → Nat → ValuePtr) (vs : List ValuePtr) (i : Nat)
    (len : vs.length = hs.length) (get : ∀ j (h : j < vs.length), vs[j] = f x (i + j)) :
    Works (p.putList Entry.value f hs i) x (res.bind fun a => a.bindValues hs vs) := by
  induction hs generalizing p res i vs with
  | nil =>
    cases vs <;> simp_all [Plan.putList, Assignment.bindValues]
  | cons h hs ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      have e : v = f x i := by exact get 0 (by simp)
      subst v
      simp only [Plan.putList, Assignment.bindValues, Assignment.bindValue]
      simp only [Option.bind_eq_bind]
      rw [← Option.bind_assoc]
      apply ih (ok.put h (.value (.base fun x => f x i))) vs _ (by simpa using len)
      intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact get (j+1) (by simpa using hj)

theorem Works.types (ok : Works p x res) (hs : List (Handle I .type))
    (f : σ → Nat → TypeAttr) (vs : List TypeAttr) (i : Nat)
    (len : vs.length = hs.length) (get : ∀ j (h : j < vs.length), vs[j] = f x (i + j)) :
    Works (p.putList Entry.type f hs i) x (res.bind fun a => a.bindTypes hs vs) := by
  induction hs generalizing p res i vs with
  | nil =>
    cases vs <;> simp_all [Plan.putList, Assignment.bindTypes]
  | cons h hs ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      have e : v = f x i := by exact get 0 (by simp)
      subst v
      simp only [Plan.putList, Assignment.bindTypes, Assignment.bindType]
      simp only [Option.bind_eq_bind]
      rw [← Option.bind_assoc]
      apply ih (ok.put h (.type (.base fun x => f x i))) vs _ (by simpa using len)
      intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact get (j+1) (by simpa using hj)

theorem badLength (a : Assignment I) (hs : List (Handle I .value)) (vs : List ValuePtr)
    (h : vs.length ≠ hs.length) : a.bindValues hs vs = none := by
  induction hs generalizing a vs with
  | nil => cases vs <;> simp_all [Assignment.bindValues]
  | cons b bs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [Assignment.bindValues]
      cases a.bindValue b v <;> simp [ih _ vs (by simpa using h)]

/-- Skip statically unbound results. If several handles are present,
the first value wins, even when it happens to be a block argument. -/
def firstValue (t : Table I σ) : List (Handle I .value) → Read σ ValuePtr
  | [] => .missing
  | h :: hs =>
    match value t h, firstValue t hs with
    | .missing, rest => rest
    | r, .missing => r
    | .fetch f, .fetch g => .fetch fun x => (f x).orElse fun _ => g x

theorem Agrees.firstValue (ok : Agrees t x a) (hs : List (Handle I .value)) :
    (firstValue t hs).run x = hs.findSome? a.getValue := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [Fast.firstValue, List.findSome?_cons, ← ok.value h, ← ih]
    cases Fast.value t h <;> cases Fast.firstValue t hs <;> simp [Read.run, Option.orElse]
    all_goals split <;> simp_all

def choose (t : Table I σ) (h : Handle I .op) (results : Array (Handle I .value)) :
    Read σ OperationPtr :=
  let root := op t h
  let first := firstValue t results.toList
  .fetch fun x => match root.run x with
    | some y => some y
    | none => do
      let .opResult r ← first.run x | none
      return r.op

theorem Agrees.choose (ok : Agrees t x a) (h : Handle I .op) (rs : Array (Handle I .value)) :
    (choose t h rs).run x = a.findOp h rs := by
  simp only [Read.fetch_eq, Fast.choose, ok.op, ok.firstValue, Array.findSome?_toList, Assignment.findOp]
  cases a.getOp h with
  | some => rfl
  | none =>
    cases rs.findSome? a.getValue with
    | none => rfl
    | some v => cases v <;> rfl

theorem Works.results (ok : Works p x res) (hs : Array (Handle I .value))
    (ptr : σ → OperationPtr) (ctx : IRContext I)
    (len : (ptr x).getNumResults! ctx = hs.size) :
    Works (p.putList Entry.value (fun z i => (ptr z).getResult i) hs.toList 0) x
      (res.bind fun a => a.bindValues hs.toList ((ptr x).getResults! ctx).toList) := by
  apply ok.values _ _ _ _ (by simp [len])
  intro j hj
  rw [Array.getElem_toList, Nat.zero_add]
  exact OperationPtr.getResults!.getElem_eq_getResult (by simpa using hj)

theorem Works.resultTypes (ok : Works p x res) (hs : Array (Handle I .type))
    (ptr : σ → OperationPtr) (ctx : Access (IRContext I) σ)
    (len : (ptr x).getNumResults! (ctx.eval x) = hs.size) :
    Works (p.putList Entry.type (fun z i => ((ptr z).getResult i).getType! (ctx.eval z)) hs.toList 0) x
      (res.bind fun a => a.bindTypes hs.toList ((ptr x).getResultTypes! (ctx.eval x)).toList) := by
  apply ok.types _ _ _ _ (by simp [OperationPtr.getResultTypes!.size_eq_getNumResults!, len])
  intro j hj
  rw [Array.getElem_toList, Nat.zero_add, OperationPtr.getResultTypes!.getElem_eq]

theorem Works.operands (ok : Works p x res) (hs : Array (Handle I .value))
    (ptr : σ → OperationPtr) (ctx : Access (IRContext I) σ)
    (len : (ptr x).getNumOperands! (ctx.eval x) = hs.size) :
    Works (p.putList Entry.value (fun z i => (ptr z).getOperand! (ctx.eval z) i) hs.toList 0) x
      (res.bind fun a => a.bindValues hs.toList ((ptr x).getOperands! (ctx.eval x)).toList) := by
  apply ok.values _ _ _ _ (by simp [len])
  intro j hj
  rw [Array.getElem_toList, Nat.zero_add, OperationPtr.getOperands!.getElem_eq_getOperand!]

def start (t : Table I σ) : Plan I σ := ⟨t, .always⟩

/-- Use one context lookup for all four checks on the candidate. -/
@[inline] def accepts (ctx : IRContext I) (o : OperationPtr) (c : I) (n m : Nat)
    (test : PropertyMatcher c) : Bool :=
  let data := o.get! ctx
  if h : data.opType = c then
    data.results.size == n && data.operands.size == m && test (h ▸ data.properties)
  else false

theorem accepts_eq (ctx : IRContext I) (o : OperationPtr) (c : I) (n m : Nat)
    (test : PropertyMatcher c) :
    accepts ctx o c n m test =
      (decide (o.getOpType! ctx = c) && o.getNumResults! ctx == n &&
      o.getNumOperands! ctx == m && test (o.getProperties! ctx c)) := by
  unfold accepts OperationPtr.getOpType! OperationPtr.getNumResults! OperationPtr.getNumOperands!
    OperationPtr.getProperties!
  by_cases h : (o.get! ctx).opType = c
  · subst c
    simp [HasDialect.toDialectProperties]
  · simp [h]

/-- Preserve the producer lookup until the walk is assembled. Its failure
branches can return directly without allocating an intermediate option. -/
inductive Load (I : Type) [HasOpInfo I] (σ : Type) : Type → Type 1 where
  | custom {α : Type} (f : σ → Option α) : Load I σ α
  | follow (src : Access ValuePtr σ) (ctx : Access (IRContext I) σ) (c : I)
      (n m : Nat) (test : PropertyMatcher c) : Load I σ OperationPtr

@[inline] def Load.run (l : Load I σ α) (x : σ) : Option α :=
  match l with
  | .custom f => f x
  | .follow src ctx c n m test => do
    let .opResult r := src.eval x | none
    guard (r.index == 0 && accepts (ctx.eval x) r.op c n m test)
    return r.op

structure Step (I : Type) [HasOpInfo I] (σ : Type) where
  Data : Type
  load : Load I σ Data
  plan : Plan I (Data × σ)

def Step.OK (s : Step I σ) (x : σ) (a : Option (Assignment I)) : Prop :=
  match s.load.run x with
  | none => a = none
  | some y => Works s.plan (y, x) a

/-- Only declarations that actually produce new data need another capture.
Value declarations can project the type from an existing value. -/
inductive Advance (I : Type) [HasOpInfo I] (σ : Type) where
  | stay (plan : Plan I σ)
  | push (step : Step I σ)

def Advance.OK (s : Advance I σ) (x : σ) (a : Option (Assignment I)) : Prop :=
  match s with
  | .stay p => Works p x a
  | .push step => step.OK x a

/-- The root already has a capture. Producers discovered via their results
use the same port bindings, with one new operation pointer as the source. -/
def ports (p : Plan I σ) (ptr : σ → OperationPtr) (ctx : Access (IRContext I) σ) (c : I)
    (xs : Array (Handle I .value)) (ts : Array (Handle I .type))
    (ph : Handle I (.prop c)) : Plan I σ :=
  let p := p.put ph (.property c (.base fun z => (ptr z).getProperties! (ctx.eval z) c))
  let p := p.putList Entry.type (fun z i => ((ptr z).getResult i).getType! (ctx.eval z)) ts.toList 0
  p.putList Entry.value (fun z i => (ptr z).getOperand! (ctx.eval z) i) xs.toList 0

theorem ports_ok (ptr : σ → OperationPtr) (ctx : Access (IRContext I) σ) (c : I)
    (xs : Array (Handle I .value)) (ts : Array (Handle I .type))
    (test : PropertyMatcher c) (ph : Handle I (.prop c)) (oh : Handle I .op)
    (rs : Array (Handle I .value)) (size : rs.size = ts.size)
    (found : a.findOp oh rs = some (ptr x))
    (h : (ptr x).getNumResults! (ctx.eval x) = rs.size →
      Works p x ((a.bindOp oh (ptr x)).bind fun b =>
        b.bindValues rs.toList ((ptr x).getResults! (ctx.eval x)).toList)) :
    let res := (MatchDecl.operation c xs ts test ph oh rs size).run (ctx.eval x) a
    if accepts (ctx.eval x) (ptr x) c ts.size xs.size test then
      Works (ports p ptr ctx c xs ts ph) x res
    else res = none := by
  simp only [accepts_eq, MatchDecl.run, found, Option.bind_eq_bind, Option.bind_some]
  by_cases len : (ptr x).getNumResults! (ctx.eval x) = ts.size
  · by_cases arity : (ptr x).getNumOperands! (ctx.eval x) = xs.size
    · by_cases code : (ptr x).getOpType! (ctx.eval x) = c
      · cases hp : test ((ptr x).getProperties! (ctx.eval x) c) with
        | false => simp [len, arity, code, guard, failure]
        | true =>
          have h := h (len.trans size.symm)
          have h := h.put ph (.property c (.base fun z => (ptr z).getProperties! (ctx.eval z) c))
          have h := h.resultTypes ts ptr ctx len
          have h := h.operands xs ptr ctx arity
          simpa [ports, len, arity, code, hp, guard, OperationPtr.getResultTypes!.size_eq_getNumResults!,
            Option.bind_assoc, Assignment.bindProperty, Entry.eval, Access.eval] using h
      · simp [code, guard, failure]
    · simp [arity, guard, failure]
  · have bad (b : Assignment I) := badLength b rs.toList ((ptr x).getResults! (ctx.eval x)).toList
      (by simpa [size] using len)
    simp [len, bad, guard, failure]

/-- General lookup for an already-bound operation or a producer reached
through a later result. -/
def producer (t : Table I σ) (ctx : Access (IRContext I) σ) (c : I)
    (xs : Array (Handle I .value)) (ts : Array (Handle I .type))
    (test : PropertyMatcher c) (ph : Handle I (.prop c)) (oh : Handle I .op)
    (rs : Array (Handle I .value)) : Advance I σ :=
  let src := choose t oh rs
  let read := fun x => do
    let o ← src.run x
    guard (accepts (ctx.eval x) o c ts.size xs.size test)
    return o
  let p := (start (liftTable t)).put oh (.op .fst)
  let p := p.putList Entry.value (fun z i => z.1.getResult i) rs.toList 0
  .push ⟨OperationPtr, .custom read, ports p Prod.fst ctx.up c xs ts ph⟩

/-- If the first result already identifies the producer, its index check
also verifies that result binding. Only the remaining results need binding. -/
def anchor (t : Table I σ) (oh : Handle I .op) (rs : Array (Handle I .value)) :
    Option (Access ValuePtr σ × List (Handle I .value)) := do
  let none := t oh.id | none
  let h :: rest := rs.toList | none
  let some (.value src) := t h.id | none
  return (src, rest)

theorem anchor_some {oh : Handle I .op} {rs : Array (Handle I .value)}
    {src : Access ValuePtr σ} {rest : List (Handle I .value)} (h : anchor t oh rs = some (src, rest)) :
    ∃ vh, t oh.id = none ∧ rs.toList = vh :: rest ∧ t vh.id = some (.value src) := by
  unfold anchor at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp at h
  grind

def operation (t : Table I σ) (ctx : Access (IRContext I) σ) (c : I)
    (xs : Array (Handle I .value)) (ts : Array (Handle I .type))
    (test : PropertyMatcher c) (ph : Handle I (.prop c)) (oh : Handle I .op)
    (rs : Array (Handle I .value)) : Advance I σ :=
  if let some (src, rest) := anchor t oh rs then
    let p := (start (liftTable t)).put oh (.op .fst)
    let read := Load.follow src ctx c ts.size xs.size test
    let p := p.putList Entry.value (fun z i => z.1.getResult i) rest 1
    .push ⟨OperationPtr, read, ports p Prod.fst ctx.up c xs ts ph⟩
  else
    producer t ctx c xs ts test ph oh rs

/-- Split out the first result and index the remaining results starting at one. -/
theorem results_cons (o : OperationPtr) (ctx : IRContext I) {rs : Array (Handle I .value)}
    {vh : Handle I .value} {rest : List (Handle I .value)}
    (hrs : rs.toList = vh :: rest) (hl : o.getNumResults! ctx = rs.size) :
    ∃ vs, (o.getResults! ctx).toList = .opResult (o.getResult 0) :: vs ∧
      vs.length = rest.length ∧ ∀ j (hj : j < vs.length), vs[j] = .opResult (o.getResult (1 + j)) := by
  have hsize : rs.size = rest.length + 1 := by simpa using congrArg List.length hrs
  have length : (o.getResults! ctx).toList.length = rest.length + 1 := by simp [hl, hsize]
  cases hvs : (o.getResults! ctx).toList with
  | nil => simp [hvs] at length
  | cons v vs =>
    have get (i : Nat) (hi : i < (v :: vs).length) :
        (v :: vs)[i] = .opResult (o.getResult i) := by
      simp only [← hvs, Array.getElem_toList]
      exact OperationPtr.getResults!.getElem_eq_getResult (by simpa [← hvs] using hi)
    rw [hvs] at length
    refine ⟨vs, ?_, by simpa using length, ?_⟩
    · exact congrArg (· :: vs) (get 0 (by simp))
    · intro j hj
      rw [Nat.add_comm]
      exact get (j + 1) (by simpa using hj)

theorem Agrees.operation (ok : Agrees t x a) (ctx : Access (IRContext I) σ) (c : I)
    (xs : Array (Handle I .value)) (ts : Array (Handle I .type))
    (test : PropertyMatcher c) (ph : Handle I (.prop c)) (oh : Handle I .op)
    (rs : Array (Handle I .value)) (size : rs.size = ts.size) :
    (operation t ctx c xs ts test ph oh rs).OK x
      ((MatchDecl.operation c xs ts test ph oh rs size).run (ctx.eval x) a) := by
  unfold Fast.operation
  split
  next src rest ha =>
    obtain ⟨vh, ho, hrs, hv⟩ := anchor_some ha
    have find : a.findOp oh rs = match src.eval x with
        | .opResult r => some r.op
        | _ => none := by
      simp [Assignment.findOp, Assignment.getOp, ok.get, ho, ← Array.findSome?_toList, hrs,
        Assignment.getValue, hv, Entry.eval]
      cases src.eval x <;> rfl
    simp only [Advance.OK, Step.OK, Load.run]
    cases ev : src.eval x with
    | blockArgument b => simp [MatchDecl.run, find, ev]
    | opResult r =>
      rw [ev] at find
      have hb := bind_spec a oh (.op r.op)
      simp [← ok oh.id, ho] at hb
      obtain ⟨b, hb, eq⟩ := hb
      have diff : vh.id ≠ oh.id := by intro h; rw [h, ho] at hv; contradiction
      have hval := bind_spec b vh (.value (r.op.getResult 0))
      rw [eq, ite_eq_right diff, ← ok, hv] at hval
      simp [Entry.eval, ev, OperationPtr.getResult_def] at hval
      by_cases hi : r.index = 0
      · have hvb : b.bindValue vh (r.op.getResult 0) = some b := by
          have eqr : r = ⟨r.op, 0⟩ := by cases r; simp at hi; simp [hi]
          rw [ite_eq_left eqr] at hval
          exact hval
        have hw := (ok.lift r.op).start.put oh (.op .fst)
        have h := ports_ok (x := (r.op, x)) Prod.fst ctx.up c xs ts test ph oh rs size find
          (p := ((Fast.start (liftTable t)).put oh (.op .fst)).putList Entry.value
            (fun z i => z.1.getResult i) rest 1) (by
            intro hl
            obtain ⟨vs, hvs, l, get⟩ := results_cons r.op (ctx.eval x) hrs hl
            simp only [Entry.eval, Access.eval, hb, Option.bind_some] at hw
            simp only [Access.eval, hvs, hrs, Assignment.bindOp, hb, Option.bind_some, Assignment.bindValues,
              hvb, Option.bind_eq_bind]
            exact hw.values rest (fun z i => z.1.getResult i) vs 1 l get)
        cases he : accepts (ctx.eval x) r.op c ts.size xs.size test <;>
          simpa [Access.eval, guard, hi, he, failure, Fast.start] using h
      · have bad : b.bindValues rs.toList (r.op.getResults! (ctx.eval x)).toList = none := by
          by_cases hl : r.op.getNumResults! (ctx.eval x) = rs.size
          · obtain ⟨vs, hvs, _⟩ := results_cons r.op (ctx.eval x) hrs hl
            have ne : r ≠ ⟨r.op, 0⟩ := fun h => hi (congrArg OpResultPtr.index h)
            simp [hrs, hvs, Assignment.bindValues, Assignment.bindValue, OperationPtr.getResult_def, hval, ne]
          · exact badLength _ _ _ (by simpa using hl)
        simp [hi, guard, failure, MatchDecl.run, find, Assignment.bindOp, hb, bad]
  next =>
    simp only [producer, Advance.OK, Step.OK, Load.run, ok.choose]
    cases found : a.findOp oh rs with
    | none => simp [MatchDecl.run, found]
    | some o =>
      have h := ports_ok (x := (o, x)) Prod.fst ctx.up c xs ts test ph oh rs size found
        (((ok.lift o).start.put oh (.op .fst)).results rs Prod.fst (ctx.eval x))
      cases he : accepts (ctx.eval x) o c ts.size xs.size test <;>
        simpa [Access.eval, guard, he, failure, Fast.start] using h

def compileStep (t : Table I σ) (ctx : Access (IRContext I) σ) : MatchDecl I → Advance I σ
  | .operation c xs ts test ph oh rs _ => operation t ctx c xs ts test ph oh rs
  | .value th vh =>
    match t vh.id with
    | some (.value r) =>
      .stay ((start t).put th (.type (.base fun x => (r.eval x).getType! (ctx.eval x))))
    | _ => .stay ⟨t, .test fun _ => false⟩
  | .type test h =>
    match t h.id with
    | some (.type r) => .stay ⟨t, .test fun x => test (r.eval x)⟩
    | _ => .stay ⟨t, .test fun _ => false⟩
  | @MatchDecl.inspectOperation _ _ _ s h inspect outputs =>
    let r := op t h
    .push ⟨s.shape.Values, .custom (fun x => do inspect (ctx.eval x) (← r.run x)),
      (start (liftTable t)).putMeta s.shape outputs Prod.fst⟩
  | @MatchDecl.applyNative _ _ _ s inputs test =>
    let r := resolve t s.shape inputs
    .stay ⟨t, .test fun x => (r.run x).any test⟩

theorem Agrees.step (ok : Agrees t x a) (ctx : Access (IRContext I) σ) (d : MatchDecl I) :
    (compileStep t ctx d).OK x (d.run (ctx.eval x) a) := by
  cases d with
  | operation c xs ts test ph oh rs size => exact ok.operation ctx c xs ts test ph oh rs size
  | value th vh =>
    simp only [compileStep, MatchDecl.run, Assignment.getValue, ok.get, Option.bind_eq_bind]
    cases t vh.id with
    | none => rfl
    | some e =>
      cases e with
      | value r => exact ok.start.put th (.type (.base fun z => (r.eval z).getType! (ctx.eval z)))
      | _ => rfl
  | type test h =>
    simp only [compileStep, MatchDecl.run, Assignment.getType, ok.get, Option.bind_eq_bind]
    cases t h.id with
    | none => rfl
    | some e =>
      cases e with
      | type r =>
        cases ht : test (r.eval x) <;> simp [Advance.OK, Works, Entry.eval, ht, ok, guard, failure]
      | _ => rfl
  | @inspectOperation _ s h inspect outputs =>
    simp only [Advance.OK, Step.OK, Load.run, compileStep, MatchDecl.run, ok.op,
      MetadataTuple.bind, Option.bind_eq_bind]
    cases a.getOp h with
    | none => rfl
    | some o =>
      simp only [Option.bind_some]
      cases inspect (ctx.eval x) o with
      | none => rfl
      | some v => exact (ok.lift v).start.putMeta s.shape outputs Prod.fst
  | @applyNative _ s inputs test =>
    simp only [Advance.OK, Works, compileStep, Check.test_eq, MatchDecl.run,
      MetadataTuple.resolve, ok.resolve, Option.bind_eq_bind]
    cases s.shape.resolve a inputs with
    | none => rfl
    | some v => cases ht : test v <;> simp [guard, ht, failure, ok]

/-- Only a successful step supplies captures to the next declaration. -/
@[inline] def Step.run (s : Step I σ) (x : σ) : Option (s.Data × σ) := do
  let y ← s.load.run x
  guard (s.plan.check.run (y, x))
  return (y, x)

inductive Related (t : Table I σ) : Option σ → Option (Assignment I) → Prop where
  | miss : Related t none none
  | hit (x : σ) (a : Assignment I) (h : Agrees t x a) : Related t (some x) (some a)

theorem Step.OK.related {s : Step I σ} (ok : s.OK x res) :
    Related s.plan.table (s.run x) res := by
  unfold Step.OK at ok
  unfold Step.run
  cases h : s.load.run x with
  | none => simp [h] at ok; subst res; exact .miss
  | some y =>
    simp only [h, Works] at ok
    split at ok
    next ht =>
      obtain ⟨b, rfl, hb⟩ := ok
      simp [ht, guard]
      exact .hit _ _ hb
    next ht =>
      simp [ht, guard, failure, ok]
      exact .miss

structure Walk (I : Type) [HasOpInfo I] (σ : Type) where
  Output : Type
  table : Table I Output
  run : σ → Option Output

@[noinline] def Walk.cons (s : Step I σ) (tail : Walk I (s.Data × σ)) : Walk I σ :=
  let load := s.load
  let test := s.plan.check
  ⟨tail.Output, tail.table, fun x => do
    let y ← load.run x
    guard (test.run (y, x))
    tail.run (y, x)⟩

theorem Walk.cons_eq (s : Step I σ) (tail : Walk I (s.Data × σ)) :
    Walk.cons s tail = ⟨tail.Output, tail.table, fun x => (s.run x).bind tail.run⟩ := by
  simp [Walk.cons, Step.run, Option.bind_assoc]

@[noinline] def Walk.filter (check : Check σ) (tail : Walk I σ) : Walk I σ :=
  match check with
  | .always => tail
  | .test test => ⟨tail.Output, tail.table, fun x => if test x then tail.run x else none⟩

theorem Walk.filter_eq (check : Check σ) (tail : Walk I σ) :
    Walk.filter check tail =
      ⟨tail.Output, tail.table, fun x => if check.run x then tail.run x else none⟩ := by
  cases check <;> rfl

def walk {σ : Type} (t : Table I σ) (ctx : Access (IRContext I) σ) :
    List (MatchDecl I) → Walk I σ
  | [] => ⟨σ, t, some⟩
  | d :: ds =>
    match compileStep t ctx d with
    | .stay p => Walk.filter p.check (walk p.table ctx ds)
    | .push s => Walk.cons s (walk s.plan.table ctx.up ds)

theorem Agrees.walk (ok : Agrees t x a) (ctx : Access (IRContext I) σ) (ds : List (MatchDecl I)) :
    Related (Fast.walk t ctx ds).table ((Fast.walk t ctx ds).run x)
      (MatchProg.runDecls ds (ctx.eval x) a) := by
  induction ds generalizing σ a with
  | nil => exact .hit _ _ ok
  | cons d ds ih =>
    have hs := ok.step ctx d
    rw [Fast.walk, MatchProg.runDecls]
    cases he : compileStep t ctx d with
    | stay p =>
      simp only [he, Advance.OK, Works] at hs
      dsimp only
      rw [Walk.filter_eq]
      simp only [Option.bind_eq_bind]
      split at hs
      next ht =>
        obtain ⟨b, hb, agree⟩ := hs
        simpa only [ht, ↓reduceIte, hb, Option.bind_some] using ih agree ctx
      next ht =>
        simp only [ht, hs, Option.bind_none]
        exact .miss
    | push s =>
      simp only [he, Advance.OK] at hs
      dsimp only
      rw [Walk.cons_eq]
      simp only [Option.bind_eq_bind]
      have rel := hs.related
      generalize e : s.run x = m, d.run (ctx.eval x) a = n at rel ⊢
      cases rel with
      | miss => exact .miss
      | hit y b agree =>
        have h : y.2 = x := by
          simp [Step.run, Option.bind_eq_some_iff] at e
          grind
        simpa only [Access.eval, h, Option.bind_some] using ih agree ctx.up

def readArray (hs : Array α) (f : α → Read σ β) : Read σ (Array β) :=
  let rs := hs.map f
  .fetch fun x => rs.mapM fun r => r.run x

theorem Agrees.values (ok : Agrees t x a) (hs : Array (Handle I .value)) :
    (readArray hs (Fast.value t)).run x = a.getValues hs := by
  simp only [Read.fetch_eq, readArray, Array.mapM_map, Function.comp_def, ok.value, Assignment.getValues]

theorem Agrees.types (ok : Agrees t x a) (hs : Array (Handle I .type)) :
    (readArray hs (Fast.ty t)).run x = a.getTypes hs := by
  simp only [Read.fetch_eq, readArray, Array.mapM_map, Function.comp_def, ok.ty, Assignment.getTypes]

abbrev Created (I : Type) [HasOpInfo I] (α : Type) :=
  WfIRContext I × Array OperationPtr × α

structure Write (I : Type) [HasOpInfo I] (σ : Type) where
  Data : Type
  load : WfIRContext I → σ → Option (Created I Data)
  plan : Plan I (Data × σ)

def Write.OK (w : Write I σ) (ctx : WfIRContext I) (x : σ)
    (res : Option (Created I (Assignment I))) : Prop :=
  match w.load ctx x with
  | none => res = none
  | some (ctx', ops, y) =>
    ∃ m, Works w.plan (y, x) m ∧ res = m.map (fun a => (ctx', ops, a))

def emitOp (t : Table I σ) (c : I) (xs : Array (Handle I .value))
    (ts : Array (Handle I .type)) (ph : Handle I (.prop c)) (oh : Handle I .op)
    (rs : Array (Handle I .value)) : Write I σ :=
  let operands := readArray xs (value t)
  let types := readArray ts (ty t)
  let properties := prop t ph
  let p : Plan I (OperationPtr × σ) := start (liftTable t)
  let p := p.put oh (.op .fst)
  let p := p.putList Entry.value (fun z i => z.1.getResult i) rs.toList 0
  let load := fun (ctx : WfIRContext I) x => do
    let vs ← operands.run x
    let tys ← types.run x
    let props ← properties.run x
    guard (rs.size = tys.size)
    if h : ∀ v ∈ vs, v.InBounds ctx.raw then
      let (ctx', o) ← WfRewriter.createOp ctx c tys vs #[] #[] props none h
      guard (o.getNumResults! ctx'.raw = rs.size)
      return (ctx', #[o], o)
    else none
  ⟨OperationPtr, load, p⟩

theorem Agrees.emitOp (ok : Agrees t x a) (ctx : WfIRContext I) (c : I)
    (xs : Array (Handle I .value)) (ts : Array (Handle I .type))
    (ph : Handle I (.prop c)) (oh : Handle I .op) (rs : Array (Handle I .value)) :
    (emitOp t c xs ts ph oh rs).OK ctx x
      ((CreateDecl.operation c xs ts ph oh rs).run a ctx) := by
  simp only [Write.OK, Fast.emitOp, CreateDecl.run, ok.values, ok.types, ok.prop,
    Option.bind_eq_bind]
  cases a.getValues xs with
  | none => rfl
  | some vs =>
    cases a.getTypes ts with
    | none => rfl
    | some tys =>
      cases a.getProperty ph with
      | none => rfl
      | some props =>
        by_cases count : rs.size = tys.size
        · simp only [Option.bind_some, guard, ite_eq_left count, Option.pure_def]
          by_cases h : ∀ v ∈ vs, v.InBounds ctx.raw
          · simp only [dite_eq_left h]
            cases WfRewriter.createOp ctx c tys vs #[] #[] props none h with
            | none => rfl
            | some pair =>
              obtain ⟨ctx', o⟩ := pair
              by_cases len : o.getNumResults! ctx'.raw = rs.size
              · simp only [Option.bind_some, ite_eq_left len]
                have h := (ok.lift o).start.put oh (.op .fst)
                refine ⟨_, h.results rs Prod.fst ctx'.raw len, ?_⟩
                simp [Assignment.bindOp, Entry.eval, Access.eval, Option.bind_assoc,
                  Option.map_eq_bind, Function.comp_def]
              · have e (b : Assignment I) :=
                  badLength b rs.toList (o.getResults! ctx'.raw).toList (by simpa using len)
                simp [len, failure, e]
          · simp [h]
        · simp [count, guard, failure]

def write (t : Table I σ) : CreateDecl I → Write I σ
  | .type v h => ⟨Unit, fun ctx _ => some (ctx, #[], ()),
      (start (liftTable t)).put h (.type (.base fun _ => v))⟩
  | .property c v h => ⟨Unit, fun ctx _ => some (ctx, #[], ()),
      (start (liftTable t)).put h (.property c (.base fun _ => v))⟩
  | @CreateDecl.applyNative _ _ _ _ s u inputs f outputs =>
    let r := resolve t s.shape inputs
    ⟨u.shape.Values, fun ctx x => do return (ctx, #[], ← f (← r.run x)),
      (start (liftTable t)).putMeta u.shape outputs Prod.fst⟩
  | .operation c xs ts ph oh rs => emitOp t c xs ts ph oh rs

theorem Agrees.write (ok : Agrees t x a) (ctx : WfIRContext I) (d : CreateDecl I) :
    (write t d).OK ctx x (d.run a ctx) := by
  cases d with
  | operation c xs ts ph oh rs => exact ok.emitOp ctx c xs ts ph oh rs
  | type v h =>
    refine ⟨_, (ok.lift ()).start.put h (.type (.base fun _ => v)), ?_⟩
    simp [CreateDecl.run, Entry.eval, Access.eval, Assignment.bindType, Option.map_eq_bind, Function.comp_def]
  | property c v h =>
    refine ⟨_, (ok.lift ()).start.put h (.property c (.base fun _ => v)), ?_⟩
    simp [CreateDecl.run, Entry.eval, Access.eval, Assignment.bindProperty, Option.map_eq_bind, Function.comp_def]
  | @applyNative _ _ s u inputs f outputs =>
    simp only [Write.OK, Fast.write, CreateDecl.run, MetadataTuple.resolve, MetadataTuple.bind,
      ok.resolve, Option.bind_eq_bind]
    cases s.shape.resolve a inputs with
    | none => rfl
    | some data =>
      simp only [Option.bind_some]
      cases f data with
      | none => rfl
      | some result =>
        refine ⟨_, (ok.lift result).start.putMeta u.shape outputs Prod.fst, ?_⟩
        simp [Option.map_eq_bind, Function.comp_def]

abbrev ReplacementResult (I : Type) [HasOpInfo I] := Created I (Array ValuePtr)

structure Build (I : Type) [HasOpInfo I] (σ : Type) where
  run : WfIRContext I → σ → Option (ReplacementResult I)

@[noinline] def Build.cons (w : Write I σ) (tail : Build I (w.Data × σ)) : Build I σ :=
  -- Keep only the executable projections. Capturing the whole write would
  -- keep its compile-time lookup table alive across a context mutation.
  let load := w.load
  let check := w.plan.check
  ⟨fun ctx x => do
    let (ctx, ops, y) ← load ctx x
    guard (check.run (y, x))
    let (ctx, rest, vals) ← tail.run ctx (y, x)
    return (ctx, ops ++ rest, vals)⟩

-- Keep creation preparation outside the closure over candidate roots.
-- Specializing this call can move the construction of the plan into that closure.
@[noinline, nospecialize] def Build.apply (b : Build I σ) (ctx : WfIRContext I) (x : σ) := b.run ctx x

def build {σ : Type} (t : Table I σ) (r : Replacement I) : List (CreateDecl I) → Build I σ
  | [] =>
    let reads := readArray r.values (value t)
    ⟨fun ctx x => do return (ctx, #[], ← reads.run x)⟩
  | d :: ds =>
    let w := write t d
    Build.cons w (build w.plan.table r ds)

def replace (r : Replacement I) (res : Created I (Assignment I)) :
    Option (ReplacementResult I) := do
  return (res.1, res.2.1, ← res.2.2.getValues r.values)

theorem Agrees.build (ok : Agrees t x a) (ctx : WfIRContext I) (r : Replacement I)
    (ds : List (CreateDecl I)) : (Fast.build t r ds).run ctx x =
      (CreateProg.runDecls ds ctx a).bind (replace r) := by
  induction ds generalizing σ a ctx with
  | nil => simp [Fast.build, CreateProg.runDecls, ok.values, replace]
  | cons d ds ih =>
    have hw := ok.write ctx d
    let w := Fast.write t d
    change w.OK ctx x (d.run a ctx) at hw
    unfold Write.OK at hw
    rw [Fast.build, CreateProg.runDecls]
    simp only [Build.cons, Option.bind_eq_bind]
    cases hz : w.load ctx x with
    | none =>
      simp only [hz] at hw
      simp only [hw, Option.bind_none]
    | some z =>
      obtain ⟨ctx', ops, y⟩ := z
      simp only [hz] at hw
      obtain ⟨m, hm, hd⟩ := hw
      unfold Works at hm
      simp only [hd, Option.bind_some]
      split at hm
      next ht =>
        obtain ⟨a', rfl, h⟩ := hm
        have e := ih h ctx'
        simp only [w] at e ht
        simp only [ht, guard, ite_true, Option.pure_def, Option.bind_some, Option.map_some, e]
        cases CreateProg.runDecls ds ctx' a' with
        | none => rfl
        | some v =>
          obtain ⟨next, rest, b⟩ := v
          simp [replace, Option.bind_assoc]
      next ht =>
        simp only [w] at ht
        simp [guard, failure, ht, hm]

abbrev Seed (I : Type) [HasOpInfo I] := IRContext I × OperationPtr

def initial (h : Handle I .op) : Table I (Seed I) :=
  fun i => if i = h.id then some (.op .snd) else none

theorem initial_ok (ctx : IRContext I) (o : OperationPtr) (n : Nat) (h : Handle I .op) :
    ∃ a, (Assignment.empty I n).bindOp h o = some a ∧ Agrees (initial h) (ctx, o) a := by
  have e (i : Nat) : lookup (Assignment.empty I n) i = none := by
    simp [lookup, Assignment.empty, Array.getElem?_replicate]
    split <;> rfl
  have hb := bind_spec (Assignment.empty I n) h (.op o)
  simp only [e] at hb
  obtain ⟨a, ha, he⟩ := hb
  refine ⟨a, ha, fun i => ?_⟩
  rw [he]
  simp only [initial]
  split <;> rfl

/-- The first declaration usually describes the root. Check it before
allocating captures, using the same lookup for opcode, arity and properties.
An arbitrary program can also start with a different operation. -/
inductive Gate (I : Type) [HasOpInfo I] where
  | any
  | code (c : I)
  | root (c : I) (n m : Nat) (test : PropertyMatcher c)

structure Prepared (I : Type) [HasOpInfo I] where
  gate : Gate I
  body : Walk I (Seed I)

def rootPlan (t : Table I (Seed I)) (c : I)
    (xs : Array (Handle I .value)) (ts : Array (Handle I .type))
    (ph : Handle I (.prop c)) (rs : Array (Handle I .value)) : Plan I (Seed I) :=
  let p := (start t).putList Entry.value (fun z i => z.2.getResult i) rs.toList 0
  ports p Prod.snd .fst c xs ts ph

def prepare (p : MatchProg I α) : Prepared I :=
  let t := initial p.rootHandle
  match p.decls with
  | .operation c xs ts test ph oh rs _ :: ds =>
    if oh.id = p.rootHandle.id then
      let plan := rootPlan t c xs ts ph rs
      ⟨.root c ts.size xs.size test, Walk.filter plan.check (walk plan.table .fst ds)⟩
    else ⟨.code c, walk t .fst p.decls⟩
  | _ => ⟨.any, walk t .fst p.decls⟩

@[inline] def probe (gate : Gate I) (run : Seed I → Option σ)
    (ctx : IRContext I) (o : OperationPtr) : Option σ := do
  match gate with
  | .any => pure ()
  | .code c => guard (o.getOpType! ctx = c)
  | .root c n m test => guard (accepts ctx o c n m test)
  run (ctx, o)

theorem prepare_ok (p : MatchProg I α) (ctx : IRContext I) (o : OperationPtr) :
    Related (prepare p).body.table (probe (prepare p).gate (prepare p).body.run ctx o) (p.run ctx o) := by
  obtain ⟨a, ha, ok⟩ := initial_ok ctx o p.numHandles p.rootHandle
  have h := ok.walk .fst p.decls
  unfold prepare MatchProg.run
  rw [ha]
  cases hd : p.decls with
  | nil => rw [hd] at h; exact h
  | cons d ds =>
    rw [hd] at h
    cases d with
    | operation c xs ts test ph oh rs size =>
      dsimp only
      by_cases he : oh.id = p.rootHandle.id
      · rw [ite_eq_left he]
        have hr : initial p.rootHandle oh.id = some (.op .snd) := by simp [initial, he]
        have found : a.findOp oh rs = some o := by
          rw [Assignment.findOp, Assignment.getOp, ok.get, hr]; rfl
        have hb := bind_spec a oh (.op o)
        simp [← ok oh.id, hr, Entry.eval, Access.eval] at hb
        have hw : Works (start (initial p.rootHandle)) (ctx, o) (a.bindOp oh o) := by
          rw [Assignment.bindOp, hb]; exact ok.start
        have hp := ports_ok (x := (ctx, o)) Prod.snd .fst c xs ts test ph oh rs size found
          (hw.results rs Prod.snd ctx)
        let plan := rootPlan (initial p.rootHandle) c xs ts ph rs
        let res := (MatchDecl.operation c xs ts test ph oh rs size).run ctx a
        change (if accepts ctx o c ts.size xs.size test then Works plan (ctx, o) res else res = none) at hp
        rw [Walk.filter_eq]
        simp only [probe, MatchProg.runDecls, Option.bind_eq_bind]
        by_cases code : o.getOpType! ctx = c
        · simp only [guard, code, ↓reduceIte, Option.pure_def, Option.bind_some]
          cases ht : accepts ctx o c ts.size xs.size test with
          | false =>
            simp only [ht, Bool.false_eq_true, ↓reduceIte] at hp
            simp [failure, show (MatchDecl.operation c xs ts test ph oh rs size).run ctx a = none from hp]
            exact .miss
          | true =>
            simp only [ht, ↓reduceIte, Works] at hp
            split at hp
            next ht =>
              obtain ⟨b, hb, agree⟩ := hp
              unfold plan at ht
              unfold res at hb
              simpa only [ht, hb, ↓reduceIte, Access.eval, Option.pure_def, Option.bind_some, plan] using
                agree.walk .fst ds
            next ht =>
              unfold plan at ht
              unfold res at hp
              simp [ht, hp]
              exact .miss
        · simp [guard, failure, accepts_eq, code]
          exact .miss
      · rw [ite_eq_right he]
        by_cases code : o.getOpType! ctx = c
        · simpa [probe, code, guard, Access.eval] using h
        · simp [probe, code, guard, failure]; exact .miss
    | _ => exact h

end Veir.Puddle.Fast

namespace Veir.Puddle

open Fast

public section

variable {I : Type} [HasOpInfo I]

/-- Package the closure so the native compiler cannot eta-expand preparation
into the loop over candidates. -/
structure CompiledTest (I : Type) [HasOpInfo I] where
  run : IRContext I → OperationPtr → Bool

/-- Compile a Puddle matcher to a predicate, for clients that only need to
know whether the matcher accepts a candidate. -/
def MatchProg.compileTest (p : MatchProg I α) : CompiledTest I :=
  let m := prepare p
  let gate := m.gate
  let run := m.body.run
  ⟨fun ctx o => (probe gate run ctx o).isSome⟩

theorem MatchProg.compileTest_eq (p : MatchProg I α) (ctx : IRContext I) (o : OperationPtr) :
    p.compileTest.run ctx o = (p.run ctx o).isSome := by
  simp only [compileTest]
  have h := prepare_ok p ctx o
  generalize probe _ _ ctx o = m, p.run ctx o = n at h ⊢
  cases h <;> rfl

structure CompiledLocal (I : Type) [HasOpInfo I] where
  run : LocalRewritePattern I

/-- Compile before entering the rewrite loop. Rejection and fatal creation
errors remain distinct, as in `Pattern.interpret`. -/
def Pattern.compileLocal (p : Pattern I) : CompiledLocal I :=
  let m := prepare p.matcher
  let gate := m.gate
  let run := m.body.run
  let create := build m.body.table p.replacement p.creation.decls
  ⟨fun ctx o => do
    let some x := probe gate run ctx.raw o | return (ctx, none)
    let (ctx', ops, values) ← create.apply ctx x
    return (ctx', some (ops, values))⟩

theorem Pattern.compileLocal_eq (p : Pattern I) : p.compileLocal.run = p.interpret := by
  funext ctx o
  have h := prepare_ok p.matcher ctx.raw o
  simp only [compileLocal, interpret, Build.apply]
  generalize probe _ _ ctx.raw o = m, p.matcher.run ctx.raw o = n at h ⊢
  cases h with
  | miss => rfl
  | hit x a ok =>
    simp only [ok.build, CreateProg.run]
    cases CreateProg.runDecls p.creation.decls ctx a with
    | none => rfl
    | some v =>
      obtain ⟨ctx', ops, b⟩ := v
      simp only [Option.bind_some, Fast.replace, Option.bind_eq_bind]
      cases b.getValues p.replacement.values <;> rfl

/-- Compile an ordinary Puddle pattern once and reuse the resulting closure
for each candidate. The matcher and creator share captures without allocating
an assignment array. -/
def Pattern.compileFast (p : Pattern I) : CompiledPattern I :=
  ⟨RewritePattern.fromLocalRewrite p.compileLocal.run⟩

/-- Transfer any result about the standard compiled pattern to the fast path. -/
theorem Pattern.compileFast_eq (p : Pattern I) : p.compileFast = p.compile := by
  rw [compileFast, compileLocal_eq, compile]

end
end Veir.Puddle
