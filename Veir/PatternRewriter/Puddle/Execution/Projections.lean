module

public import Veir.PatternRewriter.Puddle.Execution
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToFlat
import all Veir.IR.Basic
import all Veir.IR.OpCode

/-! # Compiling Puddle's assignment away

Each handle denotes a projection from the current captures. The compiler
resolves projections while walking the declarations. Fresh bindings extend
this compile-time table. Repeated bindings emit a run-time equality test.
The interpreter accepts sparse or aliased handle IDs, so we establish
agreement pointwise for every handle.

`Agrees` relates successful captures to a reference assignment. `Works`
also accounts for binding failure. The matching walk preserves this
relation, and creation consumes the final captures to produce exactly
the reference context, operations and replacements.

`Execution.Basic` supplies the projections for the matched graph. The
remaining declarations are guards and inspections. Only inspections
can introduce new captures before creation.

Accessing earlier captures through many inspections can take quadratic time.
-/

namespace Veir.Puddle.Assignment

variable {I : Type} [HasOpInfo I] {k : HandleType I}

def lookup (a : Assignment I) (i : Nat) := a.bindings[i]?.join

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

end Veir.Puddle.Assignment

namespace Veir.Puddle.Projections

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

open Assignment (lookup bind_spec badLength)

def Agrees (t : Table I σ) (x : σ) (a : Assignment I) : Prop :=
  ∀ i, (t i).map (·.eval x) = lookup a i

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
  rw [Projections.op, Assignment.getOp, ok.get]
  cases t h.id with
  | none => rfl
  | some b => cases b <;> rfl

theorem Agrees.value (ok : Agrees t x a) (h : Handle I .value) :
    (value t h).run x = a.getValue h := by
  rw [Projections.value, Assignment.getValue, ok.get]
  cases t h.id with
  | none => rfl
  | some b => cases b <;> rfl

theorem Agrees.ty (ok : Agrees t x a) (h : Handle I .type) :
    (ty t h).run x = a.getType h := by
  rw [Projections.ty, Assignment.getType, ok.get]
  cases t h.id with
  | none => rfl
  | some b => cases b <;> rfl

theorem Agrees.prop (ok : Agrees t x a) {c : I} (h : Handle I (.prop c)) :
    (prop t h).run x = a.getProperty h := by
  rw [Projections.prop, Assignment.getProperty, ok.get]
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
  | cons s u ih => simp [Projections.resolve, MetadataTuple.Shape.resolve, ok.atom, ih]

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

theorem Works.results (ok : Works p x res) (hs : Array (Handle I .value))
    (ptr : σ → OperationPtr) (ctx : IRContext I)
    (len : (ptr x).getNumResults! ctx = hs.size) :
    Works (p.putList Entry.value (fun z i => (ptr z).getResult i) hs.toList 0) x
      (res.bind fun a => a.bindValues hs.toList ((ptr x).getResults! ctx).toList) := by
  apply ok.values _ _ _ _ (by simp [len])
  intro j hj
  rw [Array.getElem_toList, Nat.zero_add]
  exact OperationPtr.getResults!.getElem_eq_getResult (by simpa using hj)

def start (t : Table I σ) : Plan I σ := ⟨t, .always⟩

inductive Related (t : Table I σ) : Option σ → Option (Assignment I) → Prop where
  | miss : Related t none none
  | hit (x : σ) (a : Assignment I) (h : Agrees t x a) : Related t (some x) (some a)

structure Walk (I : Type) [HasOpInfo I] (σ : Type) where
  Output : Type
  table : Table I Output
  run : σ → Option Output

/-- Compile checks in source order. The recipe carries a proof that the
structural cases in the last branch cannot occur. -/
def walk {σ : Type} (t : Table I σ) (ctx : Access (IRContext I) σ) :
    List (MatchDecl I) → Walk I σ
  | [] => ⟨σ, t, some⟩
  | (@MatchDecl.applyNative _ _ _ s inputs test) :: ds =>
    let r := resolve t s.shape inputs
    let tail := walk t ctx ds
    ⟨tail.Output, tail.table, fun x => do
      guard (test (← r.run x))
      tail.run x⟩
  | (@MatchDecl.inspectOperation _ _ _ s h inspect outputs) :: ds =>
    let r := op t h
    let p : Plan I (s.shape.Values × σ) := (start (liftTable t)).putMeta s.shape outputs Prod.fst
    let tail := walk p.table ctx.up ds
    let check := p.check
    ⟨tail.Output, tail.table, fun x => do
      let v ← inspect (ctx.eval x) (← r.run x)
      guard (check.run (v, x))
      tail.run (v, x)⟩
  | _ => ⟨σ, t, fun _ => none⟩

theorem Agrees.walk (ok : Agrees t x a) (ctx : Access (IRContext I) σ) (ds : List (MatchDecl I))
    (hd : ds.all Scoped.deferred = true) :
    Related (Projections.walk t ctx ds).table ((Projections.walk t ctx ds).run x)
      (MatchProg.runDecls ds (ctx.eval x) a) := by
  induction ds generalizing σ a with
  | nil => exact .hit _ _ ok
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hd
    cases d with
    | @applyNative _ s inputs test =>
      simp only [Projections.walk, MatchProg.runDecls, MatchDecl.run, MetadataTuple.resolve,
        ok.resolve, Option.bind_eq_bind]
      cases s.shape.resolve a inputs with
      | none => exact .miss
      | some v =>
        cases ht : test v
        · simp [ht, guard, failure]
          exact .miss
        · simpa [ht, guard] using ih ok ctx hd.2
    | @inspectOperation _ s h inspect outputs =>
      simp only [Projections.walk, MatchProg.runDecls, MatchDecl.run, ok.op,
        MetadataTuple.bind, Option.bind_eq_bind]
      cases a.getOp h with
      | none => exact .miss
      | some o =>
        simp only [Option.bind_some]
        cases inspect (ctx.eval x) o with
        | none => exact .miss
        | some v =>
          have hv := (ok.lift v).start.putMeta s.shape outputs Prod.fst
          simp only [Works, Option.bind_some] at hv
          split at hv
          next ht =>
            obtain ⟨b, hb, agree⟩ := hv
            simpa [Projections.start, ht, guard, hb, Access.eval] using ih agree ctx.up hd.2
          next ht =>
            simp [Projections.start, ht, hv, guard, failure]
            exact .miss
    | _ => simp [Scoped.deferred, Scoped.structural] at hd

def readArray (hs : Array α) (f : α → Read σ β) : Read σ (Array β) :=
  let rs := hs.map f
  .fetch fun x => rs.mapM fun r => r.run x

theorem Agrees.values (ok : Agrees t x a) (hs : Array (Handle I .value)) :
    (readArray hs (Projections.value t)).run x = a.getValues hs := by
  simp only [Read.fetch_eq, readArray, Array.mapM_map, Function.comp_def, ok.value, Assignment.getValues]

theorem Agrees.types (ok : Agrees t x a) (hs : Array (Handle I .type)) :
    (readArray hs (Projections.ty t)).run x = a.getTypes hs := by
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
  simp only [Write.OK, Projections.emitOp, CreateDecl.run, ok.values, ok.types, ok.prop,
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
    simp only [Write.OK, Projections.write, CreateDecl.run, MetadataTuple.resolve, MetadataTuple.bind,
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
    (ds : List (CreateDecl I)) : (Projections.build t r ds).run ctx x =
      (CreateProg.runDecls ds ctx a).bind (replace r) := by
  induction ds generalizing σ a ctx with
  | nil => simp [Projections.build, CreateProg.runDecls, ok.values, replace]
  | cons d ds ih =>
    have hw := ok.write ctx d
    let w := Projections.write t d
    change w.OK ctx x (d.run a ctx) at hw
    unfold Write.OK at hw
    rw [Projections.build, CreateProg.runDecls]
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

end Veir.Puddle.Projections
