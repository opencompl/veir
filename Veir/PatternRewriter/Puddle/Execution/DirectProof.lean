module
public import Veir.PatternRewriter.Puddle.Execution.Direct
import all Veir.PatternRewriter.Puddle.Execution.Direct
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Puddle.Execution.Projections
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToFlat
import all Veir.PatternRewriter.Puddle.Execution
import all Veir.IR.Basic
import all Veir.IR.OpCode

/-! # Correctness of direct compilation

The compiler can reject a rule at preparation time if a required reader
is missing. A successful structural match supplies every graph export
and leaves all subsequent handles fresh. Thus preparation cannot reject
a hit, even if a native function later fails during creation.

`Ready` tracks the availability of readers. `Agrees` compares the values
they read with the reference assignment. The continuation lemmas preserve
both across changes to the type of the captures.
-/

namespace Veir.Puddle.Scoped.Direct
open Execution
open Assignment (lookup)

universe u v
variable {σ τ ρ A B : Type} {F : Type → Type u} {G : Type → Type v}
abbrev Store := Assignment OpCode
variable {a b d : Store} {m n : Nat}

/-- A successful bind never changes a previous binding. -/
def Ext (a b : Store) := ∀ i, lookup a i ≠ none → lookup b i = lookup a i

/-- All handles from `n` onwards are unbound. -/
def Fresh (a : Store) (n : Nat) := ∀ i, n ≤ i → lookup a i = none

theorem Ext.refl : Ext a a := fun _ _ => rfl

theorem Ext.trans (h : Ext a b) (j : Ext b d) : Ext a d := by
  intro i hi
  rw [j i (by rw [h i hi]; exact hi), h i hi]

theorem Fresh.put (ha : Fresh a n) (k : HandleType OpCode) (v : Binding OpCode) :
    ∃ b, a.bind (handleType := k) ⟨n⟩ v = some b ∧ Ext a b ∧ Fresh b (n+1) ∧
      lookup b n = some v := by
  have h := Assignment.bind_spec a (⟨n⟩ : Handle OpCode k) v
  simp only [ha n (Nat.le_refl _)] at h
  obtain ⟨b, eq, get⟩ := h
  refine ⟨b, eq, ?_, ?_, by simp [get]⟩
  · intro i hi
    exact (get i).trans (ite_eq_right (show i ≠ n by rintro rfl; exact hi (ha _ (Nat.le_refl _))))
  · intro i hi
    rw [get, ite_eq_right (show i ≠ n by omega), ha i (by omega)]

/-- A predicate on every handle of a possibly nested scope. -/
def All (P : ∀ k, Handle OpCode k → Prop) : (s : Shape) → s.H → Prop
  | .unit, _ => True
  | .op, h | .value, h | .type, h | .prop _, h => P _ h
  | .pair l r, h => All P l h.1 ∧ All P r h.2

theorem All.ref {P : ∀ k, Handle OpCode k → Prop} {h : Γ.H}
    (ok : All P Γ h) (r : Ref Γ α) : All P α (r.eval h) := by
  induction r with
  | input => exact ok
  | unit => trivial
  | pair _ _ l r => exact ⟨l, r⟩
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2

theorem allFresh (P : ∀ k, Handle OpCode k → Prop) (i n : Nat) :
    All P (many n) (fresh i n) ↔ ∀ h ∈ flatten n (fresh i n), P _ h := by
  induction n generalizing i with
  | zero => simp [All, flatten]
  | succ n ih => simp [All, flatten, fresh, ih]

abbrev Below (n : Nat) := All (fun _ h => h.id < n)

theorem smallFresh (h : m + n ≤ i) : Below i (many n) (fresh m n) := by
  induction n generalizing m with
  | zero => trivial
  | succ n ih => exact ⟨show m < i by omega, ih (m := m+1) (by omega)⟩

theorem next_ge (q : MatchProg .structural Γ α) (hs : Γ.H) (n : Nat) : n ≤ (q.lower hs n).next := by
  cases q with
  | bind x y => exact Nat.le_trans (next_ge x hs n) (next_ge y _ _)
  | scope _ body => exact next_ge body _ _
  | _ => simp [MatchProg.lower] <;> omega

theorem below_graph (q : MatchProg .structural Γ α) (hs : Γ.H) (n N : Nat)
    (ok : Below N Γ hs) (hi : (q.lower hs n).next ≤ N) :
    n ≤ N ∧ Below N α (q.lower hs n).out := by
  cases q with
  | ret r => exact ⟨hi, ok.ref r⟩
  | scope r body => exact below_graph body _ n N (ok.ref r) hi
  | bind x y =>
    have mid : (x.lower hs n).next ≤ N := by
      exact Nat.le_trans (next_ge y _ _) hi
    obtain ⟨hn, hx⟩ := below_graph x hs n N ok mid
    exact ⟨hn, (below_graph y _ _ N ⟨hx, ok⟩ hi).2⟩
  | op o =>
    change n+2+o.resultTypes.length ≤ N at hi
    exact ⟨by omega, ⟨by change n < N; omega, by change n+1 < N; omega⟩, smallFresh hi⟩
  | type | value =>
    change n+1 ≤ N at hi
    exact ⟨by omega, hi⟩

def Bound (a : Store) : {k : HandleType OpCode} → Handle OpCode k → Prop
  | .op, h => (a.getOp h).isSome
  | .value, h => (a.getValue h).isSome
  | .type, h => (a.getType h).isSome
  | .prop _, h => (a.getProperty h).isSome

theorem Ext.keep (e : Ext a b) {k} (h : Handle OpCode k) (ok : Bound a h) :
    b.getBinding h = a.getBinding h := by
  apply e
  intro he
  change a.getBinding h = none at he
  cases k <;> simp [Bound, Assignment.getOp, Assignment.getValue, Assignment.getType,
    Assignment.getProperty, he] at ok

theorem Ext.bound (e : Ext a b) {k} (h : Handle OpCode k) (ok : Bound a h) :
    Bound b h := by
  cases k <;> simpa only [Bound, Assignment.getOp, Assignment.getValue, Assignment.getType,
    Assignment.getProperty, e.keep h ok] using ok

theorem bind_ok {k} {h : Handle OpCode k} {v : Binding OpCode}
    (run : a.bind h v = some b) (f : Fresh a n) (lt : h.id < n) :
    Ext a b ∧ Fresh b n ∧ lookup b h.id = some v := by
  have spec := Assignment.bind_spec a h v
  cases eq : lookup a h.id with
  | some old =>
    rw [eq] at spec
    simp only [spec] at run
    split at run <;> simp_all [Ext.refl]
  | none =>
    rw [eq] at spec
    obtain ⟨d, hd, get⟩ := spec
    rw [run] at hd
    cases hd
    refine ⟨?_, ?_, by simp [get]⟩
    · intro i hi
      rw [get, ite_eq_right (by rintro rfl; contradiction)]
    · intro i hi
      rw [get, ite_eq_right (by omega), f i hi]

theorem bindValues_ok {hs : List (Handle OpCode .value)} {vs}
    (run : a.bindValues hs vs = some b) (f : Fresh a n) (lt : ∀ h ∈ hs, h.id < n) :
    Ext a b ∧ Fresh b n ∧ ∀ h ∈ hs, Bound b h := by
  induction hs generalizing a vs with
  | nil =>
    cases vs <;> simp [Assignment.bindValues] at run
    subst b
    exact ⟨.refl, f, by simp⟩
  | cons h hs ih =>
    cases vs <;> simp only [Assignment.bindValues, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    · contradiction
    obtain ⟨d, hd, rest⟩ := run
    obtain ⟨e, fd, get⟩ := bind_ok hd f (lt h (by simp))
    obtain ⟨e', fb, all⟩ := ih rest fd (fun i hi => lt i (by simp [hi]))
    refine ⟨e.trans e', fb, ?_⟩
    rw [List.forall_mem_cons]
    refine ⟨e'.bound _ ?_, all⟩
    simp [Bound, Assignment.getValue, show d.getBinding h = _ from get]

theorem bindTypes_ok {hs : List (Handle OpCode .type)} {ts}
    (run : a.bindTypes hs ts = some b) (f : Fresh a n) (lt : ∀ h ∈ hs, h.id < n) :
    Ext a b ∧ Fresh b n := by
  induction hs generalizing a ts with
  | nil =>
    cases ts <;> simp [Assignment.bindTypes] at run
    subst b
    exact ⟨.refl, f⟩
  | cons h hs ih =>
    cases ts <;> simp only [Assignment.bindTypes, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    · contradiction
    obtain ⟨d, hd, rest⟩ := run
    obtain ⟨e, fd, _⟩ := bind_ok hd f (lt h (by simp))
    obtain ⟨e', fb⟩ := ih rest fd (fun i hi => lt i (by simp [hi]))
    exact ⟨e.trans e', fb⟩

theorem operation_ok (o : OperationPattern Γ) {hs : Γ.H} {i : Nat} {ctx : Context}
    (run : (o.decl hs i).run ctx a = some b) (f : Fresh a n)
    (lt : Below n Γ hs) (hi : i+2+o.resultTypes.length ≤ n) :
    Ext a b ∧ Fresh b n ∧ ∀ d, Ext b d →
      All (@Bound d) o.nonRootOutputs ((⟨i⟩, ⟨i+1⟩), fresh (i+2) o.resultTypes.length) := by
  simp only [OperationPattern.decl, MatchDecl.run, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at run
  obtain ⟨ptr, _, a₁, ho, a₂, hr, _, _, _, _, a₃, hp, _, _, a₄, ht, _, _, hx⟩ := run
  obtain ⟨e₁, f₁, op⟩ := bind_ok ho f (show i < n by omega)
  obtain ⟨e₂, f₂, vs⟩ := bindValues_ok hr f₁ ((allFresh _ _ _).mp (smallFresh hi))
  obtain ⟨e₃, f₃, prop⟩ := bind_ok hp f₂ (show i+1 < n by omega)
  obtain ⟨e₄, f₄⟩ := bindTypes_ok ht f₃ (by
    simp only [List.forall_mem_map]; exact fun r _ => lt.ref r)
  obtain ⟨e₅, fb, _⟩ := bindValues_ok hx f₄ (by
    simp only [List.forall_mem_map]; exact fun r _ => lt.ref r)
  refine ⟨e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅))), fb, fun d ed => ?_⟩
  have ep := e₄.trans (e₅.trans ed)
  have ev := e₃.trans ep
  refine ⟨⟨(e₂.trans ev).bound (k := .op) ⟨i⟩ ?_, ep.bound (k := .prop o.code) ⟨i+1⟩ ?_⟩,
    (allFresh _ _ _).mpr (fun h mem => ev.bound h (vs h mem))⟩
  · simp [Bound, Assignment.getOp, show a₁.getBinding (⟨i⟩ : Handle OpCode .op) = _ from op]
  · simp [Bound, Assignment.getProperty,
      show a₃.getBinding (⟨i+1⟩ : Handle OpCode (.prop o.code)) = _ from prop]

private theorem bind_id (o : Option A) : o.bind (fun x => some x) = o := by cases o <;> rfl

/-- The graph runs backwards. Its outputs must be usable in the final
assignment, once the earlier declarations have also run. -/
theorem graph_ok {a b : Store} (q : MatchProg .structural Γ α) (hs : Γ.H) (i : Nat) {ctx : Context}
    (run : Puddle.MatchProg.runDecls (q.lower hs i).decls.reverse ctx a = some b)
    (f : Fresh a n) (lt : Below n Γ hs) (hi : (q.lower hs i).next ≤ n) :
    Ext a b ∧ Fresh b n ∧ ∀ d, Ext b d → All (@Bound d) Γ hs →
      All (@Bound d) α (q.lower hs i).out := by
  cases q with
  | scope r body =>
    obtain ⟨e, fb, out⟩ := graph_ok body _ i run f (lt.ref r) hi
    exact ⟨e, fb, fun d ed ok => out d ed (ok.ref r)⟩
  | bind x y =>
    simp only [MatchProg.lower, List.reverse_append, run_append, Option.bind_eq_some_iff] at run
    obtain ⟨c, hy, hx⟩ := run
    have mid := Nat.le_trans (next_ge y _ _) hi
    have low := (below_graph x hs i n lt mid).2
    obtain ⟨ey, fc, oy⟩ := graph_ok y _ _ hy f ⟨low, lt⟩ hi
    obtain ⟨ex, fb, ox⟩ := graph_ok x hs i hx fc lt mid
    exact ⟨ey.trans ex, fb, fun d ed ok => oy d (ex.trans ed) ⟨ox d ed ok, ok⟩⟩
  | ret r =>
    change some a = some b at run
    cases run
    exact ⟨.refl, f, fun _ _ ok => ok.ref r⟩
  | op o =>
    simp only [MatchProg.lower, List.reverse_singleton, Puddle.MatchProg.runDecls,
      Option.bind_eq_bind, bind_id] at run
    obtain ⟨e, fb, out⟩ := operation_ok o run f lt hi
    exact ⟨e, fb, fun d ed _ => out d ed⟩
  | value ty =>
    simp only [MatchProg.lower, List.reverse_singleton, Puddle.MatchProg.runDecls, MatchDecl.run,
      Option.bind_eq_bind, bind_id, Option.bind_eq_some_iff] at run
    obtain ⟨v, hv, h⟩ := run
    obtain ⟨e, fb, _⟩ := bind_ok h f (lt.ref ty)
    refine ⟨e, fb, fun d ed _ => (e.trans ed).bound (k := .value) ⟨i⟩ ?_⟩
    simp [Bound, hv]
  | type test =>
    simp only [MatchProg.lower, List.reverse_singleton, Puddle.MatchProg.runDecls, MatchDecl.run,
      Option.bind_eq_bind, bind_id, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run
    obtain ⟨t, ht, _, _, rfl⟩ := run
    refine ⟨.refl, f, fun d ed _ => ed.bound (k := .type) ⟨i⟩ ?_⟩
    simp [Bound, ht]

/-! ## Scoped readers and metadata -/

def Agrees (eval : ∀ {X : Type}, F X → X) (a : Assignment OpCode) :
    (s : Shape) → Env F s → s.H → Prop
  | .unit, _, _ => True
  | .op, e, h => e.op.map eval = a.getOp h
  | .value, e, h => e.val.map eval = a.getValue h
  | .type, e, h => e.ty.map eval = a.getType h
  | .prop _, e, h => e.property.map eval = a.getProperty h
  | .pair l r, e, h => Agrees eval a l e.fst h.1 ∧ Agrees eval a r e.snd h.2

theorem graph_agrees {p : Plan} {x : Captures} {a : Assignment OpCode}
    (ok : p.Agrees x a) (s : Shape) (h : s.H) :
    Agrees (F := Read Captures) (fun f => f x) a s (.graph p h id) h := by
  induction s with
  | unit => trivial
  | pair l r i j => exact ⟨i h.1, j h.2⟩
  | prop c =>
    simp only [Agrees, Env.property, Assignment.getProperty, ok.get]
    cases p.origins[h.id]? with
    | none => rfl
    | some e =>
      cases e with
      | property d i =>
        by_cases eq : c = d
        · subst d; simp [Entry.eval]
        · simp [eq, Ne.symm eq, Entry.eval]
      | _ => rfl
  | _ =>
    simp only [Agrees, Env.op, Env.ty, Env.val, Assignment.getOp, Assignment.getType,
      Assignment.getValue, ok.get]
    cases p.origins[h.id]? with
    | none => rfl
    | some e => cases e <;> rfl

theorem project_agrees {eval : ∀ {X : Type}, F X → X} {a : Assignment OpCode}
    {env : Env F Γ} {h : Γ.H} (ok : Agrees eval a Γ env h) (r : Ref Γ α) :
    Agrees eval a α (project env r) (r.eval h) := by
  induction r with
  | input => exact ok
  | unit => trivial
  | pair _ _ l r => exact ⟨l, r⟩
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2

/-- All projections needed by the compiler exist, independently of
whether any particular check or native function will succeed. -/
def Ready : (s : Shape) → Env F s → Prop
  | .unit, _ => True
  | .op, e => e.op.isSome
  | .value, e => e.val.isSome
  | .type, e => e.ty.isSome
  | .prop _, e => e.property.isSome
  | .pair l r, e => Ready l e.fst ∧ Ready r e.snd

variable {ev : ∀ {X}, F X → X} {hs : Γ.H} {env : Env F Γ}

theorem ready (ok : Agrees ev a Γ env hs) (bound : All (@Bound a) Γ hs) : Ready Γ env := by
  induction Γ with
  | unit => trivial
  | pair _ _ l r => exact ⟨l ok.1 bound.1, r ok.2 bound.2⟩
  | _ =>
    simp only [All, Bound] at bound
    simp only [Agrees] at ok
    simpa only [Ready, ← ok, Option.isSome_map] using bound

theorem Ready.ref (ok : Ready Γ env) (r : Ref Γ α) : Ready α (project env r) := by
  induction r with
  | input => exact ok
  | unit => trivial
  | pair _ _ l r => exact ⟨l, r⟩
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2

theorem Agrees.ext (ok : Agrees ev a Γ env hs) (live : Ready Γ env) (e : Ext a b) :
    Agrees ev b Γ env hs := by
  induction Γ with
  | unit => trivial
  | pair _ _ l r => exact ⟨l ok.1 live.1, r ok.2 live.2⟩
  | _ =>
    simp only [Agrees] at ok ⊢
    have h : All (@Bound a) _ hs := by
      simpa only [All, Bound, ← ok, Option.isSome_map, Ready] using live
    simp only [Assignment.getOp, Assignment.getValue, Assignment.getType, Assignment.getProperty,
      e.keep _ h] at ok ⊢
    exact ok

theorem convert_fst (f : ∀ {X}, F X → G X) (e : Env F (.pair α β)) :
    (convert f e).fst = convert f e.fst := by cases e <;> rfl

theorem convert_snd (f : ∀ {X}, F X → G X) (e : Env F (.pair α β)) :
    (convert f e).snd = convert f e.snd := by cases e <;> rfl

theorem Ready.converted (ok : Ready Γ env) (f : ∀ {X}, F X → G X) :
    Ready Γ (convert f env) := by
  induction Γ with
  | unit => trivial
  | pair _ _ l r => simp only [Ready, convert_fst, convert_snd]; exact ⟨l ok.1, r ok.2⟩
  | _ =>
    cases env <;> simp only [Ready, convert, Env.op, Env.val, Env.ty, Env.property] at *
    all_goals repeat' first | trivial | split at * <;> simp_all

theorem Agrees.converted (ok : Agrees ev a Γ env hs)
    (f : ∀ {X}, F X → G X) (ev' : ∀ {X}, G X → X)
    (eq : ∀ {X} (x : F X), ev' (f x) = ev x) :
    Agrees ev' a Γ (convert f env) hs := by
  induction Γ with
  | unit => trivial
  | pair _ _ l r => simp only [Agrees, convert_fst, convert_snd]; exact ⟨l ok.1, r ok.2⟩
  | _ =>
    cases env <;> simp only [Agrees, convert, Env.op, Env.val, Env.ty, Env.property,
      Option.map_some, eq] at ok ⊢
    all_goals repeat' first
      | contradiction | assumption | split at *
      | (simp only [Option.pure_def, Option.map_some, eq] at ok ⊢; assumption)

theorem split_ready (s : MetadataTuple.Shape OpCode H) (f : σ → s.Values) :
    Ready _ (splitMeta s f) := by
  induction s with
  | unit => trivial
  | atom k => cases k <;> rfl
  | cons k _ ih => cases k <;> exact ⟨rfl, ih _⟩

theorem gather_ok (unit : F Unit) (pair : ∀ {X Y}, F X → F Y → F (X × Y))
    (zip : ∀ {X Y} (x : F X) (y : F Y), ev (pair x y) = (ev x, ev y))
    (s : MetadataTuple.Shape OpCode H) {e : Env F s.toScopedShape} {h : s.toScopedShape.H}
    (ok : Agrees ev a _ e h) :
    (gather unit pair s e).map ev = s.resolve a (s.handles h) := by
  induction s with
  | unit => simp [gather, MetadataTuple.Shape.resolve]
  | atom k => cases k <;> exact ok
  | cons k t ih =>
    cases k
    all_goals
      have tail := ih ok.2
      have head := ok.1
      simp only [gather, MetadataTuple.Shape.resolve, MetadataTuple.Shape.handles,
        MetadataTuple.Atom.resolve, Agrees] at head ⊢
      rw [← head, ← tail]
      generalize gather unit pair t e.snd = ys
      first | generalize e.fst.ty = x | generalize e.fst.property = x
      cases x <;> cases ys <;> simp [zip]

theorem gather_ready (unit : F Unit) (pair : ∀ {X Y}, F X → F Y → F (X × Y))
    (s : MetadataTuple.Shape OpCode H) {e : Env F s.toScopedShape} (ok : Ready _ e) :
    (gather unit pair s e).isSome = true := by
  induction s with
  | unit => rfl
  | atom k => cases k <;> exact ok
  | cons k t ih =>
    cases k
    all_goals
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (ih ok.2)
      have head := ok.1
      simp only [Ready, Option.isSome_iff_exists] at head
      obtain ⟨x, hx⟩ := head
      simp [gather, hx, hy]

theorem split_ok (s : MetadataTuple.Shape OpCode H) (f : σ → s.Values) (x : σ) (free : Fresh a n) :
    let out := s.alloc n
    ∃ b, s.bind a (s.handles out.1) (f x) = some b ∧ Ext a b ∧ Fresh b out.2 ∧
      Agrees (F := Read σ) (fun r => r x) b _ (splitMeta s f) out.1 := by
  induction s generalizing a n with
  | unit => exact ⟨a, rfl, .refl, free, trivial⟩
  | atom k =>
    cases k with
    | type =>
      obtain ⟨b, hb, e, fb, get⟩ := free.put .type (.type (f x))
      refine ⟨b, hb, e, fb, ?_⟩
      simp [Agrees, MetadataTuple.Shape.alloc, splitMeta, Env.ty, Assignment.getType,
        show b.getBinding (⟨n⟩ : Handle OpCode .type) = _ from get]
    | property c =>
      obtain ⟨b, hb, e, fb, get⟩ := free.put (.prop c) (.property c (f x))
      refine ⟨b, hb, e, fb, ?_⟩
      simp [Agrees, MetadataTuple.Shape.alloc, splitMeta, Env.property, Assignment.getProperty,
        show b.getBinding (⟨n⟩ : Handle OpCode (.prop c)) = _ from get]
  | cons k t ih =>
    cases k with
    | type =>
      obtain ⟨b, hb, e, fb, get⟩ := free.put .type (.type (f x).1)
      obtain ⟨d, hd, e', fd, ok⟩ := ih (fun x => (f x).2) fb
      refine ⟨d, ?_, e.trans e', fd, ?_, ok⟩
      · simp only [MetadataTuple.Shape.alloc, MetadataTuple.Shape.bind, MetadataTuple.Shape.handles,
          MetadataTuple.Atom.bind,
          Assignment.bindType, hb, Option.bind_eq_bind, Option.bind_some]; exact hd
      · have g := (e' n (by simp [get])).trans get
        simp [Agrees, splitMeta, Env.fst, Env.ty, MetadataTuple.Shape.alloc, Assignment.getType,
          show d.getBinding (⟨n⟩ : Handle OpCode .type) = _ from g]
    | property c =>
      obtain ⟨b, hb, e, fb, get⟩ := free.put (.prop c) (.property c (f x).1)
      obtain ⟨d, hd, e', fd, ok⟩ := ih (fun x => (f x).2) fb
      refine ⟨d, ?_, e.trans e', fd, ?_, ok⟩
      · simp only [MetadataTuple.Shape.alloc, MetadataTuple.Shape.bind, MetadataTuple.Shape.handles,
          MetadataTuple.Atom.bind,
          Assignment.bindProperty, hb, Option.bind_eq_bind, Option.bind_some]; exact hd
      · have g := (e' n (by simp [get])).trans get
        simp [Agrees, splitMeta, Env.fst, Env.property, MetadataTuple.Shape.alloc, Assignment.getProperty,
          show d.getBinding (⟨n⟩ : Handle OpCode (.prop c)) = _ from g]

/-! ## Creation arguments and operation results -/

def evalArg (x : σ) (y : τ) (a : Arg σ τ A) := a.get (a.save x) y

theorem vector_eq (x : σ) (y : τ) (xs : List (Arg σ τ A)) :
    evalArg x y (vector xs) = (xs.map (evalArg x y)).toArray := by
  have fold (as : List (Arg σ τ A)) (v : Arg σ τ (Array A)) :
      evalArg x y (as.foldl (Arg.zip Array.push) v) =
        evalArg x y v ++ (as.map (evalArg x y)).toArray := by
    induction as generalizing v with
    | nil => simp
    | cons a as ih =>
      rw [List.foldl_cons, ih, List.map_cons]
      change (evalArg x y v).push (evalArg x y a) ++ _ = _
      rw [List.toArray_cons, Array.push_eq_append, Array.append_assoc]
  unfold vector
  split
  · rfl
  · rfl
  · rfl
  · rw [fold]
    simp [evalArg, Arg.localVal]

theorem viaList (hs : Array A) (get : A → Option B) :
    hs.mapM get = List.toArray <$> hs.toList.mapM get := by
  rw [← Array.toList_mapM]
  cases hs.mapM get <;> simp

theorem array_ok {D : Type 1} {C : Type} (xs : List A) (h : A → B) (get : B → Option C)
    (read : A → Option D)
    (eval : D → C) (ok : ∀ r, (read r).map eval = get (h r)) :
    (xs.mapM read).map (fun vs => (vs.map eval).toArray) = (xs.map h).toArray.mapM get := by
  suffices (xs.mapM read).map (List.map eval) = (xs.map h).mapM get by
    rw [viaList, List.toList_toArray, ← this]
    cases xs.mapM read <;> rfl
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, ← ih, ← ok]
    cases read r <;> cases xs.mapM read <;> rfl

theorem mapM_length {B : Type 1} (xs : List A) (read : A → Option B) {ys}
    (ok : xs.mapM read = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simpa using congrArg (Option.map List.length) ok.symm
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨x, _, xs, hx, rfl⟩ := ok
    simp [ih hx]

theorem array_ready {B : Type 1} (xs : List A) (read : A → Option B) (ok : ∀ r, (read r).isSome = true) :
    (xs.mapM read).isSome = true := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ok a)
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp ih
    simp [hb, hbs]

theorem results_ready (i n : Nat) :
    Ready _ (results (σ := σ) (τ := τ) i n) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih => exact ⟨rfl, ih _⟩

theorem results_ok (x : σ) (y : τ) (o : OperationPtr) (i m : Nat) (vs : List ValuePtr)
    (len : vs.length = m) (val : ∀ j (hj : j < vs.length), vs[j] = o.getResult (i+j))
    (free : Fresh a n) :
    ∃ b, a.bindValues (flatten m (fresh n m)) vs = some b ∧ Ext a b ∧ Fresh b (n+m) ∧
      Agrees (F := Arg σ (OperationPtr × τ)) (evalArg x (o, y)) b _
        (results i m) (fresh n m) := by
  induction m generalizing vs a n i with
  | zero =>
    simp only [List.length_eq_zero_iff] at len
    subst vs
    exact ⟨a, rfl, .refl, free, trivial⟩
  | succ m ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨b, hb, e, fb, get⟩ := free.put .value (.value v)
      obtain ⟨d, hd, e', fd, ok⟩ := ih (i+1) vs (by simpa using len)
        (fun j hj => by rw [show i+1+j = i+(j+1) by omega]; exact val (j+1) (by simpa)) fb
      refine ⟨d, ?_, e.trans e', by rwa [show n+m.succ = n+1+m by omega], ?_, ok⟩
      · simp only [flatten, fresh, Assignment.bindValues, Assignment.bindValue, hb,
          Option.bind_eq_bind, Option.bind_some]; exact hd
      · have g := (e' n (by simp [get])).trans get
        have eq : v = o.getResult i := val 0 (by simp)
        simp [Agrees, results, fresh, Env.fst, Env.val, evalArg, Arg.localVal, Assignment.getValue,
          show d.getBinding (⟨n⟩ : Handle OpCode .value) = _ from g, eq]

theorem values_ready {e : Env (Arg σ τ) (many n)} (live : Ready _ e) :
    (values n e).isSome = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (show e.fst.val.isSome = true from live.1)
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (ih live.2)
    simp [values, hx, hxs]

theorem values_ok (x : σ) (y : τ) {e : Env (Arg σ τ) (many n)} {h : (many n).H}
    (ok : Agrees (evalArg x y) a _ e h) :
    (values n e).map (fun vs => evalArg x y (vector vs)) = a.getValues (flatten n h).toArray := by
  have eq : (values n e).map (List.map (evalArg x y)) = (flatten n h).mapM a.getValue := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have head : e.fst.val.map (evalArg x y) = a.getValue h.1 := ok.1
      rw [values, flatten, List.mapM_cons, ← head, ← ih ok.2]
      cases e.fst.val <;> cases values n e.snd <;> rfl
  simp only [Assignment.getValues, vector_eq]
  rw [viaList, List.toList_toArray, ← eq]
  cases values n e <;> rfl

def Back.get : Back σ τ → τ → σ
  | .same => id
  | .drop f => f

theorem Back.get_comp (f : Back σ τ) (g : Back τ ρ) (x : ρ) :
    (f.comp g).get x = f.get (g.get x) := by cases f <;> cases g <;> rfl

/-- Preparing the writer can never fail on a ready input. This is needed
even when executing a native call would fail before the end of the body. -/
theorem build_ready (q : BuildProg Γ α) (env : Env (Arg σ τ) Γ)
    (k : ∀ {ρ}, Back τ ρ → Env (Arg σ ρ) α → Option (Writer σ ρ))
    (live : Ready Γ env)
    (hk : ∀ {ρ} (p : Back τ ρ) out, Ready α out → (k p out).isSome = true) :
    (build q env k).isSome = true := by
  induction q generalizing τ with
  | ret r => exact hk .same _ (live.ref r)
  | type | prop => exact hk .same _ rfl
  | bind x y l r =>
    rw [build]
    apply l _ _ live
    intro ρ p out ho
    cases p with
    | same => exact r _ k ⟨ho, live⟩ hk
    | drop f =>
      exact r _ _ ⟨ho, live.converted (fun a => a.reindex f)⟩
        (fun p e he => hk _ e he)
  | @native _ _ _ s t xs f =>
    obtain ⟨arg, ha⟩ := Option.isSome_iff_exists.mp (gather_ready (F := Arg σ τ)
      (.localVal fun _ => ()) (Arg.zip Prod.mk) s.shape (live.ref xs))
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hk (.drop Prod.snd)
      _ ((split_ready (σ := t.shape.Values × τ) t.shape Prod.fst).converted Arg.localVal))
    simp [build, ha, hw]
  | op c xs ts p =>
    obtain ⟨args, ha⟩ := Option.isSome_iff_exists.mp
      (array_ready xs (fun r => (project env r).val) fun r => live.ref r)
    obtain ⟨tys, ht⟩ := Option.isSome_iff_exists.mp
      (array_ready ts (fun r => (project env r).ty) fun r => live.ref r)
    obtain ⟨prop, hp⟩ := Option.isSome_iff_exists.mp
      (show (project env p).property.isSome = true from live.ref p)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
      (hk (.drop Prod.snd) _ (results_ready (σ := σ) (τ := τ) 0 ts.length))
    simp [build, ha, ht, hp, hw]

abbrev Ops := Array OperationPtr
abbrev After := Ctx → Ops → Store → Result

/-- A continuation sees the operations created by the entire prefix. -/
def runBuild (ds : List (CreateDecl OpCode)) (K : After) : After := fun ctx ops a =>
  (CreateProg.runDecls ds ctx a).bind fun (ctx', extra, b) => K ctx' (ops ++ extra) b

theorem run_nil (K : After) (ctx : Ctx) (ops : Ops) (a : Store) :
    runBuild [] K ctx ops a = K ctx ops a := by simp [runBuild, CreateProg.runDecls]

theorem run_cons (d : CreateDecl OpCode) (ds : List (CreateDecl OpCode)) (K : After)
    (ctx : Ctx) (ops : Ops) (a : Store) :
    runBuild (d :: ds) K ctx ops a =
      (d.run a ctx).bind fun (ctx', extra, b) => runBuild ds K ctx' (ops ++ extra) b := by
  simp [runBuild, CreateProg.runDecls, Option.bind_assoc, Array.append_assoc]

theorem run_append_build (ds es : List (CreateDecl OpCode)) (K : After) :
    runBuild (ds ++ es) K = runBuild ds (runBuild es K) := by
  induction ds with
  | nil => funext ctx ops a; rw [List.nil_append, run_nil]
  | cons d ds ih => funext ctx ops a; rw [List.cons_append, run_cons, run_cons, ih]

def Writer.exec (w : Writer σ τ) (x : σ) (y : τ) (ctx : Ctx) (ops : Ops) :=
  w.get (w.save x) y ctx ops

/-- Simulate a writer under any continuation that agrees on the output scope.
`x` is the original match, `y` holds earlier writes, and `p` recovers `y` from
the extended captures `z`. Only the saved part of `x` reaches the writer. -/
theorem build_ok (q : BuildProg Γ α) (env : Env (Arg σ τ) Γ)
    (k : ∀ {ρ}, Back τ ρ → Env (Arg σ ρ) α → Option (Writer σ ρ))
    (K : After) (x : σ) (y : τ) (ctx : Ctx) (ops : Ops) (hs : Γ.H) (n : Nat)
    (free : Fresh a n) (live : Ready Γ env) (ok : Agrees (evalArg x y) a Γ env hs)
    (hk : ∀ {ρ} (p : Back τ ρ) out w (z : ρ) ctx' ops' b,
      k p out = some w → p.get z = y → Ext a b → Fresh b (q.lower hs n).next →
      Ready α out → Agrees (evalArg x z) b α out (q.lower hs n).out →
      w.exec x z ctx' ops' = K ctx' ops' b)
    {w} (hw : build q env k = some w) :
    w.exec x y ctx ops = runBuild (q.lower hs n).decls K ctx ops a := by
  induction q generalizing τ n a ctx ops K with
  | ret r =>
    rw [BuildProg.lower, run_nil]
    exact hk .same _ w y ctx ops a hw rfl .refl free (live.ref r) (project_agrees ok r)
  | type t =>
    obtain ⟨b, hb, e, fb, get⟩ := free.put .type (.type t)
    simp only [BuildProg.lower, run_cons, run_nil, CreateDecl.run, Assignment.bindType, hb,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Array.append_empty]
    refine hk .same _ w y ctx ops b hw rfl e fb rfl ?_
    simp [BuildProg.lower, Agrees, Env.ty, evalArg, Arg.localVal, Assignment.getType,
      show b.getBinding (⟨n⟩ : Handle OpCode .type) = _ from get]
  | prop c t =>
    obtain ⟨b, hb, e, fb, get⟩ := free.put (.prop c) (.property c t)
    simp only [BuildProg.lower, run_cons, run_nil, CreateDecl.run, Assignment.bindProperty, hb,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Array.append_empty]
    refine hk .same _ w y ctx ops b hw rfl e fb rfl ?_
    simp [BuildProg.lower, Agrees, Env.property, evalArg, Arg.localVal, Assignment.getProperty,
      show b.getBinding (⟨n⟩ : Handle OpCode (.prop c)) = _ from get]
  | bind first body l r =>
    rw [build] at hw
    rw [BuildProg.lower, run_append_build]
    refine l _ _ _ _ _ _ _ _ free live ok ?_ hw
    intro ρ p out w z ctx' ops' b h eq e fb ready agree
    have prev := ok.ext live e
    cases p with
    | same =>
      change z = y at eq
      subst z
      refine r (.pair out env) k _ _ _ _ _ _ fb ⟨ready, live⟩ ⟨agree, prev⟩ ?_ h
      intro ρ p out w z c os d h eq e' fd l o
      exact hk p out w z c os d h eq (e.trans e') fd l o
    | drop f =>
      change f z = y at eq
      subst y
      refine r (.pair out (convert (F := Arg σ τ) (G := Arg σ ρ) (Arg.reindex f) env))
        (fun back y => k ((Back.drop f).comp back) y) _ _ _ _ _ _ fb
        ⟨ready, live.converted (G := Arg σ ρ) (Arg.reindex f)⟩
        ⟨agree, prev.converted (G := Arg σ ρ) (Arg.reindex f) (evalArg x z) (fun _ => rfl)⟩ ?_ h
      intro ρ p out w z c os d h eq e' fd l o
      exact hk _ out w z c os d h (by rw [Back.get_comp, eq]; rfl) (e.trans e') fd l o
  | @native _ _ _ s t xs f =>
    simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hw
    obtain ⟨arg, ha, next, hn, rfl⟩ := hw
    have read := gather_ok (F := Arg σ τ) (.localVal fun _ => ()) (Arg.zip Prod.mk)
      (fun _ _ => rfl) s.shape (project_agrees ok xs)
    rw [ha, Option.map_some] at read
    simp only [Writer.exec, BuildProg.lower, run_cons, run_nil, CreateDecl.run, MetadataTuple.resolve,
      MetadataTuple.bind, ← read, Option.bind_eq_bind, Option.bind_some]
    simp only [evalArg]
    cases he : f (arg.get (arg.save x) y) with
    | none => rfl
    | some v =>
      obtain ⟨b, hb, e, fb, out⟩ := split_ok (σ := t.shape.Values × τ) t.shape Prod.fst (v, y) free
      simp only at hb
      simp only [hb, Option.bind_some, Option.pure_def, Array.append_empty]
      exact hk _ _ next (v, y) ctx ops b hn rfl e fb
        ((split_ready _ _).converted Arg.localVal) (out.converted _ _ (fun _ => rfl))
  | op c xs ts p =>
    simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hw
    obtain ⟨args, ha, tys, ht, prop, hp, next, hn, rfl⟩ := hw
    have vals := array_ok xs (·.eval hs) a.getValue (fun r => (project env r).val)
      (evalArg x y) (fun r => project_agrees ok r)
    have types := array_ok ts (·.eval hs) a.getType (fun r => (project env r).ty)
      (evalArg x y) (fun r => project_agrees ok r)
    have props : (project env p).property.map (evalArg x y) = a.getProperty (p.eval hs) :=
      project_agrees ok p
    rw [ha, Option.map_some, ← vector_eq] at vals
    rw [ht, Option.map_some, ← vector_eq] at types
    rw [hp, Option.map_some] at props
    have len : (evalArg x y (vector tys)).size = ts.length := by
      rw [vector_eq, List.size_toArray, List.length_map]
      exact mapM_length _ _ ht
    have size : List.length (α := Handle OpCode .value)
        (flatten ts.length (fresh (n+1) ts.length)) = ts.length := fresh_length _ _
    simp only [evalArg] at vals types props len
    simp only [Writer.exec, BuildProg.lower, run_cons, run_nil, CreateDecl.run,
      Assignment.getValues, Assignment.getTypes, ← vals, ← types, ← props, Option.bind_eq_bind,
      Option.bind_some, guard, List.size_toArray, size, len, ↓reduceIte, Option.pure_def]
    split
    next h =>
      cases WfRewriter.createOp ctx c _ _ #[] #[] _ none h with
      | none => rfl
      | some pair =>
        obtain ⟨ctx', o⟩ := pair
        obtain ⟨b, hb, e, fb, _⟩ := free.put .op (.op o)
        simp only [Option.bind_some, Assignment.bindOp, hb, beq_iff_eq]
        by_cases count : o.getNumResults! ctx'.raw = ts.length
        · obtain ⟨d, hd, e', fd, out⟩ := results_ok x y o 0 ts.length
            (o.getResults! ctx'.raw).toList (by simpa using count)
            (fun j hj => by simp; apply OperationPtr.getResults!.getElem_eq_getResult; simpa using hj) fb
          simp only [hd, Option.bind_some, ite_eq_left count, Array.push_eq_append]
          exact hk _ _ next (o, y) ctx' _ d hn rfl (e.trans e') fd (results_ready _ _) out
        · have bad := Assignment.badLength b (flatten ts.length (fresh (n+1) ts.length))
            (o.getResults! ctx'.raw).toList (by simpa [size] using count)
          simp [bad, count, failure]
    · rfl

/-- The outer option represents a miss. The inner one represents failure
after a match, when the rewriter must abort. -/
def observe (post : Option (Matcher σ)) (x : σ) (ctx : Ctx) : Option Result :=
  match post with
  | none => none
  | some m => m.visit x |>.map (m.rewrite ctx)

def replace (n : Nat) (h : (many n).H) : After := fun ctx ops a => do
  return (ctx, ops, ← a.getValues (flatten n h).toArray)

def replacementWriter (n : Nat) (_ : Back Unit ρ) (out : Env (Arg σ ρ) (many n)) :
    Option (Writer σ ρ) := do
  let vs := vector (← values n out)
  return ⟨vs.Saved, vs.save, fun saved y ctx ops => some (ctx, ops, vs.get saved y)⟩

def finishBuild (n : Nat) (q : BuildProg Γ (many n)) (env : Env (Read σ) Γ) :
    Option (Matcher σ) := do
  let w ← build q (convert Arg.before env) (replacementWriter n)
  return ⟨w.Saved, fun x => some (w.save x), fun ctx x => w.get x () ctx #[]⟩

theorem finishBuild_ok (q : BuildProg Γ (many m)) (env : Env (Read σ) Γ) (x : σ)
    (ctx : Ctx) (hs : Γ.H) (free : Fresh a n) (live : Ready Γ env)
    (ok : Agrees (fun r => r x) a Γ env hs) :
    let z := q.lower hs n
    observe (finishBuild m q env) x ctx =
      some (runBuild z.decls (replace m z.out) ctx #[] a) := by
  have ready := live.converted (G := Arg σ Unit) Arg.before
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (build_ready q _ (replacementWriter m) ready (by
    intro ρ p out h
    obtain ⟨vs, hv⟩ := Option.isSome_iff_exists.mp (values_ready h)
    simp [replacementWriter, hv]))
  simp only [finishBuild, Option.bind_eq_bind, hw, Option.bind_some]
  change some (w.exec x () ctx #[]) = _
  congr 1
  refine build_ok q _ (replacementWriter m) _ x () ctx #[] hs n free ready
    (ok.converted Arg.before (evalArg x ()) (fun _ => rfl)) ?_ hw
  intro ρ p out u y ctx' ops b hu _ _ _ _ agree
  simp only [replacementWriter, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hu
  obtain ⟨vs, hv, rfl⟩ := hu
  have eq := values_ok x y agree
  rw [hv, Option.map_some] at eq
  rw [replace, ← eq]
  rfl

theorem finish_ok (q : BuildProg Γ (many m)) (env : Env (Read σ) Γ) (x : σ)
    (ctx : Ctx) (hs : Γ.H) (free : Fresh a n) (live : Ready Γ env)
    (ok : Agrees (fun r => r x) a Γ env hs) :
    let z := q.lower hs n
    observe (finish m q env) x ctx =
      some (runBuild z.decls (replace m z.out) ctx #[] a) := by
  have gen := finishBuild_ok q env x ctx hs free live ok
  by_cases h : m = 1
  · subst m
    simp only [finish, ↓reduceDIte]
    split
    next =>
      subst_vars
      rename_i r
      have read : (project env r).fst.val.map (· x) = a.getValue (r.eval hs).1 :=
        (project_agrees ok r).1
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
        (show (project env r).fst.val.isSome = true from (live.ref r).1)
      rw [hv, Option.map_some] at read
      have arr : a.getValues #[(r.eval hs).1] = some #[v x] := by
        unfold Assignment.getValues
        rw [viaList]
        simp [← read]
      simp only [hv, BuildProg.lower, run_nil, replace, flatten, arr]
      rfl
    · exact gen
  · simp only [finish, h, ↓reduceDIte]
    exact gen

/-! ## Deferred checks -/

abbrev OnMatch := Store → Option Result

def runChecks (ds : List (MatchDecl OpCode)) (ctx : Context) (a : Store) (K : OnMatch) :=
  (Puddle.MatchProg.runDecls ds ctx a).bind K

theorem run_append_checks (ds es : List (MatchDecl OpCode)) (ctx : Context) (a : Store)
    (K : OnMatch) : runChecks (ds ++ es) ctx a K =
      runChecks ds ctx a (fun b => runChecks es ctx b K) := by
  simp only [runChecks, run_append, Option.bind_assoc]

/-- Each successful inspection extends the captures. On rejection neither
the compiled nor the reference continuation is called. -/
theorem checks_ok {Γ α : Shape} {σ : Type} {a : Store} (q : MatchProg .deferred Γ α)
    (readCtx : σ → Context) (env : Env (Read σ) Γ)
    (k : ∀ {τ}, Back σ τ → Env (Read τ) α → Option (Matcher τ))
    (K : OnMatch) (x : σ) (ctx : Ctx) (hs : Γ.H) (n : Nat)
    (free : Fresh a n) (live : Ready Γ env) (ok : Agrees (fun r => r x) a Γ env hs)
    (hk : ∀ {τ} (p : Back σ τ) out (y : τ) b,
      p.get y = x → Ext a b → Fresh b (q.lower hs n).next →
      Ready α out → Agrees (fun r => r y) b α out (q.lower hs n).out →
      observe (k p out) y ctx = K b) :
    observe (checks q readCtx env k) x ctx =
      runChecks (q.lower hs n).decls (readCtx x) a K := by
  cases q with
  | ret r =>
    simp only [checks, MatchProg.lower, runChecks, Puddle.MatchProg.runDecls, Option.bind_some]
    exact hk .same _ x a rfl .refl free (live.ref r) (project_agrees ok r)
  | scope r body =>
    rw [checks, MatchProg.lower]
    exact checks_ok body readCtx _ k K x ctx _ n free (live.ref r) (project_agrees ok r) hk
  | bind first body =>
    rw [checks, MatchProg.lower, run_append_checks]
    refine checks_ok first readCtx env _ _ x ctx hs n free live ok ?_
    intro τ p out y b eq e fb ready agree
    have prev := ok.ext live e
    cases p with
    | same =>
      change y = x at eq
      subst y
      refine checks_ok body readCtx (.pair out env) k K x ctx _ _ fb
        ⟨ready, live⟩ ⟨agree, prev⟩ ?_
      intro ρ p out y d eq e' fd l o
      exact hk p out y d eq (e.trans e') fd l o
    | drop f =>
      change f y = x at eq
      subst x
      let lift {X : Type} (v : Read σ X) := v ∘ f
      refine checks_ok body (readCtx ∘ f) (.pair out (convert (G := Read τ) lift env))
        (fun back out => k ((Back.drop f).comp back) out) K y ctx _ _ fb
        ⟨ready, live.converted lift⟩ ⟨agree, prev.converted lift (fun r => r y) (fun _ => rfl)⟩ ?_
      intro ρ p out z d eq e' fd l o
      exact hk _ out z d (by rw [Back.get_comp, eq]; rfl) (e.trans e') fd l o
  | @guard _ _ s xs test =>
    obtain ⟨arg, ha⟩ := Option.isSome_iff_exists.mp
      (gather_ready (F := Read σ) (fun _ => ()) (fun a b x => (a x, b x)) s.shape (live.ref xs))
    have read := gather_ok (F := Read σ) (fun _ => ()) (fun a b x => (a x, b x))
      (fun _ _ => rfl) s.shape (project_agrees ok xs)
    rw [ha, Option.map_some] at read
    have next := hk .same .unit x a rfl .refl free trivial trivial
    simp only [checks, ha, MatchProg.lower, runChecks, Puddle.MatchProg.runDecls, MatchDecl.run,
      MetadataTuple.resolve, ← read, Option.bind_eq_bind, Option.bind_some, guard]
    cases ht : test (arg x) <;> simp only [↓reduceIte, Bool.false_eq_true, failure,
      Option.pure_def, Option.bind_none, Option.bind_some, ← next] <;>
      cases k .same .unit <;> simp [observe, ht]
  | @inspect _ _ s op inspect =>
    obtain ⟨arg, ha⟩ := Option.isSome_iff_exists.mp
      (show (project env op).op.isSome = true from live.ref op)
    have read : (project env op).op.map (· x) = a.getOp (op.eval hs) := project_agrees ok op
    rw [ha, Option.map_some] at read
    simp only [checks, ha, MatchProg.lower, runChecks, Puddle.MatchProg.runDecls, MatchDecl.run,
      MetadataTuple.bind, ← read, Option.bind_eq_bind, Option.bind_some]
    generalize he : k (τ := s.shape.Values × σ) (.drop Prod.snd)
      (splitMeta s.shape Prod.fst) = post
    cases hi : inspect (readCtx x) (arg x) with
    | none => cases post <;> simp [observe, hi]
    | some v =>
      obtain ⟨b, hb, e, fb, out⟩ := split_ok (σ := s.shape.Values × σ) s.shape Prod.fst (v, x) free
      have next := hk (.drop Prod.snd) _ (v, x) b rfl e fb (split_ready _ _) out
      rw [he] at next
      simp only at hb
      simp only [Option.bind_some, hb, ← next]
      cases post <;> simp [observe, hi]

/-! Connect the scoped simulation to the shared structural matcher. -/

def initialScope (r : Pattern Γ Δ) : (Shape.pair r.root.rootOutputs Γ).H :=
  let g := r.graph.lower () 0
  ((⟨g.next⟩, ⟨g.next+1⟩), g.out)

def base (r : Pattern Γ Δ) := (r.graph.lower () 0).next + 2 + r.root.resultTypes.length

def prefixRun (r : Recipe) (ctx : Context) (o : OperationPtr) :=
  let d := MatchDecl.operation r.code r.inputs r.types r.test r.prop r.root r.results r.arity
  ((Assignment.empty OpCode r.handles).bindOp r.root o).bind
    (Puddle.MatchProg.runDecls (d :: r.graph) ctx)

/-- A hit makes all root and graph exports available. This also covers
disconnected rules, since their structural prefix cannot succeed. -/
theorem prefix_ok (r : Pattern Γ Δ) {ctx : Context} {o : OperationPtr}
    (run : prefixRun (recipe r) ctx o = some a) :
    Fresh a (base r) ∧ All (@Bound a) _ (initialScope r) := by
  let g := r.graph.lower () 0
  change ((Assignment.empty OpCode (recipe r).handles).bindOp ⟨g.next⟩ o).bind
    (Puddle.MatchProg.runDecls (r.root.decl g.out g.next :: g.decls.reverse) ctx) = some a at run
  simp only [Puddle.MatchProg.runDecls, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨b, hb, d, hd, ha⟩ := run
  have hi : g.next ≤ base r := by unfold base; dsimp [g]; omega
  have low := (below_graph r.graph () 0 (base r) trivial hi).2
  have free : Fresh (Assignment.empty OpCode (recipe r).handles) (base r) := by
    intro i _
    simp [lookup, Assignment.empty, Array.getElem?_replicate]; split <;> rfl
  obtain ⟨_, fb, _⟩ := bind_ok hb free (show g.next < base r by unfold base; dsimp [g]; omega)
  obtain ⟨_, fd, root⟩ := operation_ok r.root hd fb low (Nat.le_refl _)
  obtain ⟨ext, fa, graph⟩ := graph_ok r.graph () 0 ha fd trivial hi
  exact ⟨fa, (root a ext).1, graph a .refl trivial⟩

def post (r : Pattern Γ Δ) :=
  let env : Env (Read Captures) (.pair r.root.rootOutputs Γ) :=
    .graph (recipe r).prefix (initialScope r) id
  checks r.checks Prod.fst env (fun _ out => finish r.root.resultTypes.length r.create out)

def after (r : Recipe) (ctx : Ctx) : OnMatch := fun a =>
  some ((CreateProg.runDecls r.creation.decls ctx a).bind fun (ctx', ops, b) => do
    return (ctx', ops, ← b.getValues r.replacement.values))

theorem post_ok (r : Pattern Γ Δ) (ctx : Ctx) (o : OperationPtr) (ops : Matches) (a : Store)
    (run : prefixRun (recipe r) ctx.raw o = some a)
    (ag : (recipe r).prefix.Agrees (ctx.raw, ops) a) :
    observe (post r) (ctx.raw, ops) ctx =
      runChecks (recipe r).checks ctx.raw a (after (recipe r) ctx) := by
  obtain ⟨free, bound⟩ := prefix_ok r run
  have ok := graph_agrees ag _ (initialScope r)
  refine checks_ok r.checks Prod.fst _ _ _ _ ctx (initialScope r) (base r)
    free (ready ok bound) ok ?_
  intro τ back out y b _ _ fb l agree
  have eq := finish_ok r.create out y ctx _ fb l agree
  simp only [runBuild, replace, Array.empty_append] at eq
  exact eq

def wrap (ctx : Ctx) : Option Result → Option (Ctx × Option (Ops × Array ValuePtr))
  | none => some (ctx, none)
  | some res => res.map fun (ctx', ops, vs) => (ctx', some (ops, vs))

/-- Factor out the shared graph walk for the proof. The equality in
`interpret_eq` checks this expression against `compile` by reduction. -/
def assemble (r : Recipe) (n : Nat) (post : Option (Matcher Captures)) : Executable :=
  match post with
  | none => ⟨r.code, Unit, fun _ _ _ _ => none, fun _ _ => none⟩
  | some m =>
    ⟨r.code, m.Saved, (fun ctx o data h => do
      guard (data.results.size == n && data.operands.size == r.inputs.size && r.test (h ▸ data.properties))
      let ops ← runSteps (optimize r.prefix.steps.toList 1) ctx (start o data r.prefix.count)
      m.visit (ctx, ops)), m.rewrite⟩

def visitGraph (r : Recipe) (ctx : Context) (o : OperationPtr) : Option Matches :=
  if accepts ctx o r.code r.types.size r.inputs.size r.test then
    visit r.prefix.steps ctx (start o (o.get! ctx) r.prefix.count)
  else none

theorem assemble_eq (r : Recipe) (p : Option (Matcher Captures)) (ctx : Ctx) (o : OperationPtr) :
    (assemble r r.types.size p).interpret ctx o =
      wrap ctx ((visitGraph r ctx.raw o).bind (fun ops => observe p (ctx.raw, ops) ctx)) := by
  cases p with
  | none =>
    by_cases code : (o.get! ctx.raw).opType = r.code <;> cases visitGraph r ctx.raw o <;>
      simp [assemble, Executable.interpret, Executable.matchRoot, observe, wrap, code]
  | some m =>
    simp only [assemble, Executable.interpret, Executable.matchRoot, visitGraph,
      accepts, runSteps_eq, visit_optimize]
    by_cases code : (o.get! ctx.raw).opType = r.code
    · simp only [code, ↓reduceDIte, guard, Option.pure_def, Option.bind_eq_bind]
      by_cases pass : ((o.get! ctx.raw).results.size == r.types.size &&
          (o.get! ctx.raw).operands.size == r.inputs.size && r.test (code ▸ (o.get! ctx.raw).properties)) = true
      · simp only [pass, ↓reduceIte, Option.bind_some]
        cases visit r.prefix.steps ctx.raw (start o (o.get! ctx.raw) r.prefix.count) with
        | none => rfl
        | some ops =>
          simp only [Option.bind_some, observe]
          cases m.visit (ctx.raw, ops) with
          | none => rfl
          | some v =>
            simp only [Option.map_some, wrap]
            cases m.rewrite ctx v <;> rfl
      · simp [pass, failure, wrap]
    · simp [code, wrap]

theorem pattern_eq (r : Recipe) (hg : r.graph.all structural = true)
    (ctx : Ctx) (o : OperationPtr) :
    r.pattern.interpret ctx o =
      wrap ctx ((prefixRun r ctx.raw o).bind fun a => runChecks r.checks ctx.raw a (after r ctx)) := by
  have eq : r.pattern.matcher.run ctx.raw o =
      (prefixRun r ctx.raw o).bind (Puddle.MatchProg.runDecls r.checks ctx.raw) := by
    simp only [Recipe.pattern, Puddle.MatchProg.run, prefixRun, OperationPtr.getOpType!, guard]
    by_cases code : (o.get! ctx.raw).opType = r.code
    · simp only [code, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Puddle.MatchProg.runDecls,
        run_append, Option.bind_assoc]
    · have h := root_ok ctx.raw o r.handles r.code r.inputs r.types r.test r.prop r.root r.results
        r.arity r.graph hg
      simp only [accepts, code, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at h
      simp only [code, ↓reduceIte, failure, Option.bind_eq_bind, Option.bind_none, h]
  simp only [Puddle.Pattern.interpret, runChecks, ← Option.bind_assoc, ← eq]
  cases r.pattern.matcher.run ctx.raw o with
  | none => rfl
  | some a =>
    simp only [Option.bind_some, after, wrap, CreateProg.run, Recipe.pattern]
    cases CreateProg.runDecls r.creation.decls ctx a with
    | none => rfl
    | some res =>
      obtain ⟨ctx', ops, b⟩ := res
      simp only [Option.bind_some, Option.bind_eq_bind]
      cases b.getValues r.replacement.values <;> rfl

theorem interpret_eq (r : Pattern Γ Δ) :
    (compile r).interpret = r.lower.interpret := by
  let t := recipe r
  have hg : t.graph.all structural = true := graph_structural r
  have size : t.types.size = r.root.resultTypes.length := by simp [t, recipe]
  have defn : compile r = assemble t t.types.size (post r) := by rw [size]; rfl
  funext ctx o
  rw [defn, assemble_eq]
  change _ = t.pattern.interpret ctx o
  rw [pattern_eq t hg]
  apply congrArg (wrap ctx)
  have h := root_ok ctx.raw o t.handles t.code t.inputs t.types t.test t.prop t.root
    t.results t.arity t.graph hg
  change if accepts ctx.raw o t.code t.types.size t.inputs.size t.test then
    Correct t.prefix ctx.raw (start o (o.get! ctx.raw) t.prefix.count) (prefixRun t ctx.raw o)
    else prefixRun t ctx.raw o = none at h
  unfold visitGraph
  split at h
  next pass =>
    rw [ite_eq_left pass]
    obtain ⟨ops, work⟩ := h
    cases run : prefixRun t ctx.raw o with
    | none =>
      rw [run] at work
      simp only [Works] at work
      rw [work]; rfl
    | some a =>
      rw [run] at work
      obtain ⟨visit, _, stable⟩ := work
      rw [visit]
      exact post_ok r ctx o ops a run stable.now
  next fail => rw [ite_eq_right fail, h]; rfl

end Veir.Puddle.Scoped.Direct
