module

public import Veir.PatternRewriter.Puddle.ScopedLowering
import all Veir.PatternRewriter.Puddle.ScopedLowering
import all Veir.PatternRewriter.Puddle.Builders
import all Veir.PatternRewriter.Puddle.Validity
import all Veir.PatternRewriter.Puddle.CTreeValidity

/-! # Scoped creation programs

A program can use matched exports and the results of preceding instructions. Its
result is a reference to a bundle with exactly the root's result types in order.
The symbolic interpreter threads memory through every operation. -/

namespace Veir.Puddle.Scoped.IR

public section

inductive Create : Shape → Shape → Type where
  | op (code : OpCode) (inputs : List (Σ ty, Ref Γ (.value ty))) (types : List TypeAttr)
      (properties : propertiesOf code := default) : Create Γ (bundle types)
  | ret (value : Ref Γ α) : Create Γ α
  | bind (first : Create Γ α) (body : Create (.pair α Γ) β) : Create Γ β

namespace Create

@[expose, inline, puddle]
def letIn (first : Create Γ α)
    (body : Ref (.pair α Γ) α → (∀ {δ}, Ref Γ δ → Ref (.pair α Γ) δ) → Create (.pair α Γ) β) :
    Create Γ β := .bind first (body .here Ref.weaken)

/-- A common shorthand that returns the value directly. -/
@[expose, inline, puddle]
def one (code : OpCode) (inputs : List (Σ ty, Ref Γ (.value ty))) (type : TypeAttr)
    (properties : propertiesOf code := default) : Create Γ (.value type) :=
  .bind (.op code inputs [type] properties) (.ret (.fst .here))

@[expose]
def typeDecls : List TypeAttr → Nat → List (CreateDecl OpCode)
  | [], _ => []
  | t :: ts, n => .type t ⟨n⟩ :: typeDecls ts (n + 1)

@[expose]
def decls (code : OpCode) (inputs : List ValueHandle) (ts : List TypeAttr)
    (properties : propertiesOf code) (n : Nat) : List (CreateDecl OpCode) :=
  let p := n + ts.length
  typeDecls ts n ++ [.property code properties ⟨p⟩,
    .operation code inputs.toArray (Layout.types ts n).toArray ⟨p⟩ ⟨p + 1⟩
      (flatten ts (Layout.results ts (p + 2))).toArray]

@[expose]
def lower (env : Γ.Values ValueHandle) : Create Γ α → CreateProg.Builder (α.Values ValueHandle)
  | .op code inputs ts prop => ⟨fun s =>
    let start := s.nextId + ts.length + 2
    let ds := decls code (inputs.map (fun r => r.2.eval env)) ts prop s.nextId
    (Layout.results ts start, ⟨start + ts.length, ds.reverse ++ s.decls⟩)⟩
  | .ret r => pure (r.eval env)
  | .bind first body => do
    let x ← first.lower env
    body.lower (x, env)

/-- Use the same indexing as Puddle's `SemanticAssignment.bindValues`. -/
@[expose, puddle]
def readResults (values : Array RuntimeValue) :
    (ts : List TypeAttr) → Nat → (bundle ts).Values RuntimeValue
  | [], _ => ()
  | _ :: ts, i => (values[i]!, readResults values ts (i + 1))

abbrev Tree := FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction)

@[expose, puddle]
def run (env : Γ.Values RuntimeValue) (mem : MemoryState) :
    Create Γ α → (α.Values RuntimeValue → MemoryState → Tree) → Tree
  | .op code inputs ts prop, k =>
    _root_.CTree.bind (Veir.CTree.interpretOp' code prop ts.toArray
      (inputs.map (fun r => r.2.eval env)).toArray #[] mem) fun result =>
        k (readResults result.1 ts 0) result.2.1
  | .ret r, k => k (r.eval env) mem
  | .bind first body, k => first.run env mem fun v m => body.run (v, env) m k

@[expose]
def semantics (ts : List TypeAttr) (c : Create Γ (bundle ts)) : Target Γ :=
  fun env mem => c.run env mem (fun vs m => pure ((flatten ts vs).toArray, m, none))

end Create

/-- The type of the program enforces the replacement signature. -/
@[expose]
def Root.rewrite (p : Root α) (c : Create α (bundle p.op.types)) : Pattern OpCode :=
  Pattern.Builder p.lower (fun xs => c.lower xs)
    (fun ys => ⟨(flatten p.op.types ys).toArray⟩)

end

namespace Create
open Lowering Layout
abbrev State := CreateProg.BuilderState
abbrev CDecl := CreateDecl OpCode

theorem append (ds es : List CDecl) (a : Assign) (mem : MemoryState)
    (K : Assign → MemoryState → Tree) :
    CTree.CreateProg.semanticsDecls (ds ++ es) a mem K =
      CTree.CreateProg.semanticsDecls ds a mem
        (fun b m => CTree.CreateProg.semanticsDecls es b m K) := by
  induction ds generalizing a mem with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, CTree.CreateProg.semanticsDecls, ih]

theorem types_semantics (ts : List TypeAttr) (n : Nat) (a : Assign) (mem : MemoryState)
    (K : Assign → MemoryState → Tree) :
    CTree.CreateProg.semanticsDecls (typeDecls ts n) a mem K = K (putTypes ts n a) mem := by
  induction ts generalizing n a with
  | nil => rfl
  | cons _ _ ih =>
    simp only [typeDecls, CTree.CreateProg.semanticsDecls, CTree.CreateDecl.semantics, putTypes, ih]

private theorem resolve {α : Shape} (refs : List (Σ ty, Ref α (.value ty)))
    {a : SemanticAssignment} {n : Nat} {hs : α.Values ValueHandle} {vs : α.Values RuntimeValue}
    (h : Bound a n α hs vs) :
    a.getValues (refs.map (β := ValueHandle) (fun r => r.2.eval hs)) =
      some (refs.map (β := RuntimeValue) (fun r => r.2.eval vs)) := by
  unfold SemanticAssignment.getValues
  induction refs with
  | nil => rfl
  | cons r rs ih =>
    have eq : a.getValue (r.2.eval hs) = some (r.2.eval vs) := by
      simp [SemanticAssignment.getValue, (h.eval r.2).2]
    simp only [List.map_cons, List.mapM_cons, eq, ih]
    rfl

theorem bind_values (ts : List TypeAttr) (n i : Nat) (a : Assign) (vs : Array RuntimeValue) :
    SemanticAssignment.bindValues vs a (flatten ts (results ts n)) ts i =
      some (putResults ts n a (readResults vs ts i)) := by
  induction ts generalizing n i a with
  | nil => rfl
  | cons _ _ ih =>
    simp only [results, flatten, SemanticAssignment.bindValues, putResults, readResults, ih]

theorem get_values (ts : List TypeAttr) {n : Nat} {a : Assign}
    {hs : (bundle ts).Values ValueHandle} {vs : (bundle ts).Values RuntimeValue}
    (h : Bound a n (bundle ts) hs vs) :
    a.getValues (flatten ts hs) = some (flatten ts vs) := by
  unfold SemanticAssignment.getValues
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hv : a.getValue hs.1 = some vs.1 := by simp [SemanticAssignment.getValue, h.1.2]
    simp only [flatten, List.mapM_cons, hv, ih h.2]
    rfl

def Correct (c : Create Γ α) (env : Γ.Values ValueHandle) (s : State)
    (out : α.Values ValueHandle) (t : State) : Prop :=
  ∃ ds, t.decls = ds.reverse ++ s.decls ∧
    ∀ (a : Assign) (xs : Γ.Values RuntimeValue), Bound a s.nextId Γ env xs →
    ∀ (mem : MemoryState) (K : Assign → MemoryState → Tree)
      (k : α.Values RuntimeValue → MemoryState → Tree),
      (∀ b y m, Ext a s.nextId b t.nextId → Bound b t.nextId α out y → K b m = k y m) →
      CTree.CreateProg.semanticsDecls ds a mem K = c.run xs mem k

theorem correct {Γ α : Shape} (c : Create Γ α) (env : Γ.Values ValueHandle) (s : State) :
    let out := (c.lower env).run s
    Correct c env s out.1 out.2 := by
  induction c generalizing s with
  | ret ref =>
    refine ⟨[], rfl, ?_⟩
    intro a xs he mem K k h
    exact h a _ mem Ext.refl (he.eval ref)
  | bind first body ih₁ ih₂ =>
    obtain ⟨⟨mid, t⟩, h₁⟩ := unpack ((first.lower env).run s)
    obtain ⟨⟨out, u⟩, h₂⟩ := unpack ((body.lower (mid, env)).run t)
    have g := ih₁ env s
    have f := ih₂ (mid, env) t
    rw [h₁] at g
    rw [h₂] at f
    obtain ⟨ds, hd, d⟩ := g
    obtain ⟨es, he, e⟩ := f
    simp only [lower, Bind.bind, h₁, h₂]
    refine ⟨ds ++ es, ?_, ?_⟩
    · change u.decls = es.reverse ++ t.decls at he
      change t.decls = ds.reverse ++ s.decls at hd
      rw [he, hd, List.reverse_append, List.append_assoc]
    intro a xs ha mem K k h
    rw [append, run]
    apply d a xs ha
    intro b y m ab hy
    apply e b (y, xs) ⟨hy, ha.extend ab⟩
    exact fun c z m bc => h c z m (ab.trans bc)
  | op code inputs ts prop =>
    refine ⟨decls code (inputs.map (fun r => r.2.eval env)) ts prop s.nextId, rfl, ?_⟩
    intro a xs ha mem K k h
    let n := s.nextId
    let i := n + ts.length
    let b := (putTypes ts n a).bindProperty ⟨i⟩ prop
    have ext : Ext (putTypes ts n a) i b (i + 2) := by
      refine ⟨by omega, fun j hj => ?_⟩
      simp [b, SemanticAssignment.bindProperty, Nat.ne_of_lt hj]
    have ab := (types_ext ts n a).trans ext
    have hv := resolve inputs (ha.extend ab)
    have ht := types_get ts n a ext
    have hp : b.getProperty ⟨i⟩ = some prop := by
      simp [b, SemanticAssignment.getProperty, SemanticAssignment.bindProperty]
    rw [decls, append, types_semantics, run]
    simp only [CTree.CreateProg.semanticsDecls, CTree.CreateDecl.semantics]
    dsimp [b, i, n] at hv ht hp
    rw [hv, ht, hp]
    simp only [bind_values]
    apply congrArg (fun f => _root_.CTree.bind
      (Veir.CTree.interpretOp' code prop ts.toArray
        (inputs.map (fun r => r.2.eval xs)).toArray #[] mem) f)
    funext result
    obtain ⟨bc, bound⟩ := results_bound ts (i + 2) b (readResults result.1 ts 0)
    exact h _ _ _ (ab.trans bc) bound

public theorem realizes (ts : List TypeAttr) (c : Create Γ (bundle ts)) :
    Realizes (fun xs => c.lower xs) (fun ys => ⟨(flatten ts ys).toArray⟩) (c.semantics ts) := by
  intro m a xs h mem
  let init : State := { nextId := m.numHandles }
  obtain ⟨ds, hd, g⟩ := correct c m.exports init
  simp only [CreateProg.build, CTree.CreateProg.semantics, semantics]
  dsimp [init] at hd
  rw [hd]
  simp only [List.append_nil, List.reverse_reverse]
  apply g a xs h
  intro b y memory _ hy
  dsimp only [init] at hy
  rw [get_values ts hy]

end Create

public theorem Root.rewrite_valid_iff (p : Root α) (c : Create α (bundle p.op.types)) :
    CTree.Pattern.Valid (p.rewrite c) ↔ checkStatic (p.rewrite c) = true ∧
      p.Preserves (c.semantics p.op.types) := by
  rw [checkStatic_iff, and_assoc]
  exact p.valid_iff (c.realizes p.op.types)

public theorem Root.rewrite_valid (p : Root α) (c : Create α (bundle p.op.types))
    (proof : p.Preserves (c.semantics p.op.types))
    (checked : checkStatic (p.rewrite c) = true := by decide +kernel) :
    CTree.Pattern.Valid (p.rewrite c) :=
  (p.rewrite_valid_iff c).mpr ⟨checked, proof⟩

public section

/-- Shorthand for creating a single operation with the root's result signature. -/
structure CreateOne (α : Shape) where
  code : OpCode
  inputs : List (Σ ty, Ref α (.value ty))
  properties : propertiesOf code := default

@[expose]
def CreateOne.program (op : CreateOne α) (ts : List TypeAttr) : Create α (bundle ts) :=
  .op op.code op.inputs ts op.properties

@[expose]
def Root.replace (p : Root α) (op : CreateOne α) : Pattern OpCode :=
  p.rewrite (op.program p.op.types)

theorem Root.replace_valid (p : Root α) (op : CreateOne α)
    (proof : p.Preserves ((op.program p.op.types).semantics p.op.types))
    (checked : checkStatic (p.replace op) = true := by decide +kernel) :
    CTree.Pattern.Valid (p.replace op) :=
  p.rewrite_valid _ proof checked

end

end Veir.Puddle.Scoped.IR
