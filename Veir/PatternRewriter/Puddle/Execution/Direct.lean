module

public import Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToFlat
import all Veir.IR.Basic
import all Veir.IR.OpCode

/-! # Compile checks and creation from scoped syntax

Only the backwards graph walk uses numeric handles. Once its plan is known,
resolve references and helper scopes while preparing the rule. At run time
an inspection adds a typed capture, and a successful match saves the inputs
needed by creation before handing exclusive ownership of the IR to the writer.
-/

namespace Veir.Puddle.Scoped
namespace Direct

open Execution

universe u v
variable {σ τ ρ A B C : Type} {F : Type → Type u} {G : Type → Type v}

abbrev Read (σ X : Type) := σ → X

/-- Keep uninspected graph subtrees in their original representation.
Only resolve a leaf when a guard, inspection or creation actually uses it. -/
inductive Env (F : Type → Type u) : Shape → Type (max 1 u) where
  | graph {a : Shape} (p : Plan) (hs : a.H) (lift : ∀ {X : Type}, Read Captures X → F X) : Env F a
  | pair (a : Env F α) (b : Env F β) : Env F (.pair α β)
  | unit : Env F .unit
  | value (v : F ValuePtr) : Env F .value
  | type (t : F TypeAttr) : Env F .type
  | prop (c : OpCode) (v : F (propertiesOf c)) : Env F (.prop c)

def Env.fst : Env F (.pair a b) → Env F a
  | .graph p hs lift => .graph p hs.1 lift
  | .pair x _ => x

def Env.snd : Env F (.pair a b) → Env F b
  | .graph p hs lift => .graph p hs.2 lift
  | .pair _ y => y

def project (env : Env F Γ) : Ref Γ α → Env F α
  | .input => env
  | .unit => .unit
  | .pair a b => .pair (project env a) (project env b)
  | .fst p => (project env p).fst
  | .snd p => (project env p).snd

def convert (f : ∀ {X : Type}, F X → G X) : Env F a → Env G a
  | .graph p hs lift => .graph p hs (fun r => f (lift r))
  | .pair a b => .pair (convert f a) (convert f b)
  | .unit => .unit
  | .value x => .value (f x)
  | .type x => .type (f x)
  | .prop c x => .prop c (f x)

def Env.op : Env F .op → Option (F OperationPtr)
  | .graph p h lift => do
    let some (.op i) := p.origins[h.id]? | none
    return lift fun x => x.2[i]!.1

def Env.val : Env F .value → Option (F ValuePtr)
  | .value x => some x
  | .graph p h lift => do
    let some (.value s) := p.origins[h.id]? | none
    return lift fun x => s.read x.2

def Env.ty : Env F .type → Option (F TypeAttr)
  | .type x => some x
  | .graph p h lift => do
    let some (.type s) := p.origins[h.id]? | none
    return lift fun x => s.read x.1 x.2

def Env.property : Env F (.prop c) → Option (F (propertiesOf c))
  | .prop _ x => some x
  | .graph p h lift => do
    let some (.property d i) := p.origins[h.id]? | none
    if c ≠ d then none else
      return lift fun x => x.2[i]!.1.getProperties! x.1 c

def splitMeta : (s : MetadataTuple.Shape OpCode H) → (σ → s.Values) → Env (Read σ) s.toScopedShape
  | .unit, _ => .unit
  | .atom .type, f => .type f
  | .atom (.property c), f => .prop c f
  | .cons .type t, f => .pair (.type fun x => (f x).1) (splitMeta t fun x => (f x).2)
  | .cons (.property c) t, f => .pair (.prop c fun x => (f x).1) (splitMeta t fun x => (f x).2)

def gather (unit : F Unit) (pair : ∀ {X Y}, F X → F Y → F (X × Y)) :
    (s : MetadataTuple.Shape OpCode H) → Env F s.toScopedShape → Option (F s.Values)
  | .unit, _ => some unit
  | .atom .type, x => x.ty
  | .atom (.property _), x => x.property
  | .cons .type t, x => do return pair (← x.fst.ty) (← gather unit pair t x.snd)
  | .cons (.property _) t, x => do return pair (← x.fst.property) (← gather unit pair t x.snd)

abbrev Ctx := WfIRContext OpCode
abbrev Result := Option (Ctx × Array OperationPtr × Array ValuePtr)

structure Matcher (σ : Type) where
  Saved : Type
  visit : σ → Option Saved
  rewrite : Ctx → Saved → Result

/-- No reindexing is needed for guards or constant bindings. -/
inductive Back (σ : Type) : Type → Type 1 where
  | same : Back σ σ
  | drop {τ : Type} (f : τ → σ) : Back σ τ

def Back.comp (f : Back σ τ) (g : Back τ ρ) : Back σ ρ :=
  match f, g with
  | .same, g => g
  | f, .same => f
  | .drop f, .drop g => .drop (f ∘ g)

/-- Each inspection changes the type of the captures. The continuation
also receives a projection back to the caller's captures. -/
def checks {σ : Type} (q : MatchProg .deferred Γ α) (ctx : σ → Context) (env : Env (Read σ) Γ)
    (k : ∀ {τ : Type}, Back σ τ → Env (Read τ) α → Option (Matcher τ)) : Option (Matcher σ) :=
  match q with
  | .ret r => k .same (project env r)
  | .scope args body => checks body ctx (project env args) k
  | .guard (s := s) args test => do
    let some read := gather (F := Read σ) (fun _ => ()) (fun a b x => (a x, b x))
      s.shape (project env args) | none
    let next ← k .same .unit
    return ⟨next.Saved, fun x => if test (read x) then next.visit x else none, next.rewrite⟩
  | .inspect (s := s) op inspect => do
    let some read := (project env op).op | none
    let next ← k (τ := s.shape.Values × σ) (.drop Prod.snd) (splitMeta s.shape Prod.fst)
    return ⟨next.Saved, fun x => do
      let v ← inspect (ctx x) (read x)
      next.visit (v, x), next.rewrite⟩
  | .bind first body =>
    checks first ctx env fun prior out =>
      match prior with
      | .same => checks body ctx (.pair out env) k
      | .drop f =>
        checks body (ctx ∘ f) (.pair out (convert (G := Read _) (fun r => r ∘ f) env))
          fun back y => k ((Back.drop f).comp back) y

/-- A creation argument can depend on the original match (σ), earlier
creation results (τ), or both. Only Saved survives the first mutation. -/
structure Arg (σ τ A : Type) where
  Saved : Type
  save : σ → Saved
  get : Saved → τ → A

def Arg.before (f : σ → A) : Arg σ τ A := ⟨A, f, fun a _ => a⟩
def Arg.localVal (f : τ → A) : Arg σ τ A := ⟨Unit, fun _ => (), fun _ => f⟩
def Arg.reindex (prior : ρ → τ) (a : Arg σ τ A) : Arg σ ρ A :=
  ⟨a.Saved, a.save, fun x y => a.get x (prior y)⟩

def Arg.map (f : A → B) (a : Arg σ τ A) : Arg σ τ B :=
  ⟨a.Saved, a.save, fun x y => f (a.get x y)⟩

def Arg.zip (f : A → B → C) (a : Arg σ τ A) (b : Arg σ τ B) : Arg σ τ C :=
  ⟨a.Saved × b.Saved, fun x => (a.save x, b.save x), fun x y => f (a.get x.1 y) (b.get x.2 y)⟩

def vector : List (Arg σ τ A) → Arg σ τ (Array A)
  | [] => .localVal fun _ => #[]
  | [x] => x.map fun a => #[a]
  | [x, y] => .zip (fun a b => #[a, b]) x y
  | xs => xs.foldl (Arg.zip Array.push) (.localVal fun _ => Array.emptyWithCapacity xs.length)

def results (i : Nat) : (n : Nat) → Env (Arg σ (OperationPtr × τ)) (many n)
  | 0 => .unit
  | n+1 => .pair (.value (Arg.localVal fun x => (x.1.getResult i : ValuePtr))) (results (i+1) n)

def values : (n : Nat) → Env (Arg σ τ) (many n) → Option (List (Arg σ τ ValuePtr))
  | 0, _ => some []
  | n+1, x => do return (← x.fst.val) :: (← values n x.snd)

abbrev Writer (σ τ : Type) := Arg σ τ (Ctx → Array OperationPtr → Result)

def build {τ : Type} (q : BuildProg Γ α) (env : Env (Arg σ τ) Γ)
    (k : ∀ {ρ : Type}, Back τ ρ → Env (Arg σ ρ) α → Option (Writer σ ρ)) : Option (Writer σ τ) :=
  match q with
  | .ret r => k .same (project env r)
  | .type ty => k .same (.type (.localVal fun _ => ty))
  | .prop c p => k .same (.prop c (.localVal fun _ => p))
  | .bind first body =>
    build first env fun prior out =>
      match prior with
      | .same => build body (.pair out env) k
      | .drop f =>
        build body (.pair out (convert (fun a => a.reindex f) env))
          fun back y => k ((Back.drop f).comp back) y
  | .native (s := s) (t := t) xs f => do
    let arg ← gather (F := Arg σ τ) (.localVal fun _ => ()) (Arg.zip Prod.mk)
      s.shape (project env xs)
    let outputs := splitMeta (σ := t.shape.Values × τ) t.shape Prod.fst
    let next ← k (.drop Prod.snd) (convert Arg.localVal outputs)
    return ⟨arg.Saved × next.Saved, fun x => (arg.save x, next.save x), fun saved y ctx ops => do
      let out ← f (arg.get saved.1 y)
      next.get saved.2 (out, y) ctx ops⟩
  | .op c xs ts prop => do
    let operands := vector (← xs.mapM fun x => (project env x).val)
    let types := vector (← ts.mapM fun t => (project env t).ty)
    let props ← (project env prop).property
    let n := ts.length
    let next ← k (.drop Prod.snd) (results 0 n)
    return ⟨operands.Saved × types.Saved × props.Saved × next.Saved,
      fun x => (operands.save x, types.save x, props.save x, next.save x),
      fun saved y ctx ops => do
        let vs := operands.get saved.1 y
        let tys := types.get saved.2.1 y
        let p := props.get saved.2.2.1 y
        if h : ∀ v ∈ vs, v.InBounds ctx.raw then
          let (ctx', o) ← WfRewriter.createOp ctx c tys vs #[] #[] p none h
          guard (o.getNumResults! ctx'.raw == n)
          next.get saved.2.2.2 (o, y) ctx' (ops.push o)
        else none⟩

def finish (n : Nat) (q : BuildProg Γ (many n)) (env : Env (Read σ) Γ) : Option (Matcher σ) := do
  if h : n = 1 then
    if let .ret r := (h ▸ q : BuildProg Γ (many 1)) then
      let some read := (project env r).fst.val | none
      return ⟨ValuePtr, fun x => some (read x), fun ctx v => some (ctx, #[], #[v])⟩
  let w ← build (τ := Unit) q (convert Arg.before env) fun _ out => do
    let vs := vector (← values n out)
    return ⟨vs.Saved, vs.save, fun saved y ctx ops => some (ctx, ops, vs.get saved y)⟩
  return ⟨w.Saved, fun x => some (w.save x), fun ctx x => w.get x () ctx #[]⟩

/-- Compile only the structural graph via handles. Resolve checks and creation from scoped references. -/
def compile (r : Pattern Γ Δ) : Executable :=
  let g := r.graph.lower () 0
  let xs := (r.root.operands.map (·.eval g.out)).toArray
  let ts := (r.root.resultTypes.map (·.eval g.out)).toArray
  let n := r.root.resultTypes.length
  let rs := (flatten n (fresh (g.next+2) n)).toArray
  let p := plan r.root.code xs ts ⟨g.next+1⟩ ⟨g.next⟩ rs g.decls.reverse
  let env : Env (Read Captures) (.pair r.root.rootOutputs Γ) :=
    .graph p ((⟨g.next⟩, ⟨g.next+1⟩), g.out) id
  match checks r.checks Prod.fst env (fun _ out => finish n r.create out) with
  | none => ⟨r.root.code, Unit, fun _ _ _ _ => none, fun _ _ => none⟩
  | some post =>
    let instructions := optimize p.steps.toList 1
    let count := p.count
    let test := r.root.propPred
    let m := xs.size
    ⟨r.root.code, post.Saved, (fun ctx o data h => do
      guard (data.results.size == n && data.operands.size == m && test (h ▸ data.properties))
      let ops ← runSteps instructions ctx (start o data count)
      post.visit (ctx, ops)), post.rewrite⟩

end Direct

end Veir.Puddle.Scoped
