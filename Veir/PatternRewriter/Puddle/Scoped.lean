module

public import Veir.PatternRewriter.Puddle.Simp
public meta import Lean.Parser.Do

/-!
# A small, scoped matcher language

An experiment in representing Puddle bindings. The input is a stream of natural numbers.
A matcher can consume a bounded number, name a result, and return an expression.
There are no IR operations in this model.

`Matcher Γ α` is a first-order program with inputs of shape `Γ` and output of shape `α`.
A bind extends the inputs of its body with the result of its first program. References
are projections from this product, so neither fresh identifiers nor a scope checker are
needed. A closed program has input `Unit`.

`Matches` abstracts over the input stream. `matches_iff_run` justifies this abstraction
once for the whole language. A helper's own semantic lemmas can then be registered in
`puddle` without exposing its implementation at call sites.
-/

namespace Veir.Puddle.Scoped

public section

/-- Expressions over the current scope. Only a bind can introduce another input. -/
inductive Expr : Type → Type → Type 1 where
  | input : Expr Γ Γ
  | lit (n : Nat) : Expr Γ Nat
  | add (x y : Expr Γ Nat) : Expr Γ Nat
  | pair (x : Expr Γ α) (y : Expr Γ β) : Expr Γ (α × β)
  | fst (p : Expr Γ (α × β)) : Expr Γ α
  | snd (p : Expr Γ (α × β)) : Expr Γ β
  | weaken (x : Expr Γ α) : Expr (β × Γ) α

/-- Read an expression in its scope. -/
@[expose, puddle]
def Expr.eval (env : Γ) : Expr Γ α → α
  | .input => env
  | .lit n => n
  | .add x y => x.eval env + y.eval env
  | .pair x y => (x.eval env, y.eval env)
  | .fst p => (p.eval env).1
  | .snd p => (p.eval env).2
  | .weaken x => x.eval env.2

/-- A read consumes one input if it is strictly below the symbolic bound. -/
inductive Matcher : Type → Type → Type 1 where
  | read (bound : Expr Γ Nat) : Matcher Γ Nat
  | ret (value : Expr Γ α) : Matcher Γ α
  | bind (first : Matcher Γ α) (body : Matcher (α × Γ) β) : Matcher Γ β

namespace Matcher

/-- The function is applied while building the AST. It is never stored in it. -/
@[expose, inline, puddle]
def letIn (first : Matcher Γ α)
    (body : Expr (α × Γ) α → (∀ {δ}, Expr Γ δ → Expr (α × Γ) δ) → Matcher (α × Γ) β) : Matcher Γ β :=
  .bind first (body (.fst .input) Expr.weaken)

/-- Return the output and the unconsumed suffix, or reject the match. -/
@[expose]
def run (env : Γ) (xs : List Nat) : Matcher Γ α → Option (α × List Nat)
  | .read bound =>
    match xs with
    | [] => none
    | x :: rest => if x < bound.eval env then some (x, rest) else none
  | .ret value => some (value.eval env, xs)
  | .bind first body => do
    let (x, rest) ← first.run env xs
    body.run (x, env) rest

/-- Possible outputs. Both uses of a bound reference denote the same symbolic value. -/
@[expose, puddle]
def Matches (env : Γ) : Matcher Γ α → α → Prop
  | .read bound, x => x < bound.eval env
  | .ret value, x => x = value.eval env
  | .bind first body, y => ∃ x, first.Matches env x ∧ body.Matches (x, env) y

/-- A closed matcher can be used as a predicate. -/
instance : Membership α (Matcher Unit α) where
  mem m x := m.Matches () x

@[puddle] theorem mem_iff (m : Matcher Unit α) (x : α) : x ∈ m ↔ m.Matches () x := Iff.rfl

/-- Simplify a universally quantified consumer before expanding `Matches` to existentials.
Expose the outer bind first with `simp only [myMatcher, Matcher.mem_iff, Matcher.letIn]`. -/
@[puddle ↓] theorem forall_bind (first : Matcher Γ α) (body : Matcher (α × Γ) β)
    (env : Γ) (P : β → Prop) :
    (∀ y, (first.bind body).Matches env y → P y) ↔
    ∀ x, first.Matches env x → ∀ y, body.Matches (x, env) y → P y := by
  constructor
  · exact fun h x hx y hy => h y ⟨x, hx, hy⟩
  · rintro h y ⟨x, hx, hy⟩
    exact h x hx y hy

@[puddle ↓] theorem forall_ret (value : Expr Γ α) (env : Γ) (P : α → Prop) :
    (∀ x, (Matcher.ret value).Matches env x → P x) ↔ P (value.eval env) := by
  simp [Matches]

/-- One bind in a universal query. Keep this folded during `simp` so that rewriting
a helper predicate never has to traverse the tail under its new quantifier. -/
@[expose]
def forallStep (test : Γ → α → Prop) (next : α × Γ → (β → Prop) → Prop)
    (env : Γ) (P : β → Prop) : Prop :=
  ∀ x, test env x → next (x, env) P

/-- Assemble a universal query as a sequence of steps. Each test is a predicate
over its own local inputs. Only after the predicates have been simplified do we
thread the concrete environment through them, by definitional reduction. -/
@[expose]
def Forall : Matcher Γ α → Γ → (α → Prop) → Prop
  | .ret value => fun env P => P (value.eval env)
  | .read bound => fun env P => ∀ x, x < bound.eval env → P x
  | .bind first body => forallStep (fun env x => first.Matches env x) body.Forall

theorem forall_matches (m : Matcher Γ α) (env : Γ) (P : α → Prop) :
    (∀ x, m.Matches env x → P x) ↔ m.Forall env P := by
  induction m with
  | read => simp only [Matches, Forall]
  | ret => exact forall_ret _ _ _
  | bind first body _ ih =>
    rw [forall_bind, Forall, forallStep]
    simp only [ih]

/-- On long chains use `rw [Matcher.forall_mem]`, expose the steps with
`dsimp only [myMatcher, Matcher.letIn, Matcher.Forall]`, apply the handwritten helper
rules with `simp only [puddle]`, then `dsimp only [Matcher.forallStep, Expr.eval]`. -/
theorem forall_mem (m : Matcher Unit α) (P : α → Prop) :
    (∀ x ∈ m, P x) ↔ m.Forall () P := m.forall_matches () P

theorem run_sound {m : Matcher Γ α} {env : Γ} {xs rest : List Nat} {x : α}
    (h : m.run env xs = some (x, rest)) : m.Matches env x := by
  induction m generalizing xs rest with
  | read bound =>
    cases xs <;> simp [run, Matches] at *
    obtain ⟨hlt, rfl, rfl⟩ := h
    exact hlt
  | ret =>
    simp [run, Matches] at *
    exact h.1.symm
  | bind first body ih₁ ih₂ =>
    simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, ys⟩, ha, hb⟩ := h
    exact ⟨a, ih₁ ha, ih₂ hb⟩

/-- Completeness with an arbitrary suffix allows a matcher to precede another one. -/
theorem run_complete {m : Matcher Γ α} {env : Γ} {x : α} (h : m.Matches env x)
    (rest : List Nat) : ∃ xs, m.run env xs = some (x, rest) := by
  induction m generalizing rest with
  | read bound =>
    exact ⟨x :: rest, by simp [run, show x < bound.eval env from h]⟩
  | ret value =>
    exact ⟨rest, by simp [run, show x = value.eval env from h]⟩
  | bind first body ih₁ ih₂ =>
    obtain ⟨a, ha, hb⟩ := h
    obtain ⟨ys, hy⟩ := ih₂ hb rest
    obtain ⟨xs, hx⟩ := ih₁ ha ys
    exact ⟨xs, by simp [run, hx, hy]⟩

theorem matches_iff_run (m : Matcher Γ α) (env : Γ) (x : α) :
    m.Matches env x ↔ ∃ xs, m.run env xs = some (x, []) :=
  ⟨fun h => run_complete h [], fun ⟨_, h⟩ => run_sound h⟩

/-- Apply a scope- and type-preserving transformation to every instruction's expression.
The transformation can inspect the entire expression, including all its subexpressions. -/
@[expose]
def mapExpr (f : ∀ {Δ δ}, Expr Δ δ → Expr Δ δ) : Matcher Γ α → Matcher Γ α
  | .read bound => .read (f bound)
  | .ret value => .ret (f value)
  | .bind first body => .bind (first.mapExpr f) (body.mapExpr f)

/-- A local expression rewrite preserves even the unconsumed input and rejection behavior. -/
theorem run_mapExpr (f : ∀ {Δ δ}, Expr Δ δ → Expr Δ δ)
    (hf : ∀ {Δ δ} (env : Δ) (e : Expr Δ δ), (f e).eval env = e.eval env)
    (m : Matcher Γ α) (env : Γ) (xs : List Nat) :
    (m.mapExpr f).run env xs = m.run env xs := by
  induction m generalizing xs with
  | read | ret => simp only [mapExpr, run, hf]
  | bind first body ih₁ ih₂ => simp only [mapExpr, run, ih₁, ih₂]

end Matcher

open Lean in
/-- Include the base identifier of field notation such as `p.fst`. Overestimating the
set (e.g. due to a local binder in a term) only produces an extra weakening. -/
private meta partial def references (scope : NameMap Ident) (names : NameSet) : Syntax → NameSet
  | .ident _ _ id _ =>
    let view := extractMacroScopes id
    let base := { view with name := view.name.getRoot }.review
    if scope.contains base then names.insert base else names
  | .node _ _ args => args.foldl (references scope) names
  | _ => names

open Lean Parser.Term in
/-- Track names used later to avoid generating quadratically many let-bindings for
a long sequence of reads that only use their immediate predecessor. -/
private meta def expandMatcher (names : NameMap Ident) : List DoElem → MacroM (Term × NameSet)
  | elem :: rest => do
    match elem with
    | `(doElem| return $value:term) =>
      unless rest.isEmpty do Macro.throwErrorAt elem "return must be last"
      return (← `(.ret $value), references names {} value)
    | `(doElem| let $x:ident ← $action:term) =>
      let (body, used) ← expandMatcher (names.insert x.getId x) rest
      let used := used.erase x.getId
      let mut body := body
      for id in used do
        if let some name := names.find? id then
          body ← `(let $name := previous $name; $body)
      let term ← `(.letIn $action (fun $x previous => $body))
      return (term, references names used action)
    | _ => Macro.throwErrorAt elem "expected `let x ← matcher` or a final `return`"
  | [] => Macro.throwError "missing final `return`"

open Lean Parser.Term in
/-- A scoped subset of `do` supporting `let name ← action` and a final `return expr`.
References bound in the block are automatically lifted under subsequent binds. The
expected type selects the `.letIn` and `.ret` constructors. -/
scoped macro "puddle_do " seq:doSeq : term => do
  return (← expandMatcher {} (getDoElems seq).toList).1

end

end Veir.Puddle.Scoped
