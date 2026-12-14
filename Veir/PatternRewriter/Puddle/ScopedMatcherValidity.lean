module

public import Veir.PatternRewriter.Puddle.ScopedBuilders
public import Veir.PatternRewriter.Puddle.ScopedProgramValidity

/-! # Reasoning about a matcher whose checks run after the graph

Structural matches and checks are universal quantifiers with premises. A
helper's checks read only its private graph outputs, so they can commute
past the remainder of the graph and the root in the preservation proof.
This does not change the order of any executable declarations. -/

namespace Veir.Puddle.Scoped.Program

public section

@[expose] def Matcher.ModelsWith (m : Matcher α β) (k : α.V → β.V → Prop) : Prop :=
  m.graph.Models () fun x => m.checks.Models x.2 (k x.1)

@[expose] def Matcher.Models (m : Matcher α) (k : α.V → Prop) : Prop :=
  m.ModelsWith fun a _ => k a

@[puddle_match] theorem Matcher.unit_models (m : Matcher α) (k : α.V → Slot.unit.V → Prop) :
    m.ModelsWith k ↔ m.Models (fun a => k a ()) := by
  have h : k = fun a (_ : Slot.unit.V) => k a () := by funext a u; cases u; rfl
  exact iff_of_eq (congrArg m.ModelsWith h)

namespace Matcher

-- Expose only the sequencing, keeping operations and helper calls intact.
theorem bind_models {g : Bool} {Γ α β : Slot} (env : Γ.V) (q : Match g Γ α)
    (r : Match g (.pair α Γ) β) (k : β.V → Prop) :
    (q.bind r).Models env k ↔ q.Models env fun x => r.Models (x, env) k := by rfl

theorem ret_models {g : Bool} {Γ α : Slot} (env : Γ.V) (r : Ref Γ α) (k : α.V → Prop) :
    (Match.ret (g := g) r).Models env k ↔ k (r.eval env) := by rfl

theorem scope_models {g : Bool} {Γ α δ : Slot} (env : Γ.V) (r : Ref Γ δ)
    (q : Match g δ α) (k : α.V → Prop) :
    (Match.scope r q).Models env k ↔ q.Models (r.eval env) k := by rfl

variable {A B : Type} {Γ : Slot}

/-- Predicates with this form commute when their inputs are independent. -/
private def Universal (p : (A → Prop) → Prop) : Prop :=
  ∃ r : A → Prop, ∀ k, p k ↔ ∀ x, r x → k x

private theorem Universal.ret (a : A) : Universal (fun k => k a) :=
  ⟨(· = a), fun k => by simp⟩

private theorem Universal.bind {p : (A → Prop) → Prop} {q : A → (B → Prop) → Prop}
    (hp : Universal p) (hq : ∀ a, Universal (q a)) :
    Universal (fun k => p fun a => q a k) := by
  obtain ⟨r, hr⟩ := hp
  let s := fun a => Classical.choose (hq a)
  have hs := fun a => Classical.choose_spec (hq a)
  refine ⟨fun b => ∃ a, r a ∧ s a b, fun k => ?_⟩
  simp only [hr, hs]
  exact ⟨fun h b ⟨a, ha, hb⟩ => h a ha b hb, fun h a ha b hb => h b ⟨a, ha, hb⟩⟩

private theorem outputs (env : Γ.V) (ts : List (Ref Γ .type)) :
    Universal (allResults env ts) := by
  induction ts with
  | nil => exact Universal.ret ()
  | cons t ts ih =>
    simp only [allResults]
    obtain ⟨r, hr⟩ := ih
    refine ⟨fun xs => xs.1.2 = t.eval env ∧ r xs.2, fun k => ?_⟩
    simp only [hr]
    exact ⟨fun h ⟨⟨v, _⟩, xs⟩ ⟨eq, hx⟩ => by dsimp at eq; rw [eq]; exact h v xs hx,
      fun h v xs hx => h ((v, _), xs) ⟨rfl, hx⟩⟩

private theorem rootModels (o : Operation Γ) (env : Γ.V) : Universal (o.Models env) := by
  refine ⟨fun p => o.test p = true ∧ IsFromVerifiedOp o.code
    (o.inputs.map (fun x => (x.eval env).2)).toArray (o.types.map (·.eval env)).toArray p,
    fun k => ?_⟩
  simp only [Operation.Models, and_imp]

private theorem matchModels (q : Match g Γ α) (env : Γ.V) :
    Universal (q.Models env) := by
  induction q with
  | ret r => exact Universal.ret (r.eval env)
  | scope r _ ih => exact ih (r.eval env)
  | bind _ body i j =>
    exact Universal.bind (i env) (q := fun x => Match.Models (x, env) body) (fun x => j (x, env))
  | type t => exact ⟨fun x => t x = true, fun _ => Iff.rfl⟩
  | value t =>
    refine ⟨fun x => x.2 = t.eval env ∧ x.1.Conforms (t.eval env), fun k => ?_⟩
    exact ⟨fun h ⟨v, _⟩ ⟨eq, hv⟩ => by dsimp at eq; rw [eq]; exact h v hv, fun h v hv => h (v, _) ⟨rfl, hv⟩⟩
  | op o =>
    rw [show (Match.op o).Models env = fun k => (Match.op o).Models env k from rfl]
    simp only [Match.Models]
    apply Universal.bind (rootModels o env)
    intro p
    apply Universal.bind (outputs env o.types)
    intro vs
    refine ⟨fun x => x = (((), p), vs) ∧
      CTree.CanInterpretTo o.code p (o.types.map (·.eval env)).toArray
        (o.inputs.map (fun x => (x.eval env).1)).toArray (.ok (resultValues o.types.length vs)),
      fun k => ?_⟩
    simp
  | @guard _ _ s xs test =>
    exact ⟨fun _ => test (Meta.values s.shape (xs.eval env)) = true,
      fun k => ⟨fun h _ => h, fun h => h ()⟩⟩
  | @inspect _ _ s _ _ =>
    refine ⟨fun x => ∃ v, x = Meta.unpack s.shape v, fun k => ?_⟩
    exact ⟨fun h _ ⟨v, eq⟩ => eq.symm ▸ h v, fun h v => h _ ⟨v, rfl⟩⟩

/-- Mark a deferred check while the proof preparer pairs it with its graph. -/
@[expose] def Later (m : Matcher α β) (w : m.locals.V) (k : β.V → Prop) :=
  m.checks.Models w k

theorem finish_models (m : Matcher α β) (env : Γ.V) (r : Ref Γ m.locals) (k : β.V → Prop) :
    (m.finish r).Models env k ↔ m.Later (r.eval env) k := by
  unfold finish
  rfl

private theorem pull (m : Matcher α β) (w : m.locals.V) (p : (A → Prop) → Prop)
    (hp : Universal p) (k : A → Prop) (f : A → β.V → Prop)
    (h : ∀ x, k x ↔ m.Later w (f x)) :
    p k ↔ m.Later w fun y => p fun x => f x y := by
  obtain ⟨r, hr⟩ := hp
  obtain ⟨s, hs⟩ := matchModels m.checks w
  simp only [hr, h, Later, hs]
  exact ⟨fun H y hy x hx => H x hx y hy, fun H x hx y hy => H y hy x hx⟩

theorem pullMatch (m : Matcher α β) (w : m.locals.V) (q : Match g Γ δ) (env : Γ.V)
    (k : δ.V → Prop) (f : δ.V → β.V → Prop) (h : ∀ x, k x ↔ m.Later w (f x)) :
    q.Models env k ↔ m.Later w fun y => q.Models env fun x => f x y :=
  pull m w _ (matchModels q env) k f h

theorem pullRoot (m : Matcher α β) (w : m.locals.V) (o : Operation Γ) (env : Γ.V)
    (k : propertiesOf o.code → Prop) (f : propertiesOf o.code → β.V → Prop)
    (h : ∀ x, k x ↔ m.Later w (f x)) :
    o.Models env k ↔ m.Later w fun y => o.Models env fun x => f x y :=
  pull m w _ (rootModels o env) k f h

theorem regroup (m : Matcher α β) (k : (Slot.pair α m.locals).V → Prop)
    (f : α.V → β.V → Prop) (h : ∀ x, k x ↔ m.Later x.2 (f x.1)) :
    m.graph.Models () k ↔ m.ModelsWith f := by
  unfold ModelsWith
  rw [funext (fun x => propext (h x))]
  rfl

/-- A placeholder only used to abstract a private, unused input from a
continuation. The type of `regroup` requires definitional independence. -/
@[expose] def placeholder : (s : Slot) → s.V
  | .unit | .op => ()
  | .type | .prop _ | .value => default
  | .pair a b => (placeholder a, placeholder b)

end Matcher
end
end Veir.Puddle.Scoped.Program
