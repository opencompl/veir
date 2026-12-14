module

public import Veir.PatternRewriter.Puddle.IR.Scoped.Validity

/-! # Reasoning about a matcher whose checks run after the graph

Structural matches and checks are universal quantifiers with premises. A
helper's checks read only its private graph outputs, so they can commute
past the remainder of the graph and the root in the preservation proof.
This does not change the order of any executable declarations. -/

namespace Veir.Puddle.Scoped

public section

variable {ι : Shape}

@[expose] def Matcher.ModelsWith (args : ι.V) (m : Matcher ι α β) (k : α.V → β.V → Prop) : Prop :=
  m.graph.Models args fun x => m.checks.Models x.2 (k x.1)

@[expose] def Matcher.Models (args : ι.V) (m : Matcher ι α) (k : α.V → Prop) : Prop :=
  m.ModelsWith args fun a _ => k a

@[puddle_match ↓] theorem Matcher.unit_models (m : Matcher ι α) (args : ι.V)
    (k : α.V → Shape.unit.V → Prop) :
    m.ModelsWith args k ↔ m.Models args (fun a => k a ()) := by
  have h : k = fun a (_ : Shape.unit.V) => k a () := by funext a u; cases u; rfl
  exact iff_of_eq (congrArg (m.ModelsWith args) h)

namespace Matcher

variable {A B : Type} {Γ : Shape}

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
    refine ⟨fun xs => xs.1.2 = t.symbolic env ∧ r xs.2, fun k => ?_⟩
    simp only [hr]
    exact ⟨fun h ⟨⟨v, _⟩, xs⟩ ⟨eq, hx⟩ => by dsimp at eq; rw [eq]; exact h v xs hx,
      fun h v xs hx => h ((v, _), xs) ⟨rfl, hx⟩⟩

private theorem rootModels (o : OperationPattern Γ) (env : Γ.V) : Universal (o.Models env) := by
  refine ⟨fun p => o.propPred p = true ∧ IsFromVerifiedOp o.code
    (o.operands.map (fun x => (x.symbolic env).2)).toArray (o.resultTypes.map (·.symbolic env)).toArray p,
    fun k => ?_⟩
  simp only [OperationPattern.Models, and_imp]

private theorem matchModels (q : MatchProg g Γ α) (env : Γ.V) :
    Universal (q.Models env) := by
  induction q with
  | ret r => exact Universal.ret (r.symbolic env)
  | scope r _ ih => exact ih (r.symbolic env)
  | bind _ body i j =>
    exact Universal.bind (i env) (q := fun x => MatchProg.Models (x, env) body) (fun x => j (x, env))
  | type t => exact ⟨fun x => t x = true, fun _ => Iff.rfl⟩
  | value t =>
    refine ⟨fun x => x.2 = t.symbolic env ∧ x.1.Conforms (t.symbolic env), fun k => ?_⟩
    exact ⟨fun h ⟨v, _⟩ ⟨eq, hv⟩ => by dsimp at eq; rw [eq]; exact h v hv, fun h v hv => h (v, _) ⟨rfl, hv⟩⟩
  | op o =>
    rw [show (MatchProg.op o).Models env = fun k => (MatchProg.op o).Models env k from rfl]
    simp only [MatchProg.Models]
    apply Universal.bind (rootModels o env)
    intro p
    apply Universal.bind (outputs env o.resultTypes)
    intro vs
    refine ⟨fun x => x = (((), p), vs) ∧
      CTree.CanInterpretTo o.code p (o.resultTypes.map (·.symbolic env)).toArray
        (o.operands.map (fun x => (x.symbolic env).1)).toArray (.ok (resultValues o.resultTypes.length vs)),
      fun k => ?_⟩
    simp
  | @guard _ _ s xs test =>
    exact ⟨fun _ => test (s.shape.values (xs.symbolic env)) = true,
      fun k => ⟨fun h _ => h, fun h => h ()⟩⟩
  | @inspect _ _ s _ _ =>
    refine ⟨fun x => ∃ v, x = s.shape.unpack v, fun k => ?_⟩
    exact ⟨fun h _ ⟨v, eq⟩ => eq.symm ▸ h v, fun h v => h _ ⟨v, rfl⟩⟩

/-- Evidence that a particular output is possible. Exposing the evidence
lets the proof preparer permute independent binders in one step. -/
@[expose] def Holds (q : MatchProg g Γ α) (env : Γ.V) (x : α.V) :=
  ∀ k, q.Models env k → k x

theorem holds_models (env : Γ.V) (q : MatchProg g Γ α) (k : α.V → Prop) :
    q.Models env k ↔ ∀ x, Holds q env x → k x := by
  obtain ⟨r, hr⟩ := matchModels q env
  exact ⟨fun h x hx => hx k h, fun h => (hr k).mpr fun x hx =>
    h x fun f hf => (hr f).mp hf x hx⟩

@[expose] def Started (m : Matcher ι α β) (args : ι.V) (x : (Shape.pair α m.locals).V) :=
  Holds m.graph args x

@[expose] def Checked (m : Matcher ι α β) (w : m.locals.V) (y : β.V) :=
  Holds m.checks w y

theorem start_models (m : Matcher ι α β) (env : Γ.V) (r : Ref Γ ι)
    (k : (Shape.pair α m.locals).V → Prop) :
    (m.start r).Models env k ↔ ∀ x, m.Started (r.symbolic env) x → k x := by
  unfold start
  exact holds_models (r.symbolic env) m.graph k

theorem finish_models (m : Matcher ι α β) (env : Γ.V) (r : Ref Γ m.locals) (k : β.V → Prop) :
    (m.finish r).Models env k ↔ ∀ y, m.Checked (r.symbolic env) y → k y := by
  unfold finish
  exact holds_models _ m.checks k

/-- A structural helper encountered between a matcher and its checks. -/
@[expose] def Structural (q : MatchProg g Γ α) (env : Γ.V) (k : α.V → Prop) :=
  ∀ x, Holds q env x → k x

@[puddle_match ↓] theorem structural_models (env : Γ.V) (q : MatchProg g Γ α) (k : α.V → Prop) :
    Structural q env k ↔ q.Models env k :=
  (holds_models env q k).symm

/-- The permuted specification, with only public results passed to the caller. -/
@[expose] def Together (m : Matcher ι α β) (args : ι.V) (k : α.V → β.V → Prop) :=
  ∀ x, m.Started args x → ∀ y, m.Checked x.2 y → k x.1 y

theorem together_models (m : Matcher ι α β) (args : ι.V) (k : α.V → β.V → Prop) :
    m.Together args k ↔ m.ModelsWith args k := by
  simp only [Together, Started, Checked, ModelsWith, holds_models]

/-- A possible symbolic result of a matcher on the supplied arguments. The graph and
deferred checks must agree on the *same* private bindings. An inspection is modeled
by the symbolic semantics, which may admit more results than concrete execution. -/
@[expose] def AcceptedWith (m : Matcher ι α β) (a : α.V) (b : β.V) (args : ι.V := by exact ()) : Prop :=
  ∃ w, m.Started args (a, w) ∧ m.Checked w b

/-- A possible public result when the checks produce no metadata. -/
@[expose] def Accepted (m : Matcher ι α) (a : α.V) (args : ι.V := by exact ()) : Prop :=
  m.AcceptedWith a () args

/-- Use the relation at a call site and the continuation when composing
programs or proving a fact about all of a matcher's outputs. -/
@[puddle_match ↓] theorem modelsWith_iff (m : Matcher ι α β) (args : ι.V) (k : α.V → β.V → Prop) :
    m.ModelsWith args k ↔ ∀ a b, m.AcceptedWith a b args → k a b := by
  rw [← together_models]
  exact ⟨fun h a b ⟨w, hw, hb⟩ => h (a, w) hw b hb,
    fun h x hx y hy => h x.1 y ⟨x.2, hx, hy⟩⟩

@[puddle_match ↓] theorem models_iff (m : Matcher ι α) (args : ι.V) (k : α.V → Prop) :
    m.Models args k ↔ ∀ a, m.Accepted a args → k a := by
  rw [Models, modelsWith_iff]
  exact ⟨fun h a ha => h a () ha, fun h a b hb => by cases b; exact h a hb⟩

-- Rewrite the regrouped goal directly, without constructing intermediate
-- continuation proofs for each helper invocation.
@[puddle_match ↓] theorem together_acceptedWith (m : Matcher ι α β) (args : ι.V)
    (k : α.V → β.V → Prop) :
    m.Together args k ↔ ∀ a b, m.AcceptedWith a b args → k a b :=
  (together_models m args k).trans (modelsWith_iff m args k)

@[puddle_match ↓ high] theorem together_accepted (m : Matcher ι α) (args : ι.V)
    (k : α.V → Shape.unit.V → Prop) :
    m.Together args k ↔ ∀ a, m.Accepted a args → k a () :=
  (together_models m args k).trans ((unit_models m args k).trans (models_iff m args _))

/-- To characterize a relation exactly it suffices to characterize every
continuation. The proof preparer uses this only for an explicit iff lemma. -/
theorem accepted_iff_of_models (m : Matcher ι α) (args : ι.V) (p : α.V → Prop) (a : α.V)
    (h : ∀ k, m.Models args k ↔ ∀ x, p x → k x) : m.Accepted a args ↔ p a := by
  simp only [models_iff] at h
  exact ⟨(h p).mpr (fun _ => id) a, (h (m.Accepted · args)).mp (fun _ => id) a⟩

theorem acceptedWith_iff_of_models (m : Matcher ι α β) (args : ι.V) (p : α.V → β.V → Prop)
    (a : α.V) (b : β.V) (h : ∀ k, m.ModelsWith args k ↔ ∀ x y, p x y → k x y) :
    m.AcceptedWith a b args ↔ p a b := by
  simp only [modelsWith_iff] at h
  exact ⟨(h p).mpr (fun _ _ => id) a b, (h (m.AcceptedWith · · args)).mp (fun _ _ => id) a b⟩

/-- A placeholder only used to abstract a private, unused input from a
continuation. The kernel checks definitional independence. -/
@[expose] def placeholder : (s : Shape) → s.V
  | .unit | .op => ()
  | .type | .prop _ | .value => default
  | .pair a b => (placeholder a, placeholder b)

end Matcher

/-- Structural-only helpers read an explicit input environment. For
helpers with deferred checks, use `Matcher.Accepted` or `Matcher.AcceptedWith`. -/
@[expose] def MatchProg.Accepted (q : MatchProg g Γ α) (env : Γ.V) (x : α.V) :=
  Matcher.Holds q env x

-- Try the equations for primitive steps and any specialized lemmas first.
@[puddle_match low] theorem MatchProg.models_iff (q : MatchProg g Γ α) (env : Γ.V) (k : α.V → Prop) :
    q.Models env k ↔ ∀ x, q.Accepted env x → k x :=
  Matcher.holds_models env q k

theorem MatchProg.accepted_iff_of_models (q : MatchProg g Γ α) (env : Γ.V) (p : α.V → Prop) (a : α.V)
    (h : ∀ k, q.Models env k ↔ ∀ x, p x → k x) : q.Accepted env a ↔ p a := by
  simp only [models_iff] at h
  exact ⟨(h p).mpr (fun _ => id) a, (h (q.Accepted env)).mp (fun _ => id) a⟩

end
end Veir.Puddle.Scoped
