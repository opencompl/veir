module

public section

/-- Retain a successful `Except` equation as erased evidence, preserving every error. -/
@[expose, inline]
def Except.withSuccessProof (result : Except ε α) :
    Except ε {value : α // result = .ok value} :=
  match result with
  | .error err => .error err
  | .ok value => .ok ⟨value, rfl⟩

@[simp]
theorem Except.bind_withSuccessProof (result : Except ε α) (f : α → Except ε β) :
    (result.withSuccessProof >>= fun value => f value.val) = (result >>= f) := by
  cases result <;> rfl

/-- Recover the successful check from a bind that retains its erased success equation. -/
theorem Except.punit_ok_of_bind_withSuccessProof_ok {result : Except ε PUnit}
    {f : {value // result = .ok value} → Except ε α}
    (h : result.withSuccessProof >>= f = .ok output) : result = .ok () := by
  cases result with
  | error err => simp [Except.withSuccessProof, bind, Except.bind] at h
  | ok value => cases value; rfl

/-- Like `let pat := expr | fallback` in a `do` block, retaining the match equation. -/
macro "rlet" pat:term ":=" expr:term " | " fallback:doSeq rest:doSeq : doElem =>
  `(doElem| match _ : $expr with
    | $pat => $rest
    | _ => $fallback)

/-- Bind an optional result in a `do` block while retaining its equation for proofs. -/
macro "rlet!" pat:term "←" expr:term rest:doSeq : doElem =>
  `(doElem| match _ : $expr with
    | none => none
    | some $pat => $rest)

macro:50 "rlet" pat:term ":=" expr:term rest:term : term =>
  `(match _ : $expr:term with
      | $pat => $rest)

macro:50 "rlet" pat:term "←" expr:term  rest:term : term =>
  `(match _ : $expr:term with
      | none => none
      | some $pat => $rest)

macro:50 "rlet" h:ident ":" pat:term "←" expr:term  rest:term : term =>
  `(match $h:ident : $expr:term with
      | none => none
      | some $pat => $rest)

-- TODO: remove this
macro:50 "rlet" pat:term "←" expr:term "in" rest:term : term =>
  `(match _ : $expr:term with
      | none => none
      | some $pat => $rest)

def Option.maybe (p : α → β → Prop) (x : Option α) (y : β) : Prop :=
  ∀ z, x = some z → p z y

theorem Option.maybe_def (p : α → β → Prop) (x : Option α) (y : β) :
    x.maybe p y ↔ ∀ z, x = some z → p z y := by
  simp [Option.maybe]

@[simp, grind =] theorem Option.maybe_some : (some x).maybe p y ↔ p x y := by grind [maybe]
@[simp, grind .] theorem Option.maybe_none : none.maybe p y := by grind [maybe]

def Option.maybe₁ (p : α → Prop) (x : Option α)  : Prop :=
  ∀ z, x = some z → p z

theorem Option.maybe₁_def (p : α → Prop) (x : Option α) :
    x.maybe₁ p ↔ ∀ z, x = some z → p z := by
  simp [Option.maybe₁]

@[simp, grind =] theorem Option.maybe₁_some : (some x).maybe₁ p ↔ p x := by grind [maybe₁]
@[simp, grind .] theorem Option.maybe₁_none : none.maybe₁ p := by grind [maybe₁]
