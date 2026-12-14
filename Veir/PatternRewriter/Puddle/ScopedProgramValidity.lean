module

public import Veir.PatternRewriter.Puddle.ScopedProgram
public import Veir.PatternRewriter.Puddle.ScopedCreation
import all Veir.PatternRewriter.Puddle.ScopedCreation
import all Veir.PatternRewriter.Puddle.ScopedLowering
import all Veir.PatternRewriter.Puddle.CTreeValidity
import all Veir.PatternRewriter.Puddle.Validity

/-! # Symbolic semantics and correctness of scoped programs

The continuations in `Match.Models` and `Build.run` see typed symbolic values.
The lowering proof relates these to the backend's numeric handles one instruction
at a time. No well-formedness hypothesis about an enclosing program is needed.

Use `Rule.valid` to prove a closed pattern valid. The static checks are reduced
by the kernel. In a Lean `module`, use `import all` for `Veir.GlobalOpInfo` and
Puddle's `Definitions`, `Validity` and `ScopedProgram` to make those computations
transparent. Only the symbolic proof needs the handwritten helper lemmas.
For larger rules, register matcher lemmas with `@[puddle_match]` and start with
`simp only [puddle_match, myRule]`. Introduce the matched variables and guards
before `simp [puddle]` interprets the source and replacement. See
`UnitTest.ScopedPuddleProgram.foldAdd_valid` for an example. -/

namespace Veir.Puddle.Scoped.Program

public section

@[expose, puddle]
def allResults (env : Γ.V) : (ts : List (Ref Γ .type)) → ((many ts.length).V → Prop) → Prop
  | [], k => k ()
  | t :: ts, k => ∀ x : RuntimeValue, allResults env ts fun xs => k ((x, t.eval env), xs)

@[expose, puddle]
def readResults (env : Γ.V) (vs : Array RuntimeValue) :
    (ts : List (Ref Γ .type)) → Nat → (many ts.length).V
  | [], _ => ()
  | t :: ts, i => ((vs[i]!, t.eval env), readResults env vs ts (i+1))

@[expose, puddle]
def resultValues (n : Nat) (xs : (many n).V) : Array RuntimeValue :=
  ((flatten n xs).map Prod.fst).toArray

@[expose, puddle]
def Operation.Models (o : Operation Γ) (env : Γ.V) (k : propertiesOf o.code → Prop) : Prop :=
  ∀ p, o.test p = true →
    IsFromVerifiedOp o.code (o.inputs.map (fun x => (x.eval env).2)).toArray
      (o.types.map (·.eval env)).toArray p → k p

@[expose, puddle]
def Operation.tree (o : Operation Γ) (env : Γ.V) (p : propertiesOf o.code) (mem : MemoryState) :=
  Veir.CTree.interpretOp' o.code p (o.types.map (·.eval env)).toArray
    (o.inputs.map (fun x => (x.eval env).1)).toArray #[] mem

@[expose, puddle]
def Match.Models (env : Γ.V) : Match g Γ α → (α.V → Prop) → Prop
  | .type test, k => ∀ t, test t = true → k t
  | .value ty, k => ∀ x : RuntimeValue, x.Conforms (ty.eval env) → k (x, ty.eval env)
  | .op o, k => o.Models env fun p =>
    allResults env o.types fun vs =>
      CTree.CanInterpretTo o.code p (o.types.map (·.eval env)).toArray
        (o.inputs.map (fun x => (x.eval env).1)).toArray (.ok (resultValues o.types.length vs)) →
        k (((), p), vs)
  | .guard (s := s) xs test, k => test (Meta.values s.shape (xs.eval env)) = true → k ()
  | .inspect (s := s) _ _, k => ∀ v, k (Meta.unpack s.shape v)
  | .scope input body, k => body.Models (input.eval env) k
  | .ret ref, k => k (ref.eval env)
  | .bind first body, k => first.Models env fun x => body.Models (x, env) k

/-- Expose a symbolic typed attribute directly to the proof. -/
@[puddle] theorem Match.attr_models {Γ : Slot} (env : Γ.V) (A : Type) [IsTypeAttr A]
    (test : A → Bool) (k : TypeAttr → Prop) :
    (Match.attr A test).Models env k ↔ ∀ t, test t = true → k (TypeAttr.of A t) := by
  simp [Match.attr, Match.Models, IsTypeAttr.cast?_eq_some_iff, Option.map_eq_some_iff,
    Option.getD_eq_iff, TypeAttr.forall_of_eq_imp_iff]

@[expose, puddle]
def Build.run (env : Γ.V) (mem : MemoryState) : Build Γ α → (α.V → MemoryState → IR.Create.Tree) →
    IR.Create.Tree
  | .type t, k => k t mem
  | .prop _ p, k => k p mem
  | .native (s := s) (t := t) xs f, k =>
    match f (Meta.values s.shape (xs.eval env)) with
    | none => fail
    | some x => k (Meta.unpack t.shape x) mem
  | .op c xs ts p, k =>
    _root_.CTree.bind (Veir.CTree.interpretOp' c (p.eval env) (ts.map (·.eval env)).toArray
      (xs.map (fun x => (x.eval env).1)).toArray #[] mem) fun r =>
      k (readResults env r.1 ts 0) r.2.1
  | .ret ref, k => k (ref.eval env) mem
  | .bind first body, k => first.run env mem fun y m => body.run (y, env) m k

@[expose]
def Rule.Preserves (r : Rule Γ Δ) : Prop :=
  r.graph.Models () fun x => r.root.Models x fun p =>
    r.checks.Models (((), p), x) fun y =>
      ∀ mem, _root_.CTree.Sim (fun target source => OperationResult.isRefinedBy source target)
        (r.create.run y mem fun z m => pure (resultValues r.root.types.length z, m, none))
        (r.root.tree x p mem)

-- Resolve both sides to CTree operations before interpreting any opcode.
-- Expose each binding before traversing its continuation so simp does not
-- revisit the rest of the rule once per outer helper or operation.
attribute [puddle_match ↓] Rule.Preserves Match.Models Match.attr_models Operation.Models allResults
  Build.run Operation.tree readResults resultValues flatten List.map
attribute [puddle_match] Match.letIn Build.letIn Ref.lift Ref.eval List.length_cons List.length_nil

end

namespace Proof
open IR.Lowering (Ext Assign RootId models_append structural)

variable {a b : Assign} {n m : Nat} {Γ α : Slot}

def Bound (a : Assign) (n : Nat) : (s : Slot) → s.H → s.V → Prop
  | .unit, _, _ => True
  | .op, _, _ => True
  | .type, h, t => h.id < n ∧ a h.id = some (.type t)
  | .value, h, x => h.id < n ∧ a h.id = some (.value x.1 x.2)
  | .prop c, h, p => h.id < n ∧ a h.id = some (.property c p)
  | .pair l r, h, v => Bound a n l h.1 v.1 ∧ Bound a n r h.2 v.2

variable {hs : Γ.H} {vs : Γ.V}

theorem Bound.extend (h : Bound a n Γ hs vs) (e : Ext a n b m) : Bound b m Γ hs vs := by
  induction Γ with
  | unit | op => trivial
  | value | type | prop => exact ⟨Nat.lt_of_lt_of_le h.1 e.le, (e.eq _ h.1).trans h.2⟩
  | pair _ _ i j => exact ⟨i h.1, j h.2⟩

theorem Bound.eval (h : Bound a n Γ hs vs) (r : Ref Γ α) :
    Bound a n α (r.eval hs) (r.eval vs) := by
  induction r with
  | input => exact h
  | unit => trivial
  | here => exact h.1
  | weaken _ ih => exact ih h.2
  | pair _ _ i j => exact ⟨i h, j h⟩
  | fst _ ih => exact (ih h).1
  | snd _ ih => exact (ih h).2

theorem Bound.types (h : Bound a n Γ hs vs) (ts : List (Ref Γ .type)) :
    a.getTypes (ts.map (·.eval hs)) = some (ts.map (·.eval vs)) := by
  unfold SemanticAssignment.getTypes
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht : a.getType (t.eval hs) = some (t.eval vs) := by
      simp [SemanticAssignment.getType, (h.eval t).2]
    simp only [List.map_cons, List.mapM_cons, ht, ih]
    rfl

theorem Bound.inputs (h : Bound a n Γ hs vs) (xs : List (Ref Γ .value)) :
    a.getValues (xs.map (·.eval hs)) = some (xs.map (fun x => (x.eval vs).1)) ∧
    a.getValueTypes (xs.map (·.eval hs)) = some (xs.map (fun x => (x.eval vs).2)) := by
  unfold SemanticAssignment.getValues SemanticAssignment.getValueTypes
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have hx : a.getValue (x.eval hs) = some (x.eval vs).1 := by
      simp [SemanticAssignment.getValue, (h.eval x).2]
    have ht : a.getValueType (x.eval hs) = some (x.eval vs).2 := by
      simp [SemanticAssignment.getValueType, (h.eval x).2]
    simp only [List.map_cons, List.mapM_cons, hx, ht, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem Bound.prop {c : OpCode} {x : Handle OpCode (.prop c)} {v : propertiesOf c}
    (h : Bound a n (.prop c) x v) : a.getProperty x = some v := by
  simp [SemanticAssignment.getProperty, h.2]

theorem Bound.meta (s : Meta.Shape H) {x : (Meta.slot s).H} {v : (Meta.slot s).V}
    (h : Bound a n (Meta.slot s) x v) :
    s.resolveSemantic a (Meta.handles s x) = some (Meta.values s v) := by
  induction s with
  | unit => rfl
  | atom atom =>
    cases atom with
    | type => exact show a.getType x = some v by simp [SemanticAssignment.getType, h.2]
    | property => exact h.prop
  | cons atom tail ih =>
    cases atom with
    | type =>
      have e : a.getType x.1 = some v.1 := by simp [SemanticAssignment.getType, h.1.2]
      simp [MetadataTuple.Shape.resolveSemantic, MetadataTuple.Atom.resolveSemantic,
        Meta.handles, Meta.values, e, ih h.2]
    | property =>
      simp [MetadataTuple.Shape.resolveSemantic, MetadataTuple.Atom.resolveSemantic,
        Meta.handles, Meta.values, h.1.prop, ih h.2]

theorem step (x : SemanticBinding) : Ext a n (a.bind n x) (n+1) :=
  ⟨by omega, fun i hi => by simp [SemanticAssignment.bind, Nat.ne_of_lt hi]⟩

theorem alloc (s : Meta.Shape H) (n : Nat) (a : Assign) (v : s.Values) :
    let y := Meta.alloc s n
    let b := s.bindSemantic a (Meta.handles s y.1) v
    Ext a n b y.2 ∧ Bound b y.2 (Meta.slot s) y.1 (Meta.unpack s v) := by
  induction s generalizing n a with
  | unit => exact ⟨Ext.refl, trivial⟩
  | atom atom =>
    cases atom <;> exact ⟨step _, Nat.lt_succ_self _, SemanticAssignment.bind_same_eq ..⟩
  | cons atom tail ih =>
    cases atom with
    | type =>
      obtain ⟨e, h⟩ := ih (n+1) (a.bindType ⟨n⟩ v.1) v.2
      have ht : Bound (a.bindType ⟨n⟩ v.1) (n+1) .type ⟨n⟩ v.1 :=
        ⟨Nat.lt_succ_self _, SemanticAssignment.bind_same_eq ..⟩
      exact ⟨(step _).trans e, ht.extend e, h⟩
    | property c =>
      obtain ⟨e, h⟩ := ih (n+1) (a.bindProperty (opCode := c) ⟨n⟩ v.1) v.2
      have hp : Bound (a.bindProperty ⟨n⟩ v.1) (n+1) (.prop c) ⟨n⟩ v.1 :=
        ⟨Nat.lt_succ_self _, SemanticAssignment.bind_same_eq ..⟩
      exact ⟨(step _).trans e, hp.extend e, h⟩

theorem forall_results (env : Γ.V) (ts : List (Ref Γ .type)) (n : Nat) (a : Assign)
    (k : List RuntimeValue → Assign → Prop) (K : (many ts.length).V → Prop)
    (h : ∀ xs b, Ext a n b (n+ts.length) → Bound b (n+ts.length) (many ts.length)
      (fresh n ts.length) xs → (k ((flatten ts.length xs).map Prod.fst) b ↔ K xs)) :
    a.ForallValues (flatten ts.length (fresh n ts.length)) (ts.map (·.eval env)) k ↔
      allResults env ts K := by
  induction ts generalizing a n k with
  | nil => exact h () _ Ext.refl trivial
  | cons t ts ih =>
    simp only [List.length_cons, List.map_cons, fresh, flatten, SemanticAssignment.ForallValues,
      allResults]
    refine forall_congr' fun v => ih _ _ _ _ ?_
    intro xs b e hb
    have hv : Bound (a.bindValue ⟨n⟩ v (t.eval env)) (n+1) .value ⟨n⟩ (v, t.eval env) :=
      ⟨Nat.lt_succ_self _, SemanticAssignment.bind_same_eq ..⟩
    rw [show n+1+ts.length = n+(t::ts).length by simp; omega] at e hb
    exact h ((v, t.eval env), xs) _ ((step _).trans e) ⟨hv.extend e, hb⟩

theorem bind_results (env : Γ.V) (ts : List (Ref Γ .type)) (n i : Nat) (a : Assign)
    (vs : Array RuntimeValue) :
    ∃ b, SemanticAssignment.bindValues vs a (flatten ts.length (fresh n ts.length))
      (ts.map (·.eval env)) i = some b ∧ Ext a n b (n+ts.length) ∧
      Bound b (n+ts.length) (many ts.length) (fresh n ts.length) (readResults env vs ts i) := by
  induction ts generalizing n i a with
  | nil => exact ⟨a, rfl, Ext.refl, trivial⟩
  | cons t ts ih =>
    obtain ⟨b, eq, e, hb⟩ := ih (n+1) (i+1) (a.bindValue ⟨n⟩ vs[i]! (t.eval env))
    have hv : Bound (a.bindValue ⟨n⟩ vs[i]! (t.eval env)) (n+1) .value ⟨n⟩ (vs[i]!, t.eval env) :=
      ⟨Nat.lt_succ_self _, SemanticAssignment.bind_same_eq ..⟩
    rw [show n+1+ts.length = n+(t::ts).length by simp; omega] at e hb
    exact ⟨b, eq, (step _).trans e, hv.extend e, hb⟩

theorem get_results (l : Nat) {hs : (many l).H} {vs : (many l).V}
    (h : Bound a n (many l) hs vs) :
    a.getValues (flatten l hs) = some ((flatten l vs).map Prod.fst) := by
  unfold SemanticAssignment.getValues
  induction l with
  | zero => rfl
  | succ l ih =>
    have e : a.getValue hs.1 = some vs.1.1 := by simp [SemanticAssignment.getValue, h.1.2]
    simp only [flatten, List.map_cons, List.mapM_cons, e, ih h.2]
    rfl

theorem create (c : Build Γ α) (hs : Γ.H) (n : Nat) (a : Assign) (vs : Γ.V)
    (ha : Bound a n Γ hs vs) (mem : MemoryState) (K : Assign → MemoryState → IR.Create.Tree)
    (k : α.V → MemoryState → IR.Create.Tree) :
    let z := c.lower hs n
    (∀ b x m, Ext a n b z.next → Bound b z.next α z.out x → K b m = k x m) →
      CTree.CreateProg.semanticsDecls z.decls a mem K = c.run vs mem k := by
  induction c generalizing n a mem K with
  | ret ref => exact fun h => h _ _ _ Ext.refl (ha.eval ref)
  | type | prop => exact fun h => h _ _ _ (step _) ⟨Nat.lt_succ_self _, SemanticAssignment.bind_same_eq ..⟩
  | bind first body ih₁ ih₂ =>
    simp only [Build.lower, Build.run, IR.Create.append]
    intro h
    apply ih₁ hs n a vs ha
    intro b y m ab hy
    apply ih₂ _ _ b (y, vs) ⟨hy, ha.extend ab⟩
    exact fun d z m bd => h d z m (ab.trans bd)
  | @native _ _ _ s t xs f =>
    dsimp only [Build.lower]
    intro h
    simp only [Build.run, CTree.CreateProg.semanticsDecls, CTree.CreateDecl.semantics,
      MetadataTuple.resolveSemantic, Bound.meta s.shape (ha.eval xs), Option.bind_eq_bind, Option.bind]
    cases f (Meta.values s.shape (xs.eval vs)) with
    | none => rfl
    | some y =>
      obtain ⟨e, hb⟩ := alloc t.shape n a y
      exact h _ _ _ e hb
  | op c xs ts p =>
    dsimp only [Build.lower]
    intro h
    simp only [Build.run, CTree.CreateProg.semanticsDecls, CTree.CreateDecl.semantics,
      (ha.inputs xs).1, ha.types ts, (ha.eval p).prop]
    apply congrArg (fun f => _root_.CTree.bind
      (Veir.CTree.interpretOp' c (p.eval vs) (ts.map (·.eval vs)).toArray
        (xs.map (fun x => (x.eval vs).1)).toArray #[] mem) f)
    funext result
    obtain ⟨b, eq, e, hb⟩ := bind_results vs ts (n+1) 0 a result.1
    rw [eq]
    exact h _ _ _ ((Ext.refl.pad (Nat.le_succ n)).trans e) hb

theorem afterProp {c : OpCode} (p : propertiesOf c) (l i : Nat) (hi : n < i) {xs : (many l).V}
    (h : Bound a m (many l) (fresh i l) xs) :
    Bound (a.bindProperty ⟨n⟩ p) m (many l) (fresh i l) xs := by
  induction l generalizing i with
  | zero => trivial
  | succ l ih =>
    refine ⟨⟨h.1.1, ?_⟩, ih (i+1) (by omega) h.2⟩
    change (a.bindProperty ⟨n⟩ p) i = _
    simp only [SemanticAssignment.bindProperty, SemanticAssignment.bind_of_ne_eq _ _ _ _
      (Nat.ne_of_gt hi)]
    exact h.1.2

theorem next_le (q : Match g Γ α) (hs : Γ.H) (n : Nat) : g = false → n ≤ (q.lower hs n).next := by
  induction q generalizing n with
  | scope input _ ih => exact ih (input.eval hs) n
  | bind _ _ ih₁ ih₂ => exact fun e => Nat.le_trans (ih₁ _ _ e) (ih₂ _ _ e)
  | _ => simp [Match.lower] <;> omega

theorem matches_rule (q : Match g Γ α) (hs : Γ.H) (n : Nat) (a : Assign) (vs : Γ.V)
    (ha : Bound a n Γ hs vs) (r : RootId) (K : Assign → Prop) (k : α.V → Prop) :
    let z := q.lower hs n
    (g = false → z.next ≤ r.id) →
    (∀ b x, Ext a n b z.next → Bound b z.next α z.out x → (K b ↔ k x)) →
      (CTree.MatchProg.ModelsDecls r z.decls a K ↔ q.Models vs k) := by
  induction q generalizing n a K with
  | scope input _ ih => exact ih _ n a _ (ha.eval input) K k
  | ret ref => exact fun _ h => h _ _ Ext.refl (ha.eval ref)
  | bind first body ih₁ ih₂ =>
    simp only [Match.lower, Match.Models, models_append]
    intro hr h
    apply ih₁ hs n a vs ha _ _ (fun g => Nat.le_trans (next_le body _ _ g) (hr g))
    intro b y ab hy
    apply ih₂ _ _ b (y, vs) ⟨hy, ha.extend ab⟩ _ _ hr
    exact fun d z bd => h d z (ab.trans bd)
  | type test =>
    intro _ _ h
    exact forall_congr' fun t => imp_congr_right fun _ =>
      h _ t (step _) ⟨Nat.lt_succ_self _, SemanticAssignment.bind_same_eq ..⟩
  | value ty =>
    have ht : a.getType (ty.eval hs) = some (ty.eval vs) := by
      simp [SemanticAssignment.getType, (ha.eval ty).2]
    simp only [Match.lower, Match.Models, CTree.MatchProg.ModelsDecls, CTree.MatchDecl.Models, ht]
    intro _ h
    exact forall_congr' fun x => imp_congr_right fun _ =>
      h _ (x, ty.eval vs) (step _) ⟨Nat.lt_succ_self _, SemanticAssignment.bind_same_eq ..⟩
  | @guard _ _ s xs test =>
    simp only [Match.lower, Match.Models, CTree.MatchProg.ModelsDecls, CTree.MatchDecl.Models,
      MetadataTuple.resolveSemantic, Bound.meta s.shape (ha.eval xs)]
    exact fun _ h => imp_congr_right fun _ => h _ () Ext.refl trivial
  | @inspect _ _ s source f =>
    intro _ _ h
    exact forall_congr' fun v => h _ _ (alloc s.shape n a v).1 (alloc s.shape n a v).2
  | op o =>
    dsimp only [Match.lower]
    intro hr h
    have ne : (⟨n⟩ : RootId) ≠ r := by
      have := hr rfl
      intro eq
      have e := congrArg Handle.id eq
      change n = r.id at e
      omega
    simp only [Operation.decl, Match.Models, Operation.Models, CTree.MatchProg.ModelsDecls,
      CTree.MatchDecl.Models, (ha.inputs o.inputs).1, (ha.inputs o.inputs).2,
      ha.types o.types, ite_eq_right ne]
    refine forall_congr' fun p => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    apply forall_results vs o.types (n+2) a
    intro xs b e hb
    refine imp_congr_right fun _ => h (b.bindProperty ⟨n+1⟩ p) (((), p), xs) ?_
      ⟨⟨trivial, by dsimp; omega, SemanticAssignment.bind_same_eq ..⟩,
        afterProp p _ _ (by omega) hb⟩
    refine ⟨by omega, fun i hi => ?_⟩
    simp [SemanticAssignment.bindProperty, SemanticAssignment.bind, show i ≠ n+1 by omega,
      e.eq i (by omega)]

theorem phase (q : Match g Γ α) (hs : Γ.H) (n : Nat) :
    ∀ d ∈ (q.lower hs n).decls, structural d = !g := by
  induction q generalizing n with
  | scope input _ ih => exact ih (input.eval hs) n
  | bind x y i j =>
    intro d hd
    exact (List.mem_append.mp hd).elim (i hs n d) (j _ _ d)
  | _ => simp [Match.lower, structural, Operation.decl]

theorem binding (r : Rule Γ Δ) :
    let x := r.graph.lower () 0
    let y := r.checks.lower ((⟨x.next⟩, ⟨x.next+1⟩), x.out) (x.next+2+r.root.types.length)
    r.lower.matcher.bindingDecls = x.decls ++ (r.root.decl x.out x.next :: y.decls) := by
  intro x y
  have hx : ∀ d ∈ x.decls.reverse, structural d = true :=
    fun d h => phase r.graph () 0 d (List.mem_reverse.mp h)
  have hy : ∀ d ∈ y.decls, structural d = false := phase r.checks _ _
  let l := r.root.decl x.out x.next :: (x.decls.reverse ++ y.decls)
  have part (f : MatchDecl OpCode → Bool) (hf : ∀ d, f d = structural d) :
      l.partition f = (r.root.decl x.out x.next :: x.decls.reverse, y.decls) := by
    rw [funext hf, List.partition_eq_filter_filter]
    have nx : x.decls.reverse.filter (Bool.not ∘ structural) = [] :=
      List.filter_eq_nil_iff.mpr (by intro d h; simp [Function.comp, hx d h])
    have ny : y.decls.filter (Bool.not ∘ structural) = y.decls :=
      List.filter_eq_self.mpr (by intro d h; simp [Function.comp, hy d h])
    have hr : structural (r.root.decl x.out x.next) = true := rfl
    have yy : y.decls.filter structural = [] := List.filter_eq_nil_iff.mpr (by simpa using hy)
    simp only [l, List.filter_cons, hr, List.filter_append, List.filter_eq_self.mpr hx,
      yy, Function.comp_apply, nx, ny]
    simp
  unfold MatchProg.bindingDecls
  dsimp only
  rw [show r.lower.matcher.decls = l from rfl]
  rw [part _ (by intro d; cases d <;> rfl)]
  simp

theorem root_semantics (r : Rule Γ Δ) (x : Γ.V) (p : propertiesOf r.root.code)
    (a : Assign) (mem : MemoryState) :
    let z := r.graph.lower () 0
    Bound a m Γ z.out x → Bound a m (.prop r.root.code) ⟨z.next+1⟩ p →
    CTree.MatchProg.rootSemantics r.lower.matcher a mem = some (r.root.tree x p mem) := by
  intro z h hp
  simp [CTree.MatchProg.rootSemantics, Rule.lower, Operation.decl, (h.inputs r.root.inputs).1,
    h.types r.root.types, hp.prop, Operation.tree, z]

end Proof

open Proof
open IR.Lowering (Ext models_append)

public section

theorem Rule.preserves_iff (r : Rule Γ Δ) :
    CTree.Pattern.PreservesSemantics r.lower ↔ r.Preserves := by
  let z := r.graph.lower () 0
  let start := z.next+2+r.root.types.length
  let info : r.root.info.H := (⟨z.next⟩, ⟨z.next+1⟩)
  let y := r.checks.lower (info, z.out) start
  simp only [CTree.Pattern.PreservesSemantics, CTree.MatchProg.Models, Proof.binding, models_append,
    Rule.Preserves]
  apply matches_rule r.graph () 0 SemanticAssignment.empty () trivial _ _ _ (fun _ => Nat.le_refl _)
  intro a x _ hx
  simp only [CTree.MatchProg.ModelsDecls, Operation.decl, CTree.MatchDecl.Models,
    (hx.inputs r.root.inputs).1, (hx.inputs r.root.inputs).2, hx.types r.root.types,
    Operation.Models, ite_eq_left (show (⟨(r.graph.lower () 0).next⟩ : Handle OpCode .op) = r.lower.matcher.rootHandle
      from rfl)]
  refine forall_congr' fun p => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  let b := a.bindProperty ⟨z.next+1⟩ p
  have ab : Ext a z.next b start :=
    ((Ext.refl.pad (Nat.le_succ z.next)).trans (step _)).pad (Nat.le_add_right _ _)
  have hp : Bound b start (.prop r.root.code) ⟨z.next+1⟩ p :=
    ⟨by dsimp [start]; omega, SemanticAssignment.bind_same_eq ..⟩
  apply matches_rule r.checks (info, z.out) start b (((), p), x) ⟨⟨trivial, hp⟩, hx.extend ab⟩
    _ _ _ (by simp)
  intro c v bc hv
  refine forall_congr' fun mem => ?_
  rw [root_semantics r x p c mem (hx.extend (ab.trans bc)) (hp.extend bc)]
  apply Iff.of_eq
  apply congrArg (fun target => _root_.CTree.Sim
    (fun target source => OperationResult.isRefinedBy source target) target (r.root.tree x p mem))
  unfold CTree.CreateProg.semantics
  apply Proof.create r.create y.out y.next c v hv
  intro d w m _ hw
  dsimp only [y, info, start, z] at hw
  simp only [Rule.lower, get_results r.root.types.length hw, resultValues]

theorem Rule.valid_iff (r : Rule Γ Δ) :
    CTree.Pattern.Valid r.lower ↔ IR.checkStatic r.lower = true ∧ r.Preserves := by
  rw [IR.checkStatic_iff, ← r.preserves_iff]
  have root : r.lower.matcher.ConstrainsRoot := by
    simp [MatchProg.ConstrainsRoot, Rule.lower, Operation.decl]
  exact ⟨fun h => ⟨⟨h.Supported, h.structurallyWellFormed⟩, h.refines⟩,
    fun ⟨⟨s, w⟩, h⟩ => ⟨s, root, w, h⟩⟩

theorem Rule.valid (r : Rule Γ Δ) (h : r.Preserves)
    (static : IR.checkStatic r.lower = true := by decide +kernel +revert) :
    CTree.Pattern.Valid r.lower := r.valid_iff.mpr ⟨static, h⟩

end
end Veir.Puddle.Scoped.Program
