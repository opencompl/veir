module

public import Veir.PatternRewriter.Puddle.Conversion.ScopedToFlat
public import Veir.PatternRewriter.Puddle.IR.Scoped.Symbolic
public import Veir.PatternRewriter.Puddle.CTreeValidity
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToFlat
import all Veir.PatternRewriter.Puddle.Builders
import all Veir.PatternRewriter.Puddle.CTreeValidity
import all Veir.PatternRewriter.Puddle.Validity

/-! # Symbolic semantics and correctness of scoped programs

The continuations in `MatchProg.Models` and `BuildProg.run` see typed symbolic values.
The lowering proof relates these to the backend's numeric handles one instruction
at a time. No well-formedness hypothesis about an enclosing program is needed.

Use `Pattern.valid` to prove a closed pattern valid. The static checks include
reachability from the root, which is stronger than the original Puddle handle
checks. The kernel discharges both checks together. In a Lean `module`, use
`import all` for `Veir.GlobalOpInfo` and
Puddle's `Definitions`, `Validity`, `IR.Scoped.Basic` and `Conversion.ScopedToFlat` to make
those computations transparent. Only the symbolic proof needs the handwritten helper lemmas.
For larger rules, register matcher lemmas with `@[puddle_match]` and start with
`simp only [puddle_match, myRule]`. Introduce the matched variables and guards
before `simp [puddle]` interprets the source and replacement. See
`ScopedProgramTest.foldAdd_valid` in `UnitTest.Puddle.IR.Scoped.Validity` for an example. -/

namespace Veir.Puddle.Scoped

public section

attribute [puddle] Ref.get Ref.weaken

@[expose, puddle]
def _root_.Veir.Puddle.MetadataTuple.Shape.values :
    (s : MetadataTuple.Shape OpCode H) → s.toScopedShape.V → s.Values
  | .unit, _ => ()
  | .atom .type, x => x
  | .atom (.property _), x => x
  | .cons .type t, x => (x.1, t.values x.2)
  | .cons (.property _) t, x => (x.1, t.values x.2)

@[expose, puddle]
def _root_.Veir.Puddle.MetadataTuple.Shape.unpack :
    (s : MetadataTuple.Shape OpCode H) → s.Values → s.toScopedShape.V
  | .unit, _ => ()
  | .atom .type, x => x
  | .atom (.property _), x => x
  | .cons .type t, x => (x.1, t.unpack x.2)
  | .cons (.property _) t, x => (x.1, t.unpack x.2)

/-- Track the handles discovered by the reverse walk from the root. A producer
must have at least one previously discovered result. In particular an inspector
cannot make a disconnected operation available to the rewrite. The bit set is
used only during static checking. -/
@[expose]
def anchored : Nat → List (MatchDecl OpCode) → Bool
  | _, [] => true
  | known, .type _ t :: ds => known.testBit t.id && anchored known ds
  | known, .value t x :: ds =>
    known.testBit x.id && anchored (known ||| (1 <<< t.id)) ds
  | known, .operation _ xs ts _ _ _ ys _ :: ds =>
    ys.toList.any (fun y => known.testBit y.id) &&
      anchored (ts.toList.foldl (fun k t => k ||| (1 <<< t.id))
        (xs.toList.foldl (fun k x => k ||| (1 <<< x.id)) known)) ds
  | _, _ => false

@[expose]
def connected (graph : MatchProg .structural .unit Γ) (root : OperationPattern Γ) : Bool :=
  let x := graph.lower () 0
  let known := root.operands.foldl (fun k v => k ||| (1 <<< (v.eval x.out).id)) 0
  let known := root.resultTypes.foldl (fun k t => k ||| (1 <<< (t.eval x.out).id)) known
  anchored known x.decls.reverse

/-- Every structural binding can be discovered by walking back from the root. -/
def Pattern.Connected (r : Pattern Γ Δ) : Prop := connected r.graph r.root = true

/-- Scoped rules additionally require reachability, which the reference
checker does not establish from uniqueness and availability of handles. -/
def Pattern.Valid (r : Pattern Γ Δ) : Prop := r.Connected ∧ CTree.Pattern.Valid r.lower

abbrev CreationTree := FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction)

/-- Retain the existing backend's opcode and handle checks. For closed patterns
the kernel can discharge both without a list of helper definitions. -/
@[expose]
def checkLowered (rule : Puddle.Pattern OpCode) : Bool :=
  rule.matcher.decls.all (fun
    | .operation code .. => !HasOpInfo.isTerminator code
    | _ => true) &&
  rule.creation.decls.all (fun
    | .operation code .. => !HasOpInfo.isTerminator code
    | _ => true) &&
  rule.checkStructure.isSome

theorem checkLowered_iff (rule : Puddle.Pattern OpCode) :
    checkLowered rule = true ↔ CTree.Pattern.Supported rule ∧ rule.StructurallyWellFormed := by
  simp only [checkLowered, Bool.and_eq_true, List.all_eq_true, CTree.Pattern.Supported,
    Puddle.Pattern.StructurallyWellFormed]
  apply and_congr_left
  intro _
  apply and_congr <;> apply forall_congr' <;> intro d <;> cases d <;> simp

/-- Check reachability together with the reference conditions so the kernel
can share reductions of the lowered graph. -/
@[expose]
def Pattern.checkStatic (r : Pattern Γ Δ) : Bool :=
  connected r.graph r.root && checkLowered r.lower

@[expose, puddle]
def allResults (env : Γ.V) : (ts : List (Ref Γ .type)) → ((many ts.length).V → Prop) → Prop
  | [], k => k ()
  | t :: ts, k => ∀ x : RuntimeValue, allResults env ts fun xs => k ((x, t.symbolic env), xs)

@[expose, puddle]
def readResults (env : Γ.V) (vs : Array RuntimeValue) :
    (ts : List (Ref Γ .type)) → Nat → (many ts.length).V
  | [], _ => ()
  | t :: ts, i => ((vs[i]!, t.symbolic env), readResults env vs ts (i+1))

@[expose, puddle]
def resultValues (n : Nat) (xs : (many n).V) : Array RuntimeValue :=
  ((symbolicValues n xs).map Prod.fst).toArray

@[expose, puddle]
def OperationPattern.Models (o : OperationPattern Γ) (env : Γ.V) (k : propertiesOf o.code → Prop) : Prop :=
  ∀ p, o.propPred p = true →
    IsFromVerifiedOp o.code (o.operands.map (fun x => (x.symbolic env).2)).toArray
      (o.resultTypes.map (·.symbolic env)).toArray p → k p

@[expose, puddle]
def OperationPattern.tree (o : OperationPattern Γ) (env : Γ.V) (p : propertiesOf o.code) (mem : MemoryState) :=
  Veir.CTree.interpretOp' o.code p (o.resultTypes.map (·.symbolic env)).toArray
    (o.operands.map (fun x => (x.symbolic env).1)).toArray #[] mem

@[expose, puddle]
def MatchProg.Models (env : Γ.V) : MatchProg g Γ α → (α.V → Prop) → Prop
  | .type test, k => ∀ t, test t = true → k t
  | .value ty, k => ∀ x : RuntimeValue, x.Conforms (ty.symbolic env) → k (x, ty.symbolic env)
  | .op o, k => o.Models env fun p =>
    allResults env o.resultTypes fun vs =>
      CTree.CanInterpretTo o.code p (o.resultTypes.map (·.symbolic env)).toArray
        (o.operands.map (fun x => (x.symbolic env).1)).toArray (.ok (resultValues o.resultTypes.length vs)) →
        k (((), p), vs)
  | .guard (s := s) xs test, k => test (s.shape.values (xs.symbolic env)) = true → k ()
  | .inspect (s := s) _ _, k => ∀ v, k (s.shape.unpack v)
  | .scope args body, k => body.Models (args.symbolic env) k
  | .ret ref, k => k (ref.symbolic env)
  | .bind first body, k => first.Models env fun x => body.Models (x, env) k

/-- Expose a symbolic typed attribute directly to the proof. -/
@[puddle] theorem MatchProg.typeOf_models {Γ : Shape} (env : Γ.V) (A : Type) [IsTypeAttr A]
    (test : A → Bool) (k : TypeAttr → Prop) :
    (MatchProg.typeOf A test).Models env k ↔ ∀ t, test t = true → k (TypeAttr.of A t) := by
  simp [MatchProg.typeOf, MatchProg.Models, IsTypeAttr.cast?_eq_some_iff, Option.map_eq_some_iff,
    Option.getD_eq_iff, TypeAttr.forall_of_eq_imp_iff]

@[expose, puddle]
def BuildProg.run (env : Γ.V) (mem : MemoryState) : BuildProg Γ α → (α.V → MemoryState → CreationTree) →
    CreationTree
  | .type t, k => k t mem
  | .prop _ p, k => k p mem
  | .native (s := s) (t := t) xs f, k =>
    match f (s.shape.values (xs.symbolic env)) with
    | none => fail
    | some x => k (t.shape.unpack x) mem
  | .op c xs ts p, k =>
    _root_.CTree.bind (Veir.CTree.interpretOp' c (p.symbolic env) (ts.map (·.symbolic env)).toArray
      (xs.map (fun x => (x.symbolic env).1)).toArray #[] mem) fun r =>
      k (readResults env r.1 ts 0) r.2.1
  | .ret ref, k => k (ref.symbolic env) mem
  | .bind first body, k => first.run env mem fun y m => body.run (y, env) m k

@[expose]
def Pattern.Preserves (r : Pattern Γ Δ) : Prop :=
  r.graph.Models () fun x => r.root.Models x fun p =>
    r.checks.Models (((), p), x) fun y =>
      ∀ mem, _root_.CTree.Sim (fun target source => OperationResult.isRefinedBy source target)
        (r.create.run y mem fun z m => pure (resultValues r.root.resultTypes.length z, m, none))
        (r.root.tree x p mem)

-- Resolve both sides to CTree operations before interpreting any opcode.
-- Expose each binding before traversing its continuation so simp does not
-- revisit the rest of the rule once per outer helper or operation.
attribute [puddle_match ↓] Pattern.Preserves MatchProg.Models MatchProg.typeOf_models OperationPattern.Models allResults
  BuildProg.run OperationPattern.tree readResults resultValues symbolicValues List.map
attribute [puddle_match] Ref.weaken Ref.symbolic List.length_cons List.length_nil

end

namespace Proof
abbrev Decl := MatchDecl OpCode
abbrev Assign := SemanticAssignment
abbrev RootId := Handle OpCode .op

/-- A subsequent fragment can only modify fresh slots. -/
structure Ext (a : Assign) (n : Nat) (b : Assign) (m : Nat) : Prop where
  le : n ≤ m
  eq : ∀ i, i < n → b i = a i

variable {a b c : Assign} {n m l : Nat}

theorem Ext.refl : Ext a n a n := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Ext.trans (ab : Ext a n b m) (bc : Ext b m c l) : Ext a n c l :=
  ⟨Nat.le_trans ab.le bc.le, fun i hi => (bc.eq i (Nat.lt_of_lt_of_le hi ab.le)).trans (ab.eq i hi)⟩

theorem Ext.pad (e : Ext a n b m) (h : m ≤ l) : Ext a n b l := ⟨Nat.le_trans e.le h, e.eq⟩

theorem models_append (r : RootId) (ds es : List Decl) (a : Assign) (k : Assign → Prop) :
    CTree.MatchProg.ModelsDecls r (ds ++ es) a k ↔
      CTree.MatchProg.ModelsDecls r ds a (fun b => CTree.MatchProg.ModelsDecls r es b k) := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, CTree.MatchProg.ModelsDecls, ih]

abbrev CDecl := CreateDecl OpCode

theorem create_append (ds es : List CDecl) (a : Assign) (mem : MemoryState)
    (K : Assign → MemoryState → CreationTree) :
    CTree.CreateProg.semanticsDecls (ds ++ es) a mem K =
      CTree.CreateProg.semanticsDecls ds a mem
        (fun b m => CTree.CreateProg.semanticsDecls es b m K) := by
  induction ds generalizing a mem with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, CTree.CreateProg.semanticsDecls, ih]

variable {a b : Assign} {n m : Nat} {Γ α : Shape}

def Bound (a : Assign) (n : Nat) : (s : Shape) → s.H → s.V → Prop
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
    Bound a n α (r.eval hs) (r.symbolic vs) := by
  induction r with
  | input => exact h
  | unit => trivial
  | pair _ _ i j => exact ⟨i, j⟩
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2

theorem Bound.types (h : Bound a n Γ hs vs) (ts : List (Ref Γ .type)) :
    a.getTypes (ts.map (·.eval hs)) = some (ts.map (·.symbolic vs)) := by
  unfold SemanticAssignment.getTypes
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht : a.getType (t.eval hs) = some (t.symbolic vs) := by
      simp [SemanticAssignment.getType, (h.eval t).2]
    simp only [List.map_cons, List.mapM_cons, ht, ih]
    rfl

theorem Bound.inputs (h : Bound a n Γ hs vs) (xs : List (Ref Γ .value)) :
    a.getValues (xs.map (·.eval hs)) = some (xs.map (fun x => (x.symbolic vs).1)) ∧
    a.getValueTypes (xs.map (·.eval hs)) = some (xs.map (fun x => (x.symbolic vs).2)) := by
  unfold SemanticAssignment.getValues SemanticAssignment.getValueTypes
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have hx : a.getValue (x.eval hs) = some (x.symbolic vs).1 := by
      simp [SemanticAssignment.getValue, (h.eval x).2]
    have ht : a.getValueType (x.eval hs) = some (x.symbolic vs).2 := by
      simp [SemanticAssignment.getValueType, (h.eval x).2]
    simp only [List.map_cons, List.mapM_cons, hx, ht, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem Bound.prop {c : OpCode} {x : Handle OpCode (.prop c)} {v : propertiesOf c}
    (h : Bound a n (.prop c) x v) : a.getProperty x = some v := by
  simp [SemanticAssignment.getProperty, h.2]

theorem Bound.meta (s : MetadataTuple.Shape OpCode H) {x : s.toScopedShape.H} {v : s.toScopedShape.V}
    (h : Bound a n s.toScopedShape x v) :
    s.resolveSemantic a (s.handles x) = some (s.values v) := by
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
        MetadataTuple.Shape.handles, MetadataTuple.Shape.values, e, ih h.2]
    | property =>
      simp [MetadataTuple.Shape.resolveSemantic, MetadataTuple.Atom.resolveSemantic,
        MetadataTuple.Shape.handles, MetadataTuple.Shape.values, h.1.prop, ih h.2]

theorem step (x : SemanticBinding) : Ext a n (a.bind n x) (n+1) :=
  ⟨by omega, fun i hi => by simp [SemanticAssignment.bind, Nat.ne_of_lt hi]⟩

theorem alloc (s : MetadataTuple.Shape OpCode H) (n : Nat) (a : Assign) (v : s.Values) :
    let y := s.alloc n
    let b := s.bindSemantic a (s.handles y.1) v
    Ext a n b y.2 ∧ Bound b y.2 s.toScopedShape y.1 (s.unpack v) := by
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
      (fresh n ts.length) xs → (k ((symbolicValues ts.length xs).map Prod.fst) b ↔ K xs)) :
    a.ForallValues (flatten ts.length (fresh n ts.length)) (ts.map (·.symbolic env)) k ↔
      allResults env ts K := by
  induction ts generalizing a n k with
  | nil => exact h () _ Ext.refl trivial
  | cons t ts ih =>
    simp only [List.length_cons, List.map_cons, fresh, flatten, SemanticAssignment.ForallValues,
      allResults]
    refine forall_congr' fun v => ih _ _ _ _ ?_
    intro xs b e hb
    have hv : Bound (a.bindValue ⟨n⟩ v (t.symbolic env)) (n+1) .value ⟨n⟩ (v, t.symbolic env) :=
      ⟨Nat.lt_succ_self _, SemanticAssignment.bind_same_eq ..⟩
    rw [show n+1+ts.length = n+(t::ts).length by simp; omega] at e hb
    exact h ((v, t.symbolic env), xs) _ ((step _).trans e) ⟨hv.extend e, hb⟩

theorem bind_results (env : Γ.V) (ts : List (Ref Γ .type)) (n i : Nat) (a : Assign)
    (vs : Array RuntimeValue) :
    ∃ b, SemanticAssignment.bindValues vs a (flatten ts.length (fresh n ts.length))
      (ts.map (·.symbolic env)) i = some b ∧ Ext a n b (n+ts.length) ∧
      Bound b (n+ts.length) (many ts.length) (fresh n ts.length) (readResults env vs ts i) := by
  induction ts generalizing n i a with
  | nil => exact ⟨a, rfl, Ext.refl, trivial⟩
  | cons t ts ih =>
    obtain ⟨b, eq, e, hb⟩ := ih (n+1) (i+1) (a.bindValue ⟨n⟩ vs[i]! (t.symbolic env))
    have hv : Bound (a.bindValue ⟨n⟩ vs[i]! (t.symbolic env)) (n+1) .value ⟨n⟩ (vs[i]!, t.symbolic env) :=
      ⟨Nat.lt_succ_self _, SemanticAssignment.bind_same_eq ..⟩
    rw [show n+1+ts.length = n+(t::ts).length by simp; omega] at e hb
    exact ⟨b, eq, (step _).trans e, hv.extend e, hb⟩

theorem get_results (l : Nat) {hs : (many l).H} {vs : (many l).V}
    (h : Bound a n (many l) hs vs) :
    a.getValues (flatten l hs) = some ((symbolicValues l vs).map Prod.fst) := by
  unfold SemanticAssignment.getValues
  induction l with
  | zero => rfl
  | succ l ih =>
    have e : a.getValue hs.1 = some vs.1.1 := by simp [SemanticAssignment.getValue, h.1.2]
    simp only [flatten, symbolicValues, List.map_cons, List.mapM_cons, e, ih h.2]
    rfl

theorem create (c : BuildProg Γ α) (hs : Γ.H) (n : Nat) (a : Assign) (vs : Γ.V)
    (ha : Bound a n Γ hs vs) (mem : MemoryState) (K : Assign → MemoryState → CreationTree)
    (k : α.V → MemoryState → CreationTree) :
    let z := c.lower hs n
    (∀ b x m, Ext a n b z.next → Bound b z.next α z.out x → K b m = k x m) →
      CTree.CreateProg.semanticsDecls z.decls a mem K = c.run vs mem k := by
  induction c generalizing n a mem K with
  | ret ref => exact fun h => h _ _ _ Ext.refl (ha.eval ref)
  | type | prop => exact fun h => h _ _ _ (step _) ⟨Nat.lt_succ_self _, SemanticAssignment.bind_same_eq ..⟩
  | bind first body ih₁ ih₂ =>
    simp only [BuildProg.lower, BuildProg.run, create_append]
    intro h
    apply ih₁ hs n a vs ha
    intro b y m ab hy
    apply ih₂ _ _ b (y, vs) ⟨hy, ha.extend ab⟩
    exact fun d z m bd => h d z m (ab.trans bd)
  | @native _ _ _ s t xs f =>
    dsimp only [BuildProg.lower]
    intro h
    simp only [BuildProg.run, CTree.CreateProg.semanticsDecls, CTree.CreateDecl.semantics,
      MetadataTuple.resolveSemantic, Bound.meta s.shape (ha.eval xs), Option.bind_eq_bind, Option.bind]
    cases f (s.shape.values (xs.symbolic vs)) with
    | none => rfl
    | some y =>
      obtain ⟨e, hb⟩ := alloc t.shape n a y
      exact h _ _ _ e hb
  | op c xs ts p =>
    dsimp only [BuildProg.lower]
    intro h
    simp only [BuildProg.run, CTree.CreateProg.semanticsDecls, CTree.CreateDecl.semantics,
      (ha.inputs xs).1, ha.types ts, (ha.eval p).prop]
    apply congrArg (fun f => _root_.CTree.bind
      (Veir.CTree.interpretOp' c (p.symbolic vs) (ts.map (·.symbolic vs)).toArray
        (xs.map (fun x => (x.symbolic vs).1)).toArray #[] mem) f)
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

theorem next_le (q : MatchProg g Γ α) (hs : Γ.H) (n : Nat) : g = .structural → n ≤ (q.lower hs n).next := by
  induction q generalizing n with
  | scope args _ ih => exact ih (args.eval hs) n
  | bind _ _ ih₁ ih₂ => exact fun e => Nat.le_trans (ih₁ _ _ e) (ih₂ _ _ e)
  | _ => simp [MatchProg.lower] <;> omega

theorem matches_rule (q : MatchProg g Γ α) (hs : Γ.H) (n : Nat) (a : Assign) (vs : Γ.V)
    (ha : Bound a n Γ hs vs) (r : RootId) (K : Assign → Prop) (k : α.V → Prop) :
    let z := q.lower hs n
    (g = .structural → z.next ≤ r.id) →
    (∀ b x, Ext a n b z.next → Bound b z.next α z.out x → (K b ↔ k x)) →
      (CTree.MatchProg.ModelsDecls r z.decls a K ↔ q.Models vs k) := by
  induction q generalizing n a K with
  | scope args _ ih => exact ih _ n a _ (ha.eval args) K k
  | ret ref => exact fun _ h => h _ _ Ext.refl (ha.eval ref)
  | bind first body ih₁ ih₂ =>
    simp only [MatchProg.lower, MatchProg.Models, models_append]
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
    have ht : a.getType (ty.eval hs) = some (ty.symbolic vs) := by
      simp [SemanticAssignment.getType, (ha.eval ty).2]
    simp only [MatchProg.lower, MatchProg.Models, CTree.MatchProg.ModelsDecls, CTree.MatchDecl.Models, ht]
    intro _ h
    exact forall_congr' fun x => imp_congr_right fun _ =>
      h _ (x, ty.symbolic vs) (step _) ⟨Nat.lt_succ_self _, SemanticAssignment.bind_same_eq ..⟩
  | @guard _ _ s xs test =>
    simp only [MatchProg.lower, MatchProg.Models, CTree.MatchProg.ModelsDecls, CTree.MatchDecl.Models,
      MetadataTuple.resolveSemantic, Bound.meta s.shape (ha.eval xs)]
    exact fun _ h => imp_congr_right fun _ => h _ () Ext.refl trivial
  | @inspect _ _ s source f =>
    intro _ _ h
    exact forall_congr' fun v => h _ _ (alloc s.shape n a v).1 (alloc s.shape n a v).2
  | op o =>
    dsimp only [MatchProg.lower]
    intro hr h
    have ne : (⟨n⟩ : RootId) ≠ r := by
      have := hr rfl
      intro eq
      have e := congrArg Handle.id eq
      change n = r.id at e
      omega
    simp only [OperationPattern.decl, MatchProg.Models, OperationPattern.Models, CTree.MatchProg.ModelsDecls,
      CTree.MatchDecl.Models, (ha.inputs o.operands).1, (ha.inputs o.operands).2,
      ha.types o.resultTypes, ite_eq_right ne]
    refine forall_congr' fun p => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    apply forall_results vs o.resultTypes (n+2) a
    intro xs b e hb
    refine imp_congr_right fun _ => h (b.bindProperty ⟨n+1⟩ p) (((), p), xs) ?_
      ⟨⟨trivial, by dsimp; omega, SemanticAssignment.bind_same_eq ..⟩,
        afterProp p _ _ (by omega) hb⟩
    refine ⟨by omega, fun i hi => ?_⟩
    simp [SemanticAssignment.bindProperty, SemanticAssignment.bind, show i ≠ n+1 by omega,
      e.eq i (by omega)]

theorem binding (r : Pattern Γ Δ) :
    let x := r.graph.lower () 0
    let y := r.checks.lower ((⟨x.next⟩, ⟨x.next+1⟩), x.out) (x.next+2+r.root.resultTypes.length)
    r.lower.matcher.bindingDecls = x.decls ++ (r.root.decl x.out x.next :: y.decls) := by
  intro x y
  have hx : ∀ d ∈ x.decls.reverse, structural d = true :=
    fun d h => r.graph.lower_phase () 0 d (List.mem_reverse.mp h)
  have hy : ∀ d ∈ y.decls, structural d = false := r.checks.lower_phase _ _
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
  unfold Puddle.MatchProg.bindingDecls
  dsimp only
  rw [show r.lower.matcher.decls = l from rfl]
  rw [part _ (by intro d; cases d <;> rfl)]
  simp

theorem root_semantics (r : Pattern Γ Δ) (x : Γ.V) (p : propertiesOf r.root.code)
    (a : Assign) (mem : MemoryState) :
    let z := r.graph.lower () 0
    Bound a m Γ z.out x → Bound a m (.prop r.root.code) ⟨z.next+1⟩ p →
    CTree.MatchProg.rootSemantics r.lower.matcher a mem = some (r.root.tree x p mem) := by
  intro z h hp
  simp [CTree.MatchProg.rootSemantics, Pattern.lower, OperationPattern.decl, (h.inputs r.root.operands).1,
    h.types r.root.resultTypes, hp.prop, OperationPattern.tree, z]

end Proof

open Proof

public section

theorem Pattern.preserves_iff (r : Pattern Γ Δ) :
    CTree.Pattern.PreservesSemantics r.lower ↔ r.Preserves := by
  let z := r.graph.lower () 0
  let start := z.next+2+r.root.resultTypes.length
  let info : r.root.rootOutputs.H := (⟨z.next⟩, ⟨z.next+1⟩)
  let y := r.checks.lower (info, z.out) start
  simp only [CTree.Pattern.PreservesSemantics, CTree.MatchProg.Models, Proof.binding, models_append,
    Pattern.Preserves]
  apply matches_rule r.graph () 0 SemanticAssignment.empty () trivial _ _ _ (fun _ => Nat.le_refl _)
  intro a x _ hx
  simp only [CTree.MatchProg.ModelsDecls, OperationPattern.decl, CTree.MatchDecl.Models,
    (hx.inputs r.root.operands).1, (hx.inputs r.root.operands).2, hx.types r.root.resultTypes,
    OperationPattern.Models, ite_eq_left (show (⟨(r.graph.lower () 0).next⟩ : Handle OpCode .op) = r.lower.matcher.rootHandle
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
  simp only [Pattern.lower, get_results r.root.resultTypes.length hw, resultValues]

theorem Pattern.lower_valid_iff (r : Pattern Γ Δ) :
    CTree.Pattern.Valid r.lower ↔ checkLowered r.lower = true ∧ r.Preserves := by
  rw [checkLowered_iff, ← r.preserves_iff]
  have root : r.lower.matcher.ConstrainsRoot := by
    simp [Puddle.MatchProg.ConstrainsRoot, Pattern.lower, OperationPattern.decl]
  exact ⟨fun h => ⟨⟨h.Supported, h.structurallyWellFormed⟩, h.refines⟩,
    fun ⟨⟨s, w⟩, h⟩ => ⟨s, root, w, h⟩⟩

theorem Pattern.valid_iff (r : Pattern Γ Δ) :
    r.Valid ↔ r.checkStatic = true ∧ r.Preserves := by
  rw [Pattern.Valid, Pattern.Connected, r.lower_valid_iff, Pattern.checkStatic, Bool.and_eq_true, and_assoc]

/-- Discharge scoped validity and project the reference theorem used by passes. -/
theorem Pattern.valid (r : Pattern Γ Δ) (h : r.Preserves)
    (static : r.checkStatic = true := by decide +kernel +revert) :
    CTree.Pattern.Valid r.lower := (r.valid_iff.mpr ⟨static, h⟩).2

end
end Veir.Puddle.Scoped
