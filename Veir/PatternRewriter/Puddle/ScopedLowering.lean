module

public import Veir.PatternRewriter.Puddle.ScopedIRValidity
import all Veir.PatternRewriter.Puddle.Builders
import all Veir.PatternRewriter.Puddle.Validity
import all Veir.PatternRewriter.Puddle.CTreeValidity

/-! # Correctness of scoped matcher lowering

Compare continuations at the boundary of each operand program. A fragment may allocate
fresh handles but must preserve all earlier bindings. The proof runs in binding order,
the reverse of the order used by the executable matcher.

Use `Root.forward_valid` for forwarding a capture and `Root.rewrite_valid` from
`ScopedCreation` for an arbitrary creation program. Both keep opcode support and
handle checks in the kernel.
Other creation builders can use `Root.valid_iff` with a proof of `Realizes`.
The symbolic semantics makes no claim about the experimental direct interpreter. -/

namespace Veir.Puddle.Scoped.IR

namespace Lowering

abbrev State := MatchProg.BuilderState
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

/-- The export shape records the type of every binding, including nested pairs. -/
@[expose] public def Bound (a : SemanticAssignment) (n : Nat) : (α : Shape) →
    α.Values ValueHandle → α.Values RuntimeValue → Prop
  | .unit, _, _ => True
  | .value ty, h, v => h.id < n ∧ a h.id = some (.value v ty)
  | .pair x y, h, v => Bound a n x h.1 v.1 ∧ Bound a n y h.2 v.2

theorem Bound.extend {hs : α.Values ValueHandle} {vs : α.Values RuntimeValue}
    (h : Bound a n α hs vs) (e : Ext a n b m) : Bound b m α hs vs := by
  induction α with
  | unit => trivial
  | value ty => exact ⟨Nat.lt_of_lt_of_le h.1 e.le, (e.eq _ h.1).trans h.2⟩
  | pair _ _ i j => exact ⟨i h.1, j h.2⟩

theorem Bound.eval {hs : Γ.Values ValueHandle} {vs : Γ.Values RuntimeValue}
    (h : Bound a n Γ hs vs) (r : Ref Γ α) : Bound a n α (r.eval hs) (r.eval vs) := by
  induction r with
  | input => exact h
  | unit => trivial
  | here => exact h.1
  | weaken _ ih => exact ih h.2
  | pair _ _ i j => exact ⟨i h, j h⟩
  | fst _ ih => exact (ih h).1
  | snd _ ih => exact (ih h).2

/-- Every extension resolves the same operand prefix. -/
def Inputs (a : Assign) (n : Nat) (hs : Array ValueHandle)
    (ts : Array TypeAttr) (vs : Array RuntimeValue) : Prop :=
  ∀ {b m}, Ext a n b m → b.getValues hs.toList = some vs.toList ∧
    b.getValueTypes hs.toList = some ts.toList

variable {hs : Array ValueHandle} {ts : Array TypeAttr} {vs : Array RuntimeValue}

theorem Inputs.empty : Inputs a n #[] #[] #[] := fun _ => ⟨rfl, rfl⟩

theorem Inputs.extend (h : Inputs a n hs ts vs) (e : Ext a n b m) :
    Inputs b m hs ts vs := fun f => h (e.trans f)

theorem Inputs.push (h : Inputs a n hs ts vs) {ty : TypeAttr} {x : ValueHandle} {v : RuntimeValue}
    (hx : Bound a n (.value ty) x v) :
    Inputs a n (hs.push x) (ts.push ty) (vs.push v) := by
  intro b m e
  obtain ⟨hv, ht⟩ := h e
  have eq := (hx.extend e).2
  unfold SemanticAssignment.getValues SemanticAssignment.getValueTypes at *
  simp [List.mapM_append, hv, ht, SemanticAssignment.getValue, SemanticAssignment.getValueType, eq]

theorem models_append (r : RootId) (ds es : List Decl) (a : Assign) (k : Assign → Prop) :
    CTree.MatchProg.ModelsDecls r (ds ++ es) a k ↔
      CTree.MatchProg.ModelsDecls r ds a (fun b => CTree.MatchProg.ModelsDecls r es b k) := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, CTree.MatchProg.ModelsDecls, ih]

def typeDecl (ty : TypeAttr) (n : Nat) : Decl :=
  .type (exactType ty) ⟨n⟩

theorem models_type (ty : TypeAttr) (n : Nat) (r : RootId) (a : Assign) (k : Assign → Prop) :
    CTree.MatchDecl.Models r (typeDecl ty n) a k ↔ k (a.bindType ⟨n⟩ ty) := by
  simp [typeDecl, CTree.MatchDecl.Models, exactType]

open Layout

def putTypes : List TypeAttr → Nat → Assign → Assign
  | [], _, a => a
  | t :: ts, n, a => putTypes ts (n + 1) (a.bindType ⟨n⟩ t)

theorem types_ext (ts : List TypeAttr) (n : Nat) (a : Assign) :
    Ext a n (putTypes ts n a) (n + ts.length) := by
  induction ts generalizing a n with
  | nil => exact Ext.refl
  | cons t ts ih =>
    rw [putTypes, List.length_cons, show n + (ts.length + 1) = n + 1 + ts.length by omega]
    apply Ext.trans (b := a.bindType ⟨n⟩ t) (m := n + 1) _ (ih _ _)
    exact ⟨by omega, fun i h => by
      simp [SemanticAssignment.bindType, SemanticAssignment.bind, Nat.ne_of_lt h]⟩

theorem types_get (ts : List TypeAttr) (n : Nat) (a : Assign)
    (e : Ext (putTypes ts n a) (n + ts.length) b m) :
    b.getTypes (types ts n) = some ts := by
  unfold SemanticAssignment.getTypes
  induction ts generalizing n a with
  | nil => rfl
  | cons t ts ih =>
    rw [putTypes, List.length_cons, show n + (ts.length + 1) = n + 1 + ts.length by omega] at e
    have ext := (types_ext ts (n + 1) (a.bindType ⟨n⟩ t)).trans e
    have ht : b.getType ⟨n⟩ = some t := by
      simp [SemanticAssignment.getType, ext.eq n (by omega), SemanticAssignment.bindType]
    simp only [types, List.mapM_cons, ht, ih _ _ e]
    rfl

theorem models_types (ts : List TypeAttr) (n : Nat) (a : Assign) (r : RootId) (K : Assign → Prop) :
    CTree.MatchProg.ModelsDecls r (matchTypes ts n) a K ↔ K (putTypes ts n a) := by
  induction ts generalizing n a with
  | nil => rfl
  | cons t ts ih =>
    rw [matchTypes, CTree.MatchProg.ModelsDecls, putTypes]
    simp only [CTree.MatchDecl.Models, exactType, decide_eq_true_eq, forall_eq, ih]

def putResults : (ts : List TypeAttr) → Nat → Assign → (bundle ts).Values RuntimeValue → Assign
  | [], _, a, _ => a
  | t :: ts, n, a, vs => putResults ts (n + 1) (a.bindValue ⟨n⟩ vs.1 t) vs.2

theorem results_bound (ts : List TypeAttr) (n : Nat) (a : Assign)
    (vs : (bundle ts).Values RuntimeValue) :
    let b := putResults ts n a vs
    Ext a n b (n + ts.length) ∧ Bound b (n + ts.length) (bundle ts) (results ts n) vs := by
  induction ts generalizing n a with
  | nil => exact ⟨Ext.refl, trivial⟩
  | cons t ts ih =>
    dsimp only [putResults, results, List.length_cons]
    rw [show n + (ts.length + 1) = n + 1 + ts.length by omega]
    obtain ⟨e, tail⟩ := ih (n + 1) (a.bindValue ⟨n⟩ vs.1 t) vs.2
    refine ⟨Ext.trans ?_ e, ?_, tail⟩
    · exact ⟨by omega, fun i h => by
        simp [SemanticAssignment.bindValue, SemanticAssignment.bind, Nat.ne_of_lt h]⟩
    · have hv : Bound (a.bindValue ⟨n⟩ vs.1 t) (n + 1) (.value t) ⟨n⟩ vs.1 :=
        ⟨Nat.lt_succ_self _, by simp [SemanticAssignment.bindValue]⟩
      exact hv.extend e

theorem bound_select (ts : List TypeAttr) (i : Fin ts.length)
    {x : (bundle ts).Values ValueHandle} {v : (bundle ts).Values RuntimeValue}
    (h : Bound a n (bundle ts) x v) :
    Bound a n (.value ts[i]) (select ts i x) (select ts i v) := by
  induction ts with
  | nil => exact Fin.elim0 i
  | cons t ts ih =>
    cases i with
    | mk i hi =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩ h.2

theorem forall_results (ts : List TypeAttr) (n : Nat) (a : Assign)
    (k : List RuntimeValue → Assign → Prop) :
    a.ForallValues (flatten ts (results ts n)) ts k ↔
      allResults ts fun vs => k (flatten ts vs) (putResults ts n a vs) := by
  induction ts generalizing n a k with
  | nil => rfl
  | cons t ts ih =>
    simp only [results, flatten, SemanticAssignment.ForallValues, allResults, putResults, ih]

def opTypes (op : Op) (a : Assign) (n : Nat) := putTypes op.types n a

def start (op : Op) (n : Nat) := n + op.types.length + 1
def propId (op : Op) (n : Nat) := start op n + op.types.length

theorem models_op (op : Op) (h : Inputs a n hs ts vs) (r : RootId) (k : Assign → Prop) :
    CTree.MatchProg.ModelsDecls r (matchTypes op.types n ++ [decl op hs n]) a k ↔
      ∀ p, op.accepts p = true → IsFromVerifiedOp op.code ts op.types.toArray p →
        if (⟨n + op.types.length⟩ : RootId) = r then
          k ((opTypes op a n).bindProperty ⟨propId op n⟩ p)
        else allResults op.types fun xs =>
          CTree.CanInterpretTo op.code p op.types.toArray vs (.ok (flatten op.types xs).toArray) →
          k ((putResults op.types (start op n) (opTypes op a n) xs).bindProperty ⟨propId op n⟩ p) := by
  obtain ⟨hv, ht⟩ := h (types_ext op.types n a)
  have hr := types_get op.types n a Ext.refl
  rw [models_append, models_types]
  simp only [CTree.MatchProg.ModelsDecls, decl, CTree.MatchDecl.Models, hv, ht,
    hr, Array.toArray_toList, forall_results, opTypes, propId, start]

def structural (d : Decl) : Bool :=
  match d with
  | @MatchDecl.applyNative _ _ _ _ _ _ => false
  | @MatchDecl.inspectOperation _ _ _ _ _ _ _ => false
  | _ => true

theorem normal_types (ts : List TypeAttr) (n : Nat) :
    ∀ d ∈ matchTypes ts n, structural d = true := by
  induction ts generalizing n with
  | nil => simp [matchTypes]
  | cons t ts ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · rfl
    · exact ih _ _ hd

theorem normal_op (op : Op) (hs : Array ValueHandle) (n : Nat) :
    ∀ d ∈ matchTypes op.types n ++ [decl op hs n], structural d = true := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact normal_types _ _ _ h
  · obtain rfl := List.mem_singleton.mp h
    rfl

theorem prop_ext (op : Op) (p : propertiesOf op.code) (a : Assign) (n : Nat) :
    Ext a (propId op n) (a.bindProperty ⟨propId op n⟩ p) (propId op n + 1) :=
  ⟨Nat.le_succ _, fun i hi => by
    simp [SemanticAssignment.bindProperty, SemanticAssignment.bind, Nat.ne_of_lt hi]⟩

theorem Ext.pad (e : Ext a n b m) (h : m ≤ l) : Ext a n b l := ⟨Nat.le_trans e.le h, e.eq⟩

structure Segment (s t : State) (ds : List Decl) : Prop where
  decls : t.decls = ds.reverse ++ s.decls
  normal : ∀ d ∈ ds, structural d = true
  guards : t.guardDecls = s.guardDecls
  roots : t.numRoots = s.numRoots
  le : s.nextId ≤ t.nextId

variable {s t u : State} {ds es : List Decl}

theorem Segment.nil (s : State) : Segment s s [] :=
  ⟨rfl, by simp, rfl, rfl, Nat.le_refl _⟩

theorem Segment.append (h : Segment s t ds) (g : Segment t u es) :
    Segment s u (ds ++ es) := by
  refine ⟨by rw [g.decls, h.decls, List.reverse_append, List.append_assoc], ?_,
    g.guards.trans h.guards, g.roots.trans h.roots, Nat.le_trans h.le g.le⟩
  intro d hd
  exact (List.mem_append.mp hd).elim (h.normal d) (g.normal d)

/-- The continuation can observe the accumulated operands and any exported bindings.
It need only agree on assignments reachable from this fragment's input. -/
def Correct (args : Args Γ α) (env : Γ.Values ValueHandle)
    (ins : Array ValueHandle) (s : State)
    (outs : Array ValueHandle) (exports : α.Values ValueHandle) (t : State) : Prop :=
  ∃ ds, Segment s t ds ∧
    ∀ (r : RootId), t.nextId ≤ r.id →
    ∀ (a : Assign) (xs : Γ.Values RuntimeValue) (ts : Array TypeAttr) (vs : Array RuntimeValue),
      Bound a s.nextId Γ env xs → Inputs a s.nextId ins ts vs →
    ∀ (K : Assign → Prop) (k : Array TypeAttr → Array RuntimeValue → α.Values RuntimeValue → Prop),
      (∀ b ts' vs' y, Ext a s.nextId b t.nextId → Inputs b t.nextId outs ts' vs' →
        Bound b t.nextId α exports y → (K b ↔ k ts' vs' y)) →
      (CTree.MatchProg.ModelsDecls r ds a K ↔ args.Models xs ts vs k)

theorem correct_value {Γ : Shape} (ty : TypeAttr) (env : Γ.Values ValueHandle)
    (ins : Array ValueHandle) (s : State) :
    let out := (Args.lower env ins (.value ty)).run s
    Correct (.value ty) env ins s out.1.1 out.1.2 out.2 := by
  let n := s.nextId
  refine ⟨[typeDecl ty n, .value ⟨n⟩ ⟨n + 1⟩],
    ⟨rfl, by simp [typeDecl, structural], rfl, rfl, Nat.le_add_right n 2⟩, ?_⟩
  intro r hr a xs ts vs he hi K k h
  rw [CTree.MatchProg.ModelsDecls, models_type, Args.Models]
  simp only [CTree.MatchProg.ModelsDecls, CTree.MatchDecl.Models]
  have gt : (a.bindType ⟨n⟩ ty).getType ⟨n⟩ = some ty := by
    simp [SemanticAssignment.getType, SemanticAssignment.bindType]
  rw [gt]
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  let b := (a.bindType ⟨n⟩ ty).bindValue ⟨n + 1⟩ v ty
  have e : Ext a n b (n + 2) := by
    refine ⟨by omega, fun i hi => ?_⟩
    simp [b, SemanticAssignment.bindType, SemanticAssignment.bindValue,
      SemanticAssignment.bind, Nat.ne_of_lt hi, show i ≠ n + 1 by omega]
  have hv : Bound b (n + 2) (.value ty) ⟨n + 1⟩ v :=
    ⟨Nat.lt_succ_self _, by simp [b, SemanticAssignment.bindValue]⟩
  exact h b _ _ v e (Inputs.push (hi.extend e) hv) hv

theorem allResults_congr {ts : List TypeAttr} {k l : (bundle ts).Values RuntimeValue → Prop}
    (h : ∀ w, k w ↔ l w) : allResults ts k ↔ allResults ts l := by
  rw [show k = l from funext fun w => propext (h w)]

theorem unpack (x : β) : ∃ y, x = y := ⟨x, rfl⟩

/-- Induction over the elaborated program. For a bind, the second fragment serves
as the continuation of the first. For a producer, its operands start a fresh prefix
but share the outer environment and allocation counter. -/
theorem correct {Γ α : Shape} (args : Args Γ α) (env : Γ.Values ValueHandle)
    (ins : Array ValueHandle) (s : State) :
    let out := (args.lower env ins).run s
    Correct args env ins s out.1.1 out.1.2 out.2 := by
  induction args generalizing s ins with
  | value ty => exact correct_value ty env ins s
  | ret ref =>
    refine ⟨[], Segment.nil s, ?_⟩
    intro r hr a xs ts vs he hi K k h
    exact h a ts vs _ Ext.refl hi (he.eval ref)
  | same ref =>
    refine ⟨[], Segment.nil s, ?_⟩
    intro r hr a xs ts vs he hi K k h
    exact h a _ _ _ Ext.refl (hi.push (he.eval ref)) (he.eval ref)
  | bind first body ih₁ ih₂ =>
    obtain ⟨⟨⟨mid, x⟩, t⟩, h₁⟩ := unpack ((first.lower env ins).run s)
    obtain ⟨⟨⟨outs, y⟩, u⟩, h₂⟩ := unpack ((body.lower (x, env) mid).run t)
    have g := ih₁ env ins s
    have f := ih₂ (x, env) mid t
    rw [h₁] at g
    rw [h₂] at f
    obtain ⟨ds, hd, d⟩ := g
    obtain ⟨es, he, e⟩ := f
    simp only [Args.lower, bind, h₁, h₂]
    refine ⟨ds ++ es, hd.append he, ?_⟩
    intro r hr a xs ts vs ha hi K k h
    rw [models_append, Args.Models]
    apply d r (Nat.le_trans he.le hr) a xs ts vs ha hi
    intro b ts' vs' v ab hb hv
    apply e r hr b (v, xs) ts' vs' ⟨hv, ha.extend ab⟩ hb
    exact fun c _ _ _ bc => h c _ _ _ (ab.trans bc)

  | producerAt op index args ih =>
    obtain ⟨⟨⟨mid, x⟩, t⟩, h₁⟩ := unpack ((args.lower env #[]).run s)
    have g := ih env #[] s
    rw [h₁] at g
    obtain ⟨ds, hd, d⟩ := g
    simp only [Args.lower, bind, h₁]
    let n := t.nextId
    have le : n ≤ propId op n + 1 := by unfold propId start; omega
    refine ⟨ds ++ (matchTypes op.types n ++ [decl op mid n]), hd.append
      ⟨?_, normal_op _ _ _, rfl, rfl, le⟩, ?_⟩
    · simp [emit, List.reverse_append, n]
    intro r hr a xs ts vs ha hi K k h
    change propId op n + 1 ≤ r.id at hr
    rw [models_append, Args.Models]
    apply d r (Nat.le_trans le hr) a xs #[] #[] ha Inputs.empty
    intro b ts' vs' v ab hb hv
    have ne : (⟨n + op.types.length⟩ : RootId) ≠ r := fun eq => by
      have := congrArg Handle.id eq
      change n + op.types.length = r.id at this
      unfold propId start at hr
      omega
    rw [models_op op hb]
    refine forall_congr' fun p => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [ite_eq_right ne]
    suffices ∀ w : (bundle op.types).Values RuntimeValue,
        let c := (putResults op.types (start op n) (opTypes op b n) w).bindProperty ⟨propId op n⟩ p
        K c ↔ k (ts.push op.types[index]) (vs.push (select op.types index w)) (w, v) by
      apply allResults_congr
      intro w
      exact imp_congr_right (fun _ => this w)
    intro w
    obtain ⟨e, hw⟩ := results_bound op.types (start op n) (opTypes op b n) w
    have f := prop_ext op p (putResults op.types (start op n) (opTypes op b n) w) n
    have bc := ((types_ext op.types n b).pad (Nat.le_succ _)).trans (e.trans f)
    exact h _ _ _ (w, v) (ab.trans bc)
      (Inputs.push (hi.extend (ab.trans bc)) (bound_select op.types index (hw.extend f)))
      ⟨hw.extend f, hv.extend bc⟩

def finish (op : Op) (hs : Array ValueHandle) (exports : β) (t : State) : MatchProg OpCode β :=
  { rootHandle := ⟨t.nextId + op.types.length⟩
    numHandles := propId op t.nextId + 1
    decls := (emit op hs t).decls
    exports }

theorem finish_eq (p : Root α) :
    let out := (p.args.lower () #[]).run {}
    MatchProg.build p.lower = finish p.op out.1.1 out.1.2 out.2 := by
  obtain ⟨⟨⟨hs, x⟩, t⟩, run⟩ := unpack ((p.args.lower () #[]).run {})
  have g := correct p.args () #[] {}
  rw [run] at g
  obtain ⟨ds, hd, _⟩ := g
  have guards : t.guardDecls = [] := hd.guards
  have roots : t.numRoots = 0 := hd.roots
  simp only [MatchProg.build, Root.lower, bind, run,
    emit, guards, roots, List.reverse_nil, List.append_nil]
  rfl

theorem binding (op : Op) (hs : Array ValueHandle) (exports : β)
    (h : Segment {} t ds) :
    (finish op hs exports t).bindingDecls =
      ds ++ (matchTypes op.types t.nextId ++ [decl op hs t.nextId]) := by
  let l := (finish op hs exports t).decls
  have eq : l = (ds ++ (matchTypes op.types t.nextId ++ [decl op hs t.nextId])).reverse := by
    simp [l, finish, emit, h.decls]
  have hl : ∀ d ∈ l, structural d = true := by
    rw [eq]
    intro d hd
    exact (List.mem_append.mp (List.mem_reverse.mp hd)).elim (h.normal d) (normal_op op hs _ d)
  have p : l.partition structural = (l, []) := by
    rw [List.partition_eq_filter_filter, List.filter_eq_self.mpr hl,
      List.filter_eq_nil_iff.mpr (by intro d hd; simp [hl d hd])]
  unfold MatchProg.bindingDecls
  have hp (f : Decl → Bool) (hf : ∀ d, f d = structural d) : l.partition f = (l, []) := by
    rw [funext hf, p]
  dsimp only
  rw [hp _ (by intro d; cases d <;> rfl)]
  simp [eq]

theorem root_ext (op : Op) (p : propertiesOf op.code) (a : Assign) (n : Nat) :
    Ext a n ((opTypes op a n).bindProperty ⟨propId op n⟩ p) (propId op n + 1) :=
  ((types_ext op.types n a).pad (show n + op.types.length ≤ propId op n by
    unfold propId start; omega)).trans (prop_ext op p _ n)

theorem root_semantics (op : Op) (exports : β) (t : State)
    {a : Assign} (h : Inputs a t.nextId hs ts vs) (p : propertiesOf op.code) (mem : MemoryState) :
    CTree.MatchProg.rootSemantics (finish op hs exports t)
      ((opTypes op a t.nextId).bindProperty ⟨propId op t.nextId⟩ p) mem =
      some (Veir.CTree.interpretOp' op.code p op.types.toArray vs #[] mem) := by
  let n := t.nextId
  let b := (opTypes op a n).bindProperty ⟨propId op n⟩ p
  have hv : b.getValues hs.toList = some vs.toList := (h (root_ext op p a n)).1
  have ht : b.getTypes (types op.types n) = some op.types := by
    apply types_get op.types n a (m := propId op n + 1)
    refine ⟨by unfold propId start; omega, fun i hi => (prop_ext op p _ n).eq i ?_⟩
    unfold propId start; omega
  have hp : b.getProperty ⟨propId op n⟩ = some p := by
    simp [b, SemanticAssignment.getProperty, SemanticAssignment.bindProperty]
  change CTree.MatchProg.rootSemantics _ b mem = _
  simp only [propId, start, Op.types, List.length_cons] at hp
  simp [CTree.MatchProg.rootSemantics, finish, emit, decl, hv, ht, hp, ← show n = t.nextId from rfl]

end Lowering

open Lowering

public section

abbrev Target (α : Shape) := α.Values RuntimeValue → MemoryState →
    FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction)

/-- A creation builder realizes a symbolic replacement if it has that denotation
whenever its input handles hold the symbolic exports. This proof is independent of
the matcher, including the number of handles it allocated. -/
@[expose]
def Realizes {α : Shape} (create : α.Values ValueHandle → CreateProg.Builder β)
    (replace : β → Replacement OpCode) (target : Target α) : Prop :=
  ∀ (m : MatchProg OpCode (α.Values ValueHandle)) (a : SemanticAssignment)
    (xs : α.Values RuntimeValue), Bound a m.numHandles α m.exports xs →
    ∀ memory, let prog := CreateProg.build m create
      CTree.CreateProg.semantics prog (replace prog.exports) a memory = target xs memory

theorem Root.constrainsRoot (p : Root α) : (MatchProg.build p.lower).ConstrainsRoot := by
  rw [finish_eq]
  simp [MatchProg.ConstrainsRoot, finish, Layout.emit, Layout.decl]

/-- The semantic proof obligation on the existing Puddle pattern is equivalent to
the scoped one. In particular no caller needs to evaluate the matcher builder. -/
theorem Root.preserves_iff (p : Root α)
    {create : α.Values ValueHandle → CreateProg.Builder β}
    {replace : β → Replacement OpCode} {target : Target α}
    (realizes : Realizes create replace target) :
    CTree.Pattern.PreservesSemantics (Pattern.Builder p.lower create replace) ↔
      p.Preserves target := by
  have g := correct p.args () #[] {}
  have f := finish_eq p
  obtain ⟨⟨⟨hs, x⟩, t⟩, run⟩ := unpack ((p.args.lower () #[]).run {})
  rw [run] at g f
  obtain ⟨ds, hd, d⟩ := g
  simp only [CTree.Pattern.PreservesSemantics, Pattern.Builder, f, CTree.MatchProg.Models,
    binding _ _ _ hd, Root.Preserves]
  rw [models_append]
  apply d _ (Nat.le_add_right t.nextId p.op.types.length) SemanticAssignment.empty ()
    #[] #[] trivial Inputs.empty
  intro a ts vs xs _ hi hx
  rw [models_op p.op hi]
  refine forall_congr' fun prop => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [ite_eq_left (show (⟨t.nextId + p.op.types.length⟩ : RootId) =
    (finish p.op hs x t).rootHandle from rfl)]
  refine forall_congr' fun mem => ?_
  let b := (opTypes p.op a t.nextId).bindProperty ⟨propId p.op t.nextId⟩ prop
  have ab := root_ext p.op prop a t.nextId
  have ht := realizes (finish p.op hs x t) b xs (hx.extend ab) mem
  rw [root_semantics p.op x t hi prop mem]
  exact Iff.of_eq (congrArg (fun target => _root_.CTree.Sim
    (fun target source => OperationResult.isRefinedBy source target)
    target (Veir.CTree.interpretOp' p.op.code prop p.op.types.toArray vs #[] mem)) ht)

theorem Root.valid_iff (p : Root α)
    {create : α.Values ValueHandle → CreateProg.Builder β}
    {replace : β → Replacement OpCode} {target : Target α}
    (realizes : Realizes create replace target) :
    CTree.Pattern.Valid (Pattern.Builder p.lower create replace) ↔
      CTree.Pattern.Supported (Pattern.Builder p.lower create replace) ∧
      (Pattern.Builder p.lower create replace).StructurallyWellFormed ∧ p.Preserves target :=
  ⟨fun h => ⟨h.Supported, h.structurallyWellFormed, (p.preserves_iff realizes).mp h.refines⟩,
    fun ⟨hs, hw, h⟩ => ⟨hs, p.constrainsRoot, hw, (p.preserves_iff realizes).mpr h⟩⟩

theorem realizes_forward (ty : TypeAttr) :
    Realizes (α := .value ty) (β := ValueHandle) pure (fun x => (x : Replacement OpCode))
      (fun x mem => pure (#[x], mem, none)) := by
  intro m a xs h memory
  have hv : a.getValue m.exports = some xs := by
    simp [SemanticAssignment.getValue, h.2]
  change (match a.getValues [m.exports] with
    | some values => pure (values.toArray, memory, none)
    | none => fail) = _
  simp [SemanticAssignment.getValues, hv]

theorem Root.forward_valid_iff (p : Root (.value ty)) {same : p.op.types = [ty]} :
    CTree.Pattern.Valid (p.forward same) ↔
      CTree.Pattern.Supported (p.forward same) ∧
      (p.forward same).StructurallyWellFormed ∧ p.PreservesForward :=
  p.valid_iff (realizes_forward ty)

/-- Retain the existing backend's opcode and handle checks. For closed patterns
the kernel can discharge both without a list of helper definitions. -/
@[expose]
def checkStatic (rule : Pattern OpCode) : Bool :=
  rule.matcher.decls.all (fun
    | .operation code .. => !HasOpInfo.isTerminator code
    | _ => true) &&
  rule.creation.decls.all (fun
    | .operation code .. => !HasOpInfo.isTerminator code
    | _ => true) &&
  rule.checkStructure.isSome

theorem checkStatic_iff (rule : Pattern OpCode) :
    checkStatic rule = true ↔ CTree.Pattern.Supported rule ∧ rule.StructurallyWellFormed := by
  simp only [checkStatic, Bool.and_eq_true, List.all_eq_true, CTree.Pattern.Supported,
    Pattern.StructurallyWellFormed]
  apply and_congr_left
  intro _
  apply and_congr <;> apply forall_congr' <;> intro d <;> cases d <;> simp

theorem Root.forward_valid (p : Root (.value ty)) (proof : p.PreservesForward)
    (same : p.op.types = [ty] := by rfl)
    (checked : checkStatic (p.forward same) = true := by decide +kernel) :
    CTree.Pattern.Valid (p.forward same) := by
  obtain ⟨supported, wf⟩ := (checkStatic_iff _).mp checked
  exact (p.forward_valid_iff (same := same)).mpr ⟨supported, wf, proof⟩

end

end Veir.Puddle.Scoped.IR
