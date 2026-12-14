module

import all Veir.PatternRewriter.Puddle.Execution.Projections
import all Veir.PatternRewriter.Puddle.Definitions
import all Veir.IR.Basic
import all Veir.IR.OpCode

/-! # Creation for scoped rewrites

The reference builder snapshots projections on each hit. The precompiled
builder resolves them once and only materializes a typed tuple on a hit.
Both release the old context before the first mutation. Their equality
holds even for captures that no successful match can produce. -/

namespace Veir.Puddle.Scoped.Execution

/-- A match retains the original context for reading types and properties.
Before a write, resolve the projections used by creation so that the rewriter
can take exclusive ownership of the context. Only requested bindings are read. -/
@[noinline] def snapshot (x : σ) (e : Projections.Entry OpCode σ) : Projections.Entry OpCode Unit :=
  match e.eval x with
  | .op o => .op (.base fun _ => o)
  | .value v => .value (.base fun _ => v)
  | .type t => .type (.base fun _ => t)
  | .property c p => .property c (.base fun _ => p)

def snapshotTable (t : Projections.Table OpCode σ) (x : σ) : Projections.Table OpCode Unit :=
  fun i => (t i).map (snapshot x)

theorem snapshot_agrees {t : Projections.Table OpCode σ} {x : σ} (h : Projections.Agrees t x a) :
    Projections.Agrees (snapshotTable t x) () a := by
  intro i
  rw [← h]
  unfold snapshotTable
  cases t i with
  | none => rfl
  | some e => cases e <;> rfl

/-- Forwarding has no writes and needs no snapshot. Keep the call boundary
between resolving the creation inputs and performing the first mutation. -/
@[noinline] def prepareBuild (t : Projections.Table OpCode σ) (r : Replacement OpCode)
    (ds : List (CreateDecl OpCode)) : Projections.Build OpCode σ :=
  match ds with
  | [] => Projections.build t r []
  | _ :: _ => ⟨fun ctx x => (Projections.build (snapshotTable t x) r ds).apply ctx ()⟩

theorem prepareBuild_eq {t : Projections.Table OpCode σ} {x : σ} (h : Projections.Agrees t x a)
    (ctx : WfIRContext OpCode) (r : Replacement OpCode) (ds : List (CreateDecl OpCode)) :
    (prepareBuild t r ds).run ctx x = (CreateProg.runDecls ds ctx a).bind (Projections.replace r) := by
  cases ds with
  | nil => exact h.build ctx r []
  | cons d ds => exact (snapshot_agrees h).build ctx r (d :: ds)

end Veir.Puddle.Scoped.Execution

namespace Veir.Puddle.Scoped.Optimized.Creation

open Execution

private def atomId {α : Type} : MetadataTuple.Atom OpCode α → α → Nat
  | .type, h => h.id
  | .property _, h => h.id

private def ids {α : Type} : MetadataTuple.Shape OpCode α → α → List Nat
  | .unit, _ => []
  | .atom a, x => [atomId a x]
  | .cons a s, x => atomId a x.1 :: ids s x.2

private def addIds {k : HandleType OpCode} (hs : Array (Handle OpCode k)) :=
  hs.toList.map (·.id)

/-- Include output handles too, as a repeated binding can impose an equality
check. Fresh outputs have no entry in the old capture table and are skipped. -/
private def used : CreateDecl OpCode → List Nat
  | .type _ h => [h.id]
  | .property _ _ h => [h.id]
  | .operation _ xs ts ph oh rs => ph.id :: oh.id :: (addIds xs ++ addIds ts ++ addIds rs)
  | @CreateDecl.applyNative _ _ _ _ s u ins _ outs => ids s.shape ins ++ ids u.shape outs

private def needed (r : Replacement OpCode) (ds : List (CreateDecl OpCode)) :=
  ds.flatMap used ++ addIds r.values

private structure Pack (σ : Type) where
  Output : Type
  take : σ → Output
  table : Projections.Table OpCode Output

private def empty : Pack σ := ⟨Unit, fun _ => (), fun _ => none⟩

@[noinline] private def push (p : Pack σ) (i : Nat) (r : Projections.Access α σ)
    (slot : Projections.Entry OpCode (α × p.Output)) : Pack σ :=
  let take := p.take
  let old := p.table
  ⟨α × p.Output, fun x => (r.eval x, take x),
    fun j => if j == i then some slot else Projections.liftTable old j⟩

private def add (p : Pack σ) (i : Nat) : Projections.Entry OpCode σ → Pack σ
  | .op r => push p i r (.op .fst)
  | .value r => push p i r (.value .fst)
  | .type r => push p i r (.type .fst)
  | .property c r => push p i r (.property c .fst)

/-- Resolve every projection during preparation. Operand arities one and
two have direct array constructors and avoid a dynamic map at execution. -/
private def vector {α β σ : Type} (hs : Array α) (get : α → Option (σ → β)) :
    Option (σ → Array β) := do
  match hs.toList with
  | [] => return fun _ => #[]
  | [a] =>
    let x ← get a
    return fun s => #[x s]
  | [a, b] =>
    let x ← get a
    let y ← get b
    return fun s => #[x s, y s]
  | _ =>
    let xs ← hs.mapM get
    return fun s => xs.map (· s)

private def values (t : Projections.Table OpCode σ) (hs : Array (Handle OpCode .value)) :=
  vector hs fun h => match t h.id with
    | some (.value r) => some (r.eval ·)
    | _ => none

private def types (t : Projections.Table OpCode σ) (hs : Array (Handle OpCode .type)) :=
  vector hs fun h => match t h.id with
    | some (.type r) => some (r.eval ·)
    | _ => none

private def forward (t : Projections.Table OpCode σ) (r : Replacement OpCode) : Projections.Build OpCode σ :=
  match values t r.values with
  | some read => ⟨fun ctx x => some (ctx, #[], read x)⟩
  | none => ⟨fun _ _ => none⟩

/-- Return all fresh results directly when they are the entire replacement. -/
private def terminal (t : Projections.Table OpCode σ) (c : OpCode)
    (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (ph : Handle OpCode (.prop c)) (n : Nat) : Projections.Build OpCode σ :=
  match values t xs, types t ts, t ph.id with
  | some operands, some readTypes, some (.property d props) =>
    if h : d = c then
      ⟨fun ctx x => do
        let vs := operands x
        let tys := readTypes x
        guard (n = tys.size)
        if hv : ∀ v ∈ vs, v.InBounds ctx.raw then
          let (ctx', o) ← WfRewriter.createOp ctx c tys vs #[] #[] (h ▸ props.eval x) none hv
          guard (o.getNumResults! ctx'.raw = n)
          return (ctx', #[o], if n == 1 then #[o.getResult 0] else o.getResults! ctx'.raw)
        else none⟩
    else ⟨fun _ _ => none⟩
  | _, _, _ => ⟨fun _ _ => none⟩

private def freshOutputs (t : Projections.Table OpCode σ) (oh : Handle OpCode .op)
    (rs : Array (Handle OpCode .value)) : Bool :=
  let ids := oh.id :: addIds rs
  ids.all (fun i => (t i).isNone) && decide ids.Nodup

/-- Fold constant metadata into the projections. Preserve all checks on
repeated outputs by falling back to the general write when necessary. -/
private def build {σ : Type} (t : Projections.Table OpCode σ) (r : Replacement OpCode) :
    List (CreateDecl OpCode) → Projections.Build OpCode σ
  | [] => forward t r
  | d :: ds =>
    let next := fun _ : Unit =>
      let w := Projections.write t d
      Projections.Build.cons w (build w.plan.table r ds)
    match d with
    | .type v h =>
      if (t h.id).isNone then
        build (fun i => if i == h.id then some (.type (.base fun _ => v)) else t i) r ds
      else next ()
    | .property c v h =>
      if (t h.id).isNone then
        build (fun i => if i == h.id then some (.property c (.base fun _ => v)) else t i) r ds
      else next ()
    | .operation c xs ts ph oh rs =>
      if ds.isEmpty && rs == r.values && freshOutputs t oh rs then terminal t c xs ts ph rs.size
      else next ()
    | @CreateDecl.applyNative _ _ _ _ _ _ _ _ _ => next ()

/-- Snapshot just the handles the builder can observe. -/
private def pack (t : Projections.Table OpCode σ) (r : Replacement OpCode)
    (ds : List (CreateDecl OpCode)) : Pack σ :=
  (needed r ds).eraseDups.foldl (fun p i => match t i with
    | none => p
    | some e => add p i e) empty

@[noinline, nospecialize] private def prepareBuild (t : Projections.Table OpCode σ)
    (r : Replacement OpCode) (ds : List (CreateDecl OpCode)) : Projections.Build OpCode σ :=
  match ds with
  | [] => forward t r
  | _ :: _ =>
    let p := pack t r ds
    let take := p.take
    let build := build p.table r ds
    ⟨fun ctx x => build.apply ctx (take x)⟩

/-! Creation can only see a finite set of handles. Relating table entries
on that set suffices even for hypothetical captures that are not the result
of a successful match. -/

variable {σ τ α : Type} {t : Projections.Table OpCode σ} {u : Projections.Table OpCode τ}
  {x : σ} {y : τ} {ks : List Nat} {k : HandleType OpCode}
  {p : Projections.Plan OpCode σ} {q : Projections.Plan OpCode τ}

private def Agree (ks : List Nat) (t : Projections.Table OpCode σ) (x : σ)
    (u : Projections.Table OpCode τ) (y : τ) : Prop :=
  ∀ i ∈ ks, (t i).map (·.eval x) = (u i).map (·.eval y)

private structure Plans (ks : List Nat) (p : Projections.Plan OpCode σ) (x : σ)
    (q : Projections.Plan OpCode τ) (y : τ) : Prop where
  check : p.check.run x = q.check.run y
  agree : Agree ks p.table x q.table y

private theorem Agree.lift (h : Agree ks t x u y) (v : α) :
    Plans ks (Projections.start (Projections.liftTable t)) (v,x)
      (Projections.start (Projections.liftTable u)) (v,y) := by
  refine ⟨rfl, ?_⟩
  intro i hi
  simpa [Projections.start, Projections.liftTable, Function.comp_def, Projections.Entry.eval_up] using h i hi

private theorem Plans.put (h : Plans ks p x q y) (a : Handle OpCode k) (ha : a.id ∈ ks)
    (b : Projections.Entry OpCode σ) (c : Projections.Entry OpCode τ) (he : b.eval x = c.eval y) :
    Plans ks (p.put a b) x (q.put a c) y := by
  have hb := h.agree a.id ha
  unfold Projections.Plan.put
  cases ep : p.table a.id <;> cases eq : q.table a.id <;> simp [ep, eq] at hb
  · refine ⟨h.check, ?_⟩
    intro i hi
    by_cases e : i = a.id <;> simp [e, he, h.agree i hi]
  · simp only [Projections.Plan.compare_eq]
    exact ⟨by apply Bool.eq_iff_iff.mpr; simp [Projections.Check.test_eq, h.check, hb, he], h.agree⟩

private theorem Plans.putList (h : Plans ks p x q y)
    (rs : List (Handle OpCode .value)) (hmem : rs.map (·.id) ⊆ ks)
    (f : σ → Nat → ValuePtr) (g : τ → Nat → ValuePtr)
    (he : ∀ n, f x n = g y n) (i : Nat) :
    Plans ks (p.putList Projections.Entry.value f rs i) x (q.putList Projections.Entry.value g rs i) y := by
  induction rs generalizing p q i with
  | nil => exact h
  | cons r rs ih =>
    simp only [List.map_cons, List.cons_subset] at hmem
    exact ih (h.put r hmem.1 (.value (.base fun z => f z i)) (.value (.base fun z => g z i))
      (congrArg Binding.value (he i))) hmem.2 (i+1)

private theorem Plans.putAtom (h : Plans ks p x q y) (s : MetadataTuple.Atom OpCode α)
    (a : α) (ha : atomId s a ∈ ks) (f : σ → s.Value) (g : τ → s.Value) (he : f x = g y) :
    Plans ks (p.putAtom s a f) x (q.putAtom s a g) y := by
  cases s with
  | type => exact h.put a ha _ _ (congrArg Binding.type he)
  | property c => exact h.put a ha _ _ (congrArg (Binding.property c) he)

private theorem Plans.putMeta (h : Plans ks p x q y) (s : MetadataTuple.Shape OpCode α)
    (a : α) (ha : ids s a ⊆ ks) (f : σ → s.Values) (g : τ → s.Values) (he : f x = g y) :
    Plans ks (p.putMeta s a f) x (q.putMeta s a g) y := by
  induction s generalizing p q with
  | unit => exact h
  | atom s => exact h.putAtom s a (ha (by simp [ids])) f g he
  | cons s tail ih =>
    simp only [ids, List.cons_subset] at ha
    exact ih (h.putAtom s a.1 ha.1 (fun z => (f z).1) (fun z => (g z).1)
      (congrArg Prod.fst he)) a.2 ha.2 _ _ (congrArg Prod.snd he)

private theorem Agree.value (h : Agree ks t x u y) (a : Handle OpCode .value)
    (ha : a.id ∈ ks) : (Projections.value t a).run x = (Projections.value u a).run y := by
  let f : Binding OpCode → Option ValuePtr := fun b => match b with
    | .value v => some v
    | _ => none
  suffices ∀ {σ} (t : Projections.Table OpCode σ) x, (Projections.value t a).run x =
      ((t a.id).map (·.eval x)).bind f by rw [this, this, h _ ha]
  intro σ t x
  unfold Projections.value
  cases t a.id with
  | none => rfl
  | some e => cases e <;> rfl

private theorem Agree.ty (h : Agree ks t x u y) (a : Handle OpCode .type)
    (ha : a.id ∈ ks) : (Projections.ty t a).run x = (Projections.ty u a).run y := by
  let f : Binding OpCode → Option TypeAttr := fun b => match b with
    | .type v => some v
    | _ => none
  suffices ∀ {σ} (t : Projections.Table OpCode σ) x, (Projections.ty t a).run x =
      ((t a.id).map (·.eval x)).bind f by rw [this, this, h _ ha]
  intro σ t x
  unfold Projections.ty
  cases t a.id with
  | none => rfl
  | some e => cases e <;> rfl

private theorem Agree.prop (h : Agree ks t x u y) {c : OpCode} (a : Handle OpCode (.prop c))
    (ha : a.id ∈ ks) : (Projections.prop t a).run x = (Projections.prop u a).run y := by
  let f : Binding OpCode → Option (propertiesOf c) := fun b => match b with
    | .property d v => if h : d = c then some (h ▸ v) else none
    | _ => none
  suffices ∀ {σ} (t : Projections.Table OpCode σ) x, (Projections.prop t a).run x =
      ((t a.id).map (·.eval x)).bind f by rw [this, this, h _ ha]
  intro σ t x
  unfold Projections.prop
  cases t a.id with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    rename_i d r
    by_cases e : d = c <;> simp [Projections.Read.run, Projections.Entry.eval, f, e]

private theorem Agree.atom (h : Agree ks t x u y) (s : MetadataTuple.Atom OpCode α) (a : α)
    (ha : atomId s a ∈ ks) : (Projections.atom t s a).run x = (Projections.atom u s a).run y := by
  cases s
  · exact h.ty a ha
  · exact h.prop a ha

private theorem Agree.resolve (h : Agree ks t x u y) (s : MetadataTuple.Shape OpCode α)
    (a : α) (ha : ids s a ⊆ ks) :
    (Projections.resolve t s a).run x = (Projections.resolve u s a).run y := by
  induction s with
  | unit => rfl
  | atom s => exact h.atom s a (ha (by simp [ids]))
  | cons s tail ih =>
    simp only [ids, List.cons_subset] at ha
    simp only [Projections.resolve, Projections.Read.fetch_eq, h.atom s a.1 ha.1, ih a.2 ha.2]

private theorem mapM_list (hs : List α) (f g : α → Option β)
    (h : ∀ i ∈ hs, f i = g i) : hs.mapM f = hs.mapM g := by
  induction hs with
  | nil => rfl
  | cons i is ih =>
    rw [List.mapM_cons, List.mapM_cons, h i (by simp), ih (fun a ha => h a (by simp [ha]))]

private theorem viaList (hs : Array α) (f : α → Option β) :
    hs.mapM f = List.toArray <$> hs.toList.mapM f := by
  rw [← Array.toList_mapM]
  cases hs.mapM f <;> simp

private theorem readArray (hs : Array (Handle OpCode k)) (f : Handle OpCode k → Projections.Read σ β)
    (g : Handle OpCode k → Projections.Read τ β) (h : ∀ i, i.id ∈ ks → (f i).run x = (g i).run y)
    (ht : addIds hs ⊆ ks) :
    (Projections.readArray hs f).run x = (Projections.readArray hs g).run y := by
  simp only [Projections.readArray, Projections.Read.fetch_eq, Array.mapM_map, Function.comp_def]
  rw [viaList, viaList, mapM_list hs.toList _ (fun i => (g i).run y)
    (fun i hi => h i (ht (List.mem_map.mpr ⟨i, hi, rfl⟩)))]

private theorem Agree.write (h : Agree ks t x u y) (d : CreateDecl OpCode)
    (hd : used d ⊆ ks) (ctx : WfIRContext OpCode) :
    let a := Projections.write t d
    let b := Projections.write u d
    Option.Rel (fun v w => v.1 = w.1 ∧ v.2.1 = w.2.1 ∧
      Plans ks a.plan (v.2.2, x) b.plan (w.2.2, y)) (a.load ctx x) (b.load ctx y) := by
  cases d with
  | type v a =>
    exact .some ⟨rfl, rfl, (h.lift ()).put a (hd (by simp [used])) _ _ rfl⟩
  | property c v a =>
    exact .some ⟨rfl, rfl, (h.lift ()).put a (hd (by simp [used])) _ _ rfl⟩
  | @applyNative _ _ s v ins f outs =>
    simp only [used, List.append_subset] at hd
    simp only [Projections.write, h.resolve s.shape ins hd.1]
    generalize (Projections.resolve u s.shape ins).run y = res
    cases res with
    | none => exact .none
    | some i =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases f i with
      | none => exact .none
      | some z => exact .some ⟨rfl, rfl, (h.lift z).putMeta v.shape outs hd.2 _ _ rfl⟩
  | operation c xs ts ph oh rs =>
    simp only [used, List.cons_subset, List.append_subset] at hd
    obtain ⟨hp, ho, ⟨hx, ht⟩, hr⟩ := hd
    simp only [Projections.write, Projections.emitOp, readArray xs _ _ h.value hx,
      readArray ts _ _ h.ty ht, h.prop ph hp]
    let f : OperationPtr × σ → Nat → ValuePtr := fun z i => z.1.getResult i
    let g : OperationPtr × τ → Nat → ValuePtr := fun z i => z.1.getResult i
    have pp (o : OperationPtr) := ((h.lift o).put oh ho (.op .fst) (.op .fst) rfl).putList
      rs.toList hr f g (fun _ => rfl) 0
    have rel {R : Projections.Created OpCode OperationPtr → Projections.Created OpCode OperationPtr → Prop}
        (v : Option (Projections.Created OpCode OperationPtr)) (ok : ∀ z, R z z) : Option.Rel R v v := by
      cases v with
      | none => exact .none
      | some z => exact .some (ok z)
    apply rel
    exact fun z => ⟨rfl, rfl, pp z.2.2⟩

/-- A creation program cannot distinguish two captures that agree on its
inputs, output handles and replacement. The tables may use different types. -/
private theorem Agree.build (h : Agree ks t x u y) (ctx : WfIRContext OpCode)
    (r : Replacement OpCode) (ds : List (CreateDecl OpCode))
    (hd : needed r ds ⊆ ks) :
    (Projections.build t r ds).run ctx x = (Projections.build u r ds).run ctx y := by
  induction ds generalizing σ τ t u x y ctx with
  | nil =>
    simp only [needed, List.flatMap_nil, List.nil_append] at hd
    simp only [Projections.build, readArray r.values _ _ h.value hd]
  | cons d ds ih =>
    simp only [needed, List.flatMap_cons, List.append_subset] at hd
    have hw := h.write d hd.1.1 ctx
    dsimp only at hw
    simp only [Projections.build, Projections.Build.cons, Option.bind_eq_bind]
    generalize (Projections.write t d).load ctx x = l at hw ⊢
    generalize (Projections.write u d).load ctx y = m at hw ⊢
    cases hw with
    | none => rfl
    | @some v w hh =>
      obtain ⟨ctx', ops, a⟩ := v
      obtain ⟨ctx'', ops', b⟩ := w
      obtain ⟨hc, ho, hp⟩ := hh
      simp only at hc ho
      subst ctx'' ops'
      have same := ih hp.agree ctx' (by simpa only [needed, List.append_subset] using And.intro hd.1.2 hd.2)
      simp only [Option.bind_some, hp.check, same]

private theorem listVec {α β σ : Type} (hs : List α) (get : α → Option (σ → β)) (x : σ) :
    (hs.mapM get).map (fun fs => fs.map (· x)) = hs.mapM (fun h => (get h).map (· x)) := by
  induction hs with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, ← ih]
    cases get a <;> cases l.mapM get <;> rfl

private theorem vector_eq {α β σ : Type} (hs : Array α) (get : α → Option (σ → β)) (x : σ) :
    (vector hs get).map (· x) = hs.mapM (fun h => (get h).map (· x)) := by
  unfold vector
  rw [viaList hs (fun h => (get h).map (· x))]
  split
  next e => rw [e]; rfl
  next a e => rw [e, List.mapM_cons]; cases get a <;> rfl
  next a b e => simp only [e, List.mapM_cons]; cases get a <;> cases get b <;> rfl
  next =>
    rw [viaList, ← listVec]
    cases hs.toList.mapM get <;> simp

private theorem values_eq (hs : Array (Handle OpCode .value)) :
    (values t hs).map (· x) = (Projections.readArray hs (Projections.value t)).run x := by
  simp only [values, vector_eq, Projections.readArray, Projections.Read.fetch_eq, Array.mapM_map, Function.comp_def]
  congr 1
  funext h
  unfold Projections.value
  cases t h.id with
  | none => rfl
  | some e => cases e <;> rfl

private theorem types_eq (hs : Array (Handle OpCode .type)) :
    (types t hs).map (· x) = (Projections.readArray hs (Projections.ty t)).run x := by
  simp only [types, vector_eq, Projections.readArray, Projections.Read.fetch_eq, Array.mapM_map, Function.comp_def]
  congr 1
  funext h
  unfold Projections.ty
  cases t h.id with
  | none => rfl
  | some e => cases e <;> rfl

private theorem forward_eq (r : Replacement OpCode) (ctx : WfIRContext OpCode) :
    (forward t r).run ctx x = (Projections.build t r []).run ctx x := by
  simp only [forward, Projections.build, ← values_eq]
  cases values t r.values <;> rfl

/-- With fresh distinct outputs, binding them needs no comparison and
reading them back in declaration order is just enumerating the results. -/
private theorem put_fresh (p : Projections.Plan OpCode σ) (f : σ → Nat → ValuePtr)
    (hs : List (Handle OpCode .value)) (i : Nat) (x : σ)
    (fresh : ∀ h ∈ hs, p.table h.id = none) (unique : (addIds hs.toArray).Nodup) :
    let q := p.putList Projections.Entry.value f hs i
    q.check = p.check ∧
    (∀ j ∉ addIds hs.toArray, q.table j = p.table j) ∧
    (hs.mapM fun h => (Projections.value q.table h).run x) =
      some ((List.range' i hs.length).map (f x)) := by
  simp only [addIds] at unique ⊢
  induction hs generalizing p i with
  | nil => exact ⟨rfl, fun _ _ => rfl, rfl⟩
  | cons a hs ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    let q := p.put a (.value (.base fun y => f y i))
    have changeAt (j : Nat) : q.table j =
        if j = a.id then some (.value (.base fun y => f y i)) else p.table j := by
      simp [q, Projections.Plan.put, fresh a (by simp)]
    have unchanged : q.check = p.check := by simp [q, Projections.Plan.put, fresh a (by simp)]
    have rest : ∀ h ∈ hs, q.table h.id = none := by
      intro h mem
      have ne : h.id ≠ a.id := fun eq => unique.1 (List.mem_map.mpr ⟨h,mem,eq⟩)
      rw [changeAt, ite_eq_right ne, fresh h (by simp [mem])]
    obtain ⟨hc, ht, read⟩ := ih q (i+1) rest unique.2
    rw [Projections.Plan.putList]
    refine ⟨hc.trans unchanged, ?_, ?_⟩
    · intro j hj
      rw [List.map_cons, List.mem_cons, not_or] at hj
      exact (ht j hj.2).trans ((changeAt j).trans (ite_eq_right hj.1))
    · have head := ht a.id unique.1
      rw [changeAt, ite_eq_left rfl] at head
      rw [List.mapM_cons, read]
      dsimp only [q] at head
      simp only [Projections.value, head, Projections.Read.run, Projections.Access.eval, List.length_cons,
        List.range'_succ, List.map_cons]
      rfl

private def resultPlan (t : Projections.Table OpCode σ) (oh : Handle OpCode .op)
    (rs : Array (Handle OpCode .value)) :=
  let p : Projections.Plan OpCode (OperationPtr × σ) := Projections.start (Projections.liftTable t)
  (p.put oh (.op .fst)).putList Projections.Entry.value (fun z i => z.1.getResult i) rs.toList 0

private theorem results_eq (oh : Handle OpCode .op) (rs : Array (Handle OpCode .value))
    (hf : freshOutputs t oh rs = true) (o : OperationPtr) (x : σ) :
    (resultPlan t oh rs).check = .always ∧
    (Projections.readArray rs (Projections.value (resultPlan t oh rs).table)).run (o,x) =
      some ((Array.range rs.size).map fun i => (o.getResult i : ValuePtr)) := by
  simp only [freshOutputs, Bool.and_eq_true_iff, List.all_eq_true, Option.isNone_iff_eq_none,
    decide_eq_true_eq, List.nodup_cons] at hf
  let p : Projections.Plan OpCode (OperationPtr × σ) :=
    (Projections.start (Projections.liftTable t)).put oh (.op .fst)
  have old := hf.1 oh.id (by simp)
  have fresh : ∀ h ∈ rs.toList, p.table h.id = none := by
    intro h mem
    have used : h.id ∈ addIds rs := List.mem_map.mpr ⟨h,mem,rfl⟩
    have ne : h.id ≠ oh.id := fun eq => hf.2.1 (eq ▸ used)
    simp [p, Projections.Plan.put, Projections.start, Projections.liftTable, old, ne, hf.1 h.id (by simp [used])]
  have checks : p.check = .always := by simp [p, Projections.Plan.put, Projections.start, Projections.liftTable, old]
  obtain ⟨hc,_,read⟩ := put_fresh p (fun z i => z.1.getResult i) rs.toList 0 (o,x)
    fresh (by simpa using hf.2.2)
  refine ⟨hc.trans checks, ?_⟩
  simp only [Projections.readArray, Projections.Read.fetch_eq, Array.mapM_map, Function.comp_def]
  rw [viaList]
  erw [read]
  simp only [Option.map_some, Functor.map, Option.some.injEq]
  apply Array.toList_inj.mp
  simp [List.range_eq_range']

private theorem returnResults (o : OperationPtr) (ctx : WfIRContext OpCode) (n : Nat)
    (h : o.getNumResults! ctx.raw = n) :
    (if n == 1 then #[(o.getResult 0 : ValuePtr)] else o.getResults! ctx.raw) =
    (Array.range n).map fun i => (o.getResult i : ValuePtr) := by
  rw [OperationPtr.getResults!, h]
  split
  next e =>
    rw [beq_iff_eq] at e
    rw [e]
    apply Array.toList_inj.mp
    simp [List.range_succ]
  rfl

private theorem terminal_eq (ctx : WfIRContext OpCode) (c : OpCode)
    (xs : Array (Handle OpCode .value)) (ts : Array (Handle OpCode .type))
    (ph : Handle OpCode (.prop c)) (oh : Handle OpCode .op)
    (rs : Array (Handle OpCode .value)) (hf : freshOutputs t oh rs = true) :
    (terminal t c xs ts ph rs.size).run ctx x =
    (Projections.build t ⟨rs⟩ [.operation c xs ts ph oh rs]).run ctx x := by
  have hc := (results_eq oh rs hf default x).1
  have read := fun o => (results_eq oh rs hf o x).2
  unfold resultPlan at hc read
  simp only [terminal, Projections.build, Projections.Build.cons, Projections.write, Projections.emitOp,
    hc, ← values_eq xs, ← types_eq, Projections.prop]
  cases values t xs with
  | none => rfl
  | some operands =>
    cases types t ts with
    | none => rfl
    | some tys =>
      cases t ph.id with
      | none => rfl
      | some e =>
        cases e <;> try rfl
        rename_i d props
        by_cases he : d = c
        · subst d
          simp [Projections.Read.fetch_eq, Projections.Check.run, Option.bind_assoc, guard]
          split
          · split
            · simp [Option.bind_assoc, read]
              congr 1
              funext y
              split
              next h => simp [← returnResults y.2 y.1 _ h]
              · rfl
            · rfl
          · rfl
        · simp [he, Projections.Read.run]

/-- Inlining a constant projection skips a write with trivial payload. -/
private theorem doneUnit (ctx : WfIRContext OpCode) (r : Replacement OpCode)
    (ds : List (CreateDecl OpCode)) (t : Projections.Table OpCode σ)
    (u : Projections.Table OpCode (Unit × σ)) (x : σ) (h : Agree (needed r ds) t x u ((), x)) :
    (Projections.build t r ds).run ctx x =
      (Projections.Build.cons (I := OpCode) (σ := σ) ⟨Unit, fun ctx _ => some (ctx, #[], ()), ⟨u, .always⟩⟩
        (Projections.build u r ds)).run ctx x := by
  rw [h.build ctx r ds (by exact fun _ h => h)]
  simp [Projections.Build.cons, Projections.Check.run, guard]
  cases (Projections.build u r ds).run ctx ((), x) <;> simp

private theorem build_eq (ctx : WfIRContext OpCode) (r : Replacement OpCode)
    (ds : List (CreateDecl OpCode)) :
    (build t r ds).run ctx x = (Projections.build t r ds).run ctx x := by
  induction ds generalizing σ ctx with
  | nil => exact forward_eq r ctx
  | cons d ds ih =>
    have step : (Projections.Build.cons (Projections.write t d)
        (build (Projections.write t d).plan.table r ds)).run ctx x =
        (Projections.build t r (d :: ds)).run ctx x := by
      rw [Projections.build]
      simp only [Projections.Build.cons, ih]
    cases d <;> rw [build]
    case type v h =>
      by_cases absent : t h.id = none
      · simp only [absent, Option.isNone_none, ↓reduceIte]
        rw [ih, Projections.build]
        simp only [Projections.write, Projections.start, Projections.Plan.put, Projections.liftTable, absent, Option.map_none]
        rw [absent]
        apply doneUnit
        intro i _
        by_cases e : i = h.id <;> simp [e, Projections.Entry.eval_up,
          Function.comp_def] <;> rfl
      · simpa only [Option.isNone_iff_eq_none, absent, ↓reduceIte] using step
    case property c v h =>
      by_cases absent : t h.id = none
      · simp only [absent, Option.isNone_none, ↓reduceIte]
        rw [ih, Projections.build]
        simp only [Projections.write, Projections.start, Projections.Plan.put, Projections.liftTable, absent, Option.map_none]
        rw [absent]
        apply doneUnit
        intro i _
        by_cases e : i = h.id <;> simp [e, Projections.Entry.eval_up,
          Function.comp_def] <;> rfl
      · simpa only [Option.isNone_iff_eq_none, absent, ↓reduceIte] using step
    case operation c xs ts ph oh rs =>
      simp only
      split
      next h =>
        simp only [Bool.and_eq_true_iff, List.isEmpty_iff, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hf⟩ := h
        exact terminal_eq ctx c xs ts ph oh _ hf
      next => exact step
    case applyNative => exact step

private theorem add_eq (a : Pack σ) (e : Projections.Entry OpCode σ) (i j : Nat) (x : σ) :
    ((add a i e).table j).map (·.eval ((add a i e).take x)) =
    if j = i then some (e.eval x) else (a.table j).map (·.eval (a.take x)) := by
  cases e <;> by_cases h : j = i <;>
    simp [add, push, h, Projections.liftTable, Function.comp_def, Projections.Entry.eval_up] <;> rfl

private theorem pack_aux (t : Projections.Table OpCode σ) (xs : List Nat) (j : Nat) (x : σ)
    (a : Pack σ) (clean : t j = none → a.table j = none) :
    let p := xs.foldl (fun p i => match t i with
      | none => p
      | some e => add p i e) a
    (p.table j).map (·.eval (p.take x)) =
      if j ∈ xs then (t j).map (·.eval x) else (a.table j).map (·.eval (a.take x)) := by
  induction xs generalizing a with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    · cases h : t i <;> by_cases e : j = i <;> simp [e, add_eq, h]
      intro _
      subst j
      exact clean h
    · intro hj
      specialize clean hj
      cases h : t i with
      | none => exact clean
      | some v =>
        have ne : j ≠ i := by intro e; subst j; simp [h] at hj
        cases v <;> simp [add, push, ne, Projections.liftTable, clean]

private theorem snapshot_eq (ks : List Nat) (t : Projections.Table OpCode σ) (x : σ) :
    Agree ks (snapshotTable t x) () t x := by
  intro i _
  unfold snapshotTable
  cases t i with
  | none => rfl
  | some e => cases e <;> rfl

/-- The projected tuple agrees with the reference snapshot on every handle
the program can read. This is sufficient for equality of the two builders. -/
private theorem prepareBuild_same (t : Projections.Table OpCode σ) (r : Replacement OpCode)
    (ds : List (CreateDecl OpCode)) :
    prepareBuild t r ds = Execution.prepareBuild t r ds := by
  have ext : ∀ a b : Projections.Build OpCode σ, (∀ ctx x, a.run ctx x = b.run ctx x) → a = b := by
    rintro ⟨f⟩ ⟨g⟩ h
    exact congrArg Projections.Build.mk (funext fun ctx => funext (h ctx))
  apply ext
  intro ctx x
  cases ds with
  | nil => exact forward_eq r ctx
  | cons d ds =>
    simp only [prepareBuild, Execution.prepareBuild, Projections.Build.apply]
    rw [build_eq]
    refine Agree.build (ks := needed r (d :: ds)) ?_ ctx r (d :: ds) (fun _ h => h)
    intro i hi
    unfold pack
    rw [(snapshot_eq _ t x i hi), pack_aux _ _ _ _ _ (fun _ => rfl)]
    simp [hi]

theorem prepareBuild_eq {a : Assignment OpCode} (h : Projections.Agrees t x a)
    (ctx : WfIRContext OpCode) (r : Replacement OpCode) (ds : List (CreateDecl OpCode)) :
    (prepareBuild t r ds).run ctx x = (CreateProg.runDecls ds ctx a).bind (Projections.replace r) := by
  rw [prepareBuild_same]
  exact Execution.prepareBuild_eq h ctx r ds

theorem prepareBuild_eq_reference : @prepareBuild = @Execution.prepareBuild := by
  funext σ t r ds
  exact prepareBuild_same t r ds

end Veir.Puddle.Scoped.Optimized.Creation
