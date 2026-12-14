module

public import Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Basic
import all Veir.IR.Basic
import all Veir.IR.OpCode
import all Veir.OpCode

/-! Direct indexing for RISC-V opcode dispatch. The standard
tree builder, residual executables, priorities and growth limits are unchanged. -/
namespace Veir.Puddle.Scoped.Optimized.Dispatch
open Many Execution

private inductive Node where
  | leaf (rules : List Residual)
  | test (p : Path) (key : Many.Shape) (yes other : Node)
  | pair (p : Path) (k l : Many.Shape) (a b other : Node)
  | dense (p : Path) (cases : Array (Option (Nat × Nat × Node))) (other : Node)
  | table (p : Path) (slots : Std.HashMap Many.Shape Nat) (children : Array Node) (other : Node)

public structure Plan where
  private roots : Array Node
  private rest : Std.HashMap OpCode Node
  size : Nat

private abbrev ArityTable := Array (Option (Nat × Nat))
private abbrev Cases := Array (Option (Nat × Nat × Node))

private def width (c : OpCode) (n : Nat) : Nat :=
  match c with
  | .riscv tag => max (tag.ctorIdx + 1) n
  | _ => n

/-- Build one slot per opcode, then check that all keys round-trip. A mixed
dialect switch or two arities for one opcode will use the generic table. -/
private def arities (keys : List Many.Shape) : ArityTable :=
  let n := keys.foldr (fun k => width k.code) 0
  keys.foldl (fun a k => match k.code with
    | .riscv c => a.setIfInBounds c.ctorIdx (some (k.results, k.inputs))
    | _ => a) (Array.replicate n none)

private def fits (slots : ArityTable) (k : Many.Shape) : Bool :=
  match k.code with
  | .riscv c => slots[c.ctorIdx]? == some (some (k.results, k.inputs))
  | _ => false

private def denseCases (slots : ArityTable) (child : Many.Shape → Node) : Cases :=
  slots.mapIdx fun i arm => arm.map fun (n, m) =>
    (n, m, child ⟨.riscv (Riscv.ofNat i), n, m⟩)

private def fork (b : Branches) (p : Path) (compile : List Row → Node) : Node :=
  let other := compile b.wild
  let child := fun k => compile (b.get (some k))
  match b.exact.keys with
  | [key] => .test p key (child key) other
  | [k, l] => .pair p k l (child k) (child l) other
  | keys =>
    let slots := arities keys
    if keys.all (fits slots) then .dense p (denseCases slots child) other
    else .table p (positions keys 0) (keys.toArray.map child) other

private def bucket (rows : List Row) : Node :=
  buildTree (fun rs => Node.leaf (rs.map Row.exec)) fork 2 8 (3 * rows.length) [] rows

public def compileRows (rs : List Row) : Plan :=
  let groups := Many.buckets (fun r => r.exec.code) rs
  let trees := groups.map fun _ group => bucket group
  let n := groups.keys.foldr width 0
  let roots := Array.ofFn (fun i : Fin n => trees[OpCode.riscv (Riscv.ofNat i.val)]?.getD (.leaf []))
  ⟨roots, trees, groups.size⟩

public def compile (ps : List PatternDef) : Plan := compileRows (ps.map prepare)

@[inline] private def direct (cases : Cases) (other : Node) (k : Many.Shape) : Node :=
  match k.code with
  | .riscv c =>
    match cases[c.ctorIdx]? with
    | some (some (n, m, child)) =>
      if k.results == n && k.inputs == m then child else other
    | _ => other
  | _ => other

private theorem direct_lt (p : Path) (cases : Cases) (other : Node) (k : Many.Shape) :
    sizeOf (direct cases other k) < sizeOf (Node.dense p cases other) := by
  unfold direct
  split
  · split
    next n m child h =>
      split
      · have lt := Array.sizeOf_lt_of_mem (Array.mem_of_getElem? h)
        simp at lt ⊢
        omega
      · simp; omega
    · simp; omega
  · simp; omega

-- Keep the arity fields visible to the compiler so they can be compared
-- directly without allocating a temporary Many.Shape in the dense case.
@[inline] private def denseShape (op : Veir.Operation OpCode) : Many.Shape :=
  ⟨op.opType, op.results.size, op.operands.size⟩

private def visit (ctx : @& Context) (o : @& OperationPtr)
    (root : @& Veir.Operation OpCode) : (@& Node) → Option Hit
  | .leaf rs => rs.findSome? (probeAt ctx o root)
  | .test p k yes other =>
    if hasShape (observe ctx root p) k then visit ctx o root yes else visit ctx o root other
  | .pair p k l a b other =>
    let x := observe ctx root p
    if hasShape x k then visit ctx o root a
    else if hasShape x l then visit ctx o root b
    else visit ctx o root other
  | .dense p cases other =>
    match (observe ctx root p).map denseShape with
    | some k => visit ctx o root (direct cases other k)
    | none => visit ctx o root other
  | .table p slots children other =>
    match ((observe ctx root p).map shape).bind (fun k => slots[k]?) with
    | none => visit ctx o root other
    | some i =>
      if h : i < children.size then visit ctx o root children[i] else visit ctx o root other
termination_by node => sizeOf node
decreasing_by
  all_goals first | apply direct_lt | decreasing_tactic

@[inline] private def Plan.pick (t : Plan) (code : OpCode) : Node :=
  match code with
  | .riscv c =>
    if h : c.ctorIdx < t.roots.size then t.roots[c.ctorIdx] else .leaf []
  | _ => t.rest[code]?.getD (.leaf [])

@[inline] private def Plan.select (t : Plan) (ctx : Context) (o : OperationPtr) : Option Hit :=
  let root := o.get! ctx
  visit ctx o root (t.pick root.opType)

private theorem direct_eq (slots : ArityTable) (child : Many.Shape → Node) (other : Node)
    (k : Many.Shape) (ok : fits slots k ≠ true → child k = other) :
    direct (denseCases slots child) other k = child k := by
  obtain ⟨code, n, m⟩ := k
  simp only [direct, denseCases, fits] at *
  split
  next c =>
    rw [Array.getElem?_mapIdx, Riscv.ofNat_ctorIdx]
    cases e : slots[c.ctorIdx]? with
    | none => exact (ok (by simp [e])).symm
    | some a =>
      cases a with
      | none => exact (ok (by simp [e])).symm
      | some a =>
        obtain ⟨i, j⟩ := a
        by_cases matchArity : n = i ∧ m = j
        · obtain ⟨rfl, rfl⟩ := matchArity
          simp
        · simp [matchArity]
          exact (ok (by simp [e]; grind)).symm
  next h =>
    exact (ok (by split <;> simp_all)).symm

private theorem fork_eq (ctx : Context) (o : OperationPtr) (b : Branches) (p : Path)
    (f : List Row → Node) :
    visit ctx o (o.get! ctx) (fork b p f) =
      visit ctx o (o.get! ctx) (f (b.get ((read ctx (o.get! ctx) p).map shape))) := by
  have missing (s : Many.Shape) (hs : s ∉ b.exact.keys) : b.get (some s) = b.wild := by
    rw [Std.HashMap.mem_keys] at hs
    simp [Branches.get, Std.HashMap.getElem?_eq_none hs]
  simp only [fork]
  split
  next key h =>
    rw [visit, observe_eq, hasShape_eq]
    cases (read ctx (o.get! ctx) p).map shape with
    | none => rfl
    | some s =>
      by_cases e : s = key
      · subst s; simp
      · simp [e, missing s (by simp [h,e])]
  next k l h =>
    simp only [visit, observe_eq, hasShape_eq]
    cases (read ctx (o.get! ctx) p).map shape with
    | none => rfl
    | some s =>
      by_cases e : s = k
      · subst s; simp
      by_cases g : s = l
      · subst s; simp [e]
      · simp [e, g, missing s (by simp [h,e,g])]
  next =>
    split
    next fit =>
      rw [visit, observe_eq, show denseShape = shape from rfl]
      cases (read ctx (o.get! ctx) p).map shape with
      | none => rfl
      | some s =>
        simp only
        rw [direct_eq]
        intro bad
        rw [missing s (fun mem => bad (List.all_eq_true.mp fit s mem))]
    next =>
      rw [visit, observe_eq]
      cases (read ctx (o.get! ctx) p).map shape with
      | none => rfl
      | some s =>
        simp only [Option.bind_some, positions_eq, Nat.zero_add]
        by_cases mem : s ∈ b.exact.keys
        · have lt := List.idxOf_lt_length_iff.mpr mem
          simp only [ite_eq_left mem, Array.size_map, List.size_toArray, dite_eq_left lt,
            Array.getElem_map, List.getElem_toArray, List.getElem_idxOf]
        · simp [mem, missing s mem]

private theorem bucket_eq (ctx : Context) (o : OperationPtr) (rs : List Row)
    (ok : ∀ r ∈ rs, Sound ctx o r) :
    visit ctx o (o.get! ctx) (bucket rs) = search ctx o rs :=
  buildTree_eq ctx o (fun rows => Node.leaf (rows.map Row.exec)) fork
    (visit ctx o (o.get! ctx)) (fun rows => by rw [visit]; exact leaf_eq ctx o rows)
    (fork_eq ctx o) _ _ _ _ _ ok

private theorem width_lt (c : Riscv) (cs : List OpCode) (h : OpCode.riscv c ∈ cs) :
    c.ctorIdx < cs.foldr width 0 := by
  induction cs with
  | nil => contradiction
  | cons k ks ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with eq | mem
    · subst k; simp [width]; omega
    · have lt := ih mem
      unfold width
      split <;> omega

private theorem pick_eq (rs : List Row) (code : OpCode) :
    (compileRows rs).pick code =
      (((Many.buckets (fun r => r.exec.code) rs)[code]?).map bucket).getD (.leaf []) := by
  let groups := Many.buckets (fun r => r.exec.code) rs
  simp only [compileRows, Plan.pick, Std.HashMap.getElem?_map]
  split
  next c =>
    split
    next lt => simp only [Array.getElem_ofFn, Riscv.ofNat_ctorIdx]
    next ge =>
      have absent : OpCode.riscv c ∉ groups := by
        intro mem
        exact ge (by simp only [Array.size_ofFn]; exact width_lt c _ (Std.HashMap.mem_keys.mpr mem))
      rw [Std.HashMap.getElem?_eq_none absent]
      rfl
  next => rfl

theorem select_eq (ctx : Context) (o : OperationPtr) (rs : List Row)
    (ok : ∀ r ∈ rs, Sound ctx o r) :
    (compileRows rs).select ctx o = search ctx o rs := by
  let c := (o.get! ctx).opType
  let key := fun r : Row => r.exec.code
  have hitCode : ∀ r ∈ rs, probe ctx o r.exec ≠ none → key r = c := by
    intro r _ hit
    by_cases e : (o.get! ctx).opType = r.exec.code
    · exact e.symm
    · simp [probe, Executable.matchRoot, e] at hit
  simp only [Plan.select]
  rw [pick_eq, ← filter_eq ctx o rs key c hitCode, ← buckets_eq]
  have sub : ∀ x ∈ (buckets key rs)[c]?.getD [], x ∈ rs := by
    rw [buckets_eq]
    exact fun _ h => (List.mem_filter.mp h).1
  change visit ctx o (o.get! ctx) (((buckets key rs)[c]?).map bucket |>.getD (.leaf [])) = _
  cases e : (buckets key rs)[c]? with
  | none => simp [visit, search]
  | some rows =>
    rw [e] at sub
    exact bucket_eq ctx o rows (fun x hx => ok x (sub x hx))

public def Plan.interpret (t : Plan) : LocalRewritePattern OpCode := fun ctx o =>
  finish ctx (t.select ctx.raw o)

public def Plan.run (t : Plan) : RewritePattern OpCode := fun rw o h =>
  match t.select rw.ctx.raw o with
  | none => some rw
  | some hit => do
    let next ← RewritePattern.fromLocalRewrite (fun ctx _ => finish ctx (some hit))
      { rw with hasDoneAction := false } o h
    return if next.hasDoneAction then next else { next with hasDoneAction := rw.hasDoneAction }

@[noinline] public def Plan.applyInContext (t : Plan) (ctx : WfIRContext OpCode)
    (op : OperationPtr) : Option (WfIRContext OpCode) :=
  RewritePattern.applyInContext t.run ctx op 10

end Veir.Puddle.Scoped.Optimized.Dispatch
