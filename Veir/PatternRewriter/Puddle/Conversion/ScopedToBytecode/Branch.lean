module

public import Veir.PatternRewriter.Puddle.IR.Bytecode.Basic
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Code
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Basic
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Path
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode.Jump
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode.Groups
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.IR.Basic
import all Veir.IR.OpCode
import all Veir.PatternRewriter.Basic

namespace Veir.Puddle.Bytecode
open Scoped Execution Many

abbrev Targets := Std.HashMap Many.Shape PC

def child (l : Layout) (p : Path) (s : Many.Shape) : Layout :=
  if l.isEmpty then l else l.push (some (p,s))

def branch (l : Layout) (p : Path) (t : Targets) (other : PC) : Instr :=
  let a := if l.isEmpty then Address.mk 0 p else address l p
  match t.toList with
  | [(k,yes)] => .test a k yes other
  | _ => .switch a t other

theorem singleton {t : Targets} {k : Many.Shape} {yes : PC} (h : t.toList = [(k, yes)]) (s : Many.Shape) :
    t[s]? = if s = k then some yes else none := by
  have mem (v : PC) : t[s]? = some v ↔ s = k ∧ v = yes := by
    rw [← Std.HashMap.mem_toList_iff_getElem?_eq_some, h]
    simp
  split
  · exact (mem yes).mpr ⟨by assumption, rfl⟩
  · cases e : t[s]? with
    | none => rfl
    | some v => exact absurd ((mem v).mp e).1 (by assumption)

theorem branch_flat {l : Layout} {p : Path} {t : Targets} {other pc : PC} {mem : Mem}
    (atPC : mem[pc]! = branch l p t other) (flat : l.isEmpty = true) (ctx : Context) (o : OperationPtr) :
    flatLoop mem ctx o (o.get! ctx) pc =
      flatLoop mem ctx o (o.get! ctx)
        ((((Many.read ctx (o.get! ctx) p).map shape).bind (fun k => t[k]?)).getD other) := by
  simp only [branch, flat, ↓reduceIte] at atPC
  split at atPC
  next k v hv =>
    rw [flatLoop, atPC]
    simp only [observe_eq, hasShape_eq, singleton hv]
    cases Many.read ctx (o.get! ctx) p with
    | none => rfl
    | some op => by_cases e : shape op = k <;> simp [e]
  next =>
    rw [flatLoop, atPC]
    simp only [observe_eq]
    cases Many.read ctx (o.get! ctx) p <;> rfl

theorem branch_regs {l : Layout} {p : Path} {t : Targets} {other pc : PC} {mem : Mem}
    (atPC : mem[pc]! = branch l p t other) (reg : ¬l.isEmpty = true) (ctx : Context) (regs : Matches) :
    regLoop mem ctx pc regs =
      match fetch ctx regs (address l p) with
      | none => regLoop mem ctx other regs
      | some v => match t[shape v.2]? with
        | none => regLoop mem ctx other regs
        | some dest => regLoop mem ctx dest (regs.push v) := by
  simp only [branch, ite_eq_right reg] at atPC
  split at atPC
  next k v hv =>
    rw [regLoop, atPC]
    simp only [hasShape_eq, singleton hv]
    cases fetch ctx regs (address l p) with
    | none => rfl
    | some op => by_cases e : shape op.2 = k <;> simp [e]
  next => rw [regLoop, atPC]; rfl

abbrev Compile (n : Nat) := Layout → List (Fin n) → Builder n → PC × Builder n

def arms (sub : Compile n) (l : Layout) (p : Path) (rows : Many.Shape → List (Fin n)) :
    List Many.Shape → Builder n → Targets × Builder n
  | [], b => ({}, b)
  | k :: keys, b =>
    let (pc,b) := sub (child l p k) (rows k) b
    let (t,b) := arms sub l p rows keys b
    (t.insert k pc, b)

def Compiles (bank : Bank n) (sub : Compile n) :=
  ∀ l rs b, Good bank b → Built bank b (sub l rs b) l (expected bank rs)

theorem arms_ok {bank : Bank n} {sub : Compile n} (ih : Compiles bank sub)
    (l : Layout) (p : Path) (rows : Many.Shape → List (Fin n)) (keys : List Many.Shape) (b : Builder n)
    (hb : Good bank b) :
    let out := arms sub l p rows keys b
    Extends b.mem out.2.mem ∧ Good bank out.2 ∧
      ∀ k, match out.1[k]? with
      | none => k ∉ keys
      | some pc => Runs out.2.mem pc (child l p k) (expected bank (rows k)) := by
  induction keys generalizing b with
  | nil => exact ⟨.refl _, hb, by simp [arms]⟩
  | cons k keys tail =>
    have h := ih (child l p k) (rows k) b hb
    simp only [arms]
    generalize sub (child l p k) (rows k) b = a at h ⊢
    obtain ⟨pc,b'⟩ := a
    obtain ⟨ext,good,ok⟩ := tail b' h.good
    refine ⟨h.ext.trans ext, good, ?_⟩
    intro s
    rw [Std.HashMap.getElem?_insert]
    by_cases e : k = s
    · subst s
      simp only [beq_self_eq_true, ↓reduceIte]
      exact h.runs.weaken ext
    · simp only [beq_iff_eq, e, ↓reduceIte]
      specialize ok s
      cases hpc : (arms sub l p rows keys b').1[s]? <;> rw [hpc] at ok
      · simp [Ne.symm e, ok]
      · exact ok


def emitBranch (sub : Compile n) (l : Layout) (p : Path) (g : Groups n) (b : Builder n) :
    PC × Builder n :=
  let (other, b) := sub l g.wild b
  let (t,b) := arms sub l p (fun k => g.get (some k)) g.exact.keys b
  (b.mem.size, {b with mem := b.mem.push (branch l p t other)})

theorem emitBranch_ok {bank : Bank n} {sub : Compile n} (ih : Compiles bank sub)
    (l : Layout) (p : Path) (hp : p ≠ []) (g : Groups n) (b : Builder n) (hb : Good bank b) :
    Built bank b (emitBranch sub l p g b) l
      (fun ctx o => expected bank (g.get ((Many.read ctx (o.get! ctx) p).map shape)) ctx o) := by
  have deflt := ih l g.wild b hb
  unfold emitBranch
  generalize sub l g.wild b = a at deflt ⊢
  obtain ⟨other,b'⟩ := a
  dsimp only
  have h := arms_ok ih l p (fun k => g.get (some k)) g.exact.keys b' deflt.good
  generalize arms sub l p _ g.exact.keys b' = a at h ⊢
  obtain ⟨t,b''⟩ := a
  obtain ⟨ext,good,ok⟩ := h
  have push := Extends.push b''.mem (branch l p t other)
  refine ⟨deflt.ext.trans (ext.trans push), ⟨push.get good.fail, ?_⟩, ?_⟩
  · exact fun i l miss pc he => push.get (good.cache i l miss pc he)
  intro mem later ctx o
  have atPC : mem[b''.mem.size]! = branch l p t other := Extends.last later
  have extend := push.trans later
  have fallback := deflt.runs mem (ext.trans extend) ctx o
  have hit (k : Many.Shape) (pc : PC) (e : t[k]? = some pc) :
      Runs b''.mem pc (child l p k) (expected bank (g.get (some k))) := by
    specialize ok k
    change t[k]? = some pc at e
    dsimp only at ok
    rw [e] at ok
    exact ok
  have miss (k : Many.Shape) (e : t[k]? = none) : g.get (some k) = g.wild := by
    specialize ok k
    dsimp only at ok
    rw [e] at ok
    have absent : k ∉ g.exact := fun he => ok (Std.HashMap.mem_keys.mpr he)
    simp [Groups.get, Std.HashMap.getElem?_eq_none absent]
  split
  next flat =>
    dsimp only
    rw [branch_flat atPC flat]
    rw [ite_eq_left flat] at fallback
    cases (Many.read ctx (o.get! ctx) p).map shape with
    | none => exact fallback
    | some k =>
      simp only [Option.bind_some]
      cases e : t[k]? with
      | none => rw [miss k e]; exact fallback
      | some pc =>
        have h := (hit k pc e) mem extend ctx o
        simpa only [child, flat, ↓reduceIte, Option.getD_some] using h
  next reg =>
    intro regs valid
    dsimp only
    rw [branch_regs atPC reg, ← valid.fetch_eq p hp]
    rw [ite_eq_right reg] at fallback
    cases hv : fetch ctx regs (address l p) with
    | none => exact fallback regs valid
    | some v =>
      simp only [Option.map_some]
      cases e : t[shape v.2]? with
      | none => rw [miss _ e]; exact fallback regs valid
      | some pc =>
        have h := (hit _ pc e) mem extend ctx o
        simp [child, reg] at h
        exact h _ (valid.push p v hv)


def build (bank : Bank n) (minRows : Nat) : Nat → Nat → List Path → Compile n
  | 0, _, _ => emitLeaf bank
  | fuel+1, spare, used => fun l rows b =>
    if rows.length < minRows then emitLeaf bank l rows b else
    match rows.findSome? (fun i => pivot (bank i).base used) with
    | none | some [] => emitLeaf bank l rows b
    | some (edge :: rest) =>
      let p := edge :: rest
      match splitRows bank rows p spare with
      | none => emitLeaf bank l rows b
      | some g =>
        let share := (spare - g.count * g.exact.size) / (g.exact.size + 1)
        emitBranch (build bank minRows fuel share (p :: used)) l p g b

theorem build_ok (bank : Bank n) (minRows fuel spare : Nat) (used : List Path) :
    Compiles bank (build bank minRows fuel spare used) := by
  induction fuel generalizing spare used with
  | zero => exact emitLeaf_ok bank
  | succ fuel ih =>
    intro l rows b hb
    simp only [build]
    split
    · exact emitLeaf_ok _ _ _ _ hb
    split
    · exact emitLeaf_ok _ _ _ _ hb
    · exact emitLeaf_ok _ _ _ _ hb
    next edge rest _ =>
      split
      · exact emitLeaf_ok _ _ _ _ hb
      next g h =>
        have eq : (fun ctx o => expected bank
            (g.get ((Many.read ctx (o.get! ctx) (edge :: rest)).map shape)) ctx o) =
            expected bank rows := funext fun ctx => funext fun o => splitRows_eq h ctx o
        rw [← eq]
        exact emitBranch_ok (ih _ _) _ _ (by simp) _ _ hb

end Veir.Puddle.Bytecode
