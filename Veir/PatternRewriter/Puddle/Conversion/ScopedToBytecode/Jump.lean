module

public import Veir.PatternRewriter.Puddle.IR.Bytecode.Basic
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Code
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Basic
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Path
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.IR.Basic
import all Veir.IR.OpCode
import all Veir.PatternRewriter.Basic

namespace Veir.Puddle.Bytecode
open Scoped Execution Many

structure Item where
  base : Row
  compile : Layout → Attempt
  sound : ∀ ctx o, Sound ctx o base
  correct : ∀ ctx o layout regs, Valid ctx o layout regs →
    (compile layout).run ctx regs = (probe ctx o base.exec).map action

abbrev Goal := Context → OperationPtr → Option Action
abbrev Bank (n : Nat) := Fin n → Item

def Item.eval (r : Item) : Goal := fun ctx o => (probe ctx o r.base.exec).map action

def expected (bank : Bank n) (rs : List (Fin n)) : Goal :=
  fun ctx o => rs.findSome? fun i => (bank i).eval ctx o

-- A PC is proved correct in every later memory. A jump can use a previously
-- emitted target without replaying a proof after each append.
def Extends (a b : Mem) := ∀ i, i < a.size → b[i]? = a[i]?

theorem Extends.refl (a : Mem) : Extends a a := fun _ _ => rfl

theorem Extends.get {a b : Mem} (h : Extends a b) {i : Nat} {v : Instr}
    (hi : a[i]? = some v) : b[i]? = some v :=
  (h i (Array.getElem?_eq_some_iff.mp hi).1).trans hi

theorem Extends.trans {a b c : Mem} (ab : Extends a b) (bc : Extends b c) :
    Extends a c := by
  intro i hi
  rw [Array.getElem?_eq_getElem hi]
  exact bc.get (ab.get (Array.getElem?_eq_getElem hi))

theorem Extends.push (a : Mem) (v : Instr) : Extends a (a.push v) := by
  intro i hi
  simp [Array.getElem?_push, Nat.ne_of_lt hi]

theorem Extends.last {a b : Mem} {v : Instr} (h : Extends (a.push v) b) :
    b[a.size]! = v := by
  obtain ⟨lt,e⟩ := Array.getElem?_eq_some_iff.mp (h.get (i := a.size) (v := v) (by simp))
  rw [getElem!_pos b a.size lt, e]

-- Flat code uses the empty layout. Register programs include the root.
def Runs (a : Mem) (pc : PC) (l : Layout) (goal : Goal) : Prop :=
  ∀ mem, Extends a mem → ∀ ctx o,
    if l.isEmpty then flatLoop mem ctx o (o.get! ctx) pc = goal ctx o
    else ∀ regs, Valid ctx o l regs → regLoop mem ctx pc regs = goal ctx o

theorem Runs.weaken {a b pc l g} (h : Runs a pc l g) (e : Extends a b) : Runs b pc l g :=
  fun mem ext => h mem (e.trans ext)

abbrev Key (n : Nat) := Fin n × Layout × PC

structure Builder (n : Nat) where
  mem : Mem := #[.fail]
  tails : Std.HashMap (Key n) PC := {}

def nextInstr (item : Item) (l : Layout) (miss : PC) : Instr :=
  if l.isEmpty then
    .probe (fun ctx o root => (probeAt ctx o root item.base.exec).map action) miss
  else .block (item.compile l) miss

structure Good (bank : Bank n) (b : Builder n) : Prop where
  fail : b.mem[0]? = some .fail
  cache : ∀ i l miss pc, b.tails[(i,l,miss)]? = some pc →
    b.mem[pc]? = some (nextInstr (bank i) l miss)

theorem good_empty (bank : Bank n) : Good bank {} :=
  ⟨by simp, by simp⟩

structure Built (bank : Bank n) (b : Builder n) (out : PC × Builder n)
    (l : Layout) (goal : Goal) : Prop where
  ext : Extends b.mem out.2.mem
  good : Good bank out.2
  runs : Runs out.2.mem out.1 l goal


def emitRow (bank : Bank n) (l : Layout) (i : Fin n) (miss : PC) (b : Builder n) :
    PC × Builder n :=
  match b.tails[(i,l,miss)]? with
  | some pc => (pc, b)
  | none =>
    let pc := b.mem.size
    (pc, ⟨b.mem.push (nextInstr (bank i) l miss), b.tails.insert (i,l,miss) pc⟩)

theorem emitRow_ok (bank : Bank n) (l : Layout) (i : Fin n) (miss : PC) (b : Builder n)
    (hb : Good bank b) :
    let out := emitRow bank l i miss b
    Extends b.mem out.2.mem ∧ Good bank out.2 ∧ out.2.mem[out.1]? = some (nextInstr (bank i) l miss) := by
  unfold emitRow
  split
  next pc he => exact ⟨.refl _, hb, hb.cache _ _ _ _ he⟩
  next =>
    refine ⟨.push _ _, ⟨(Extends.push _ _).get hb.fail, ?_⟩, by simp⟩
    intro j k m pc h
    simp only [Std.HashMap.getElem?_insert, beq_iff_eq, Prod.mk.injEq] at h
    split at h
    next eq =>
      obtain ⟨rfl, rfl, rfl⟩ := eq
      cases h
      simp
    exact (Extends.push _ _).get (hb.cache _ _ _ _ h)

def emitLeaf (bank : Bank n) (l : Layout) : List (Fin n) → Builder n → PC × Builder n
  | [], b => (0,b)
  | i :: rs, b =>
    let (miss, b) := emitLeaf bank l rs b
    emitRow bank l i miss b

theorem emitLeaf_ok (bank : Bank n) (l : Layout) (rs : List (Fin n)) (b : Builder n)
    (hb : Good bank b) : Built bank b (emitLeaf bank l rs b) l (expected bank rs) := by
  induction rs with
  | nil =>
    rw [emitLeaf]
    refine ⟨.refl _, hb, ?_⟩
    intro mem ext ctx o
    obtain ⟨lt,h⟩ := Array.getElem?_eq_some_iff.mp (ext.get hb.fail)
    split
    · rw [flatLoop, getElem!_pos mem 0 lt, h]; rfl
    · intro regs _
      rw [regLoop, getElem!_pos mem 0 lt, h]; rfl
  | cons i rs ih =>
    rw [emitLeaf]
    generalize he : emitLeaf bank l rs b = out at ih ⊢
    obtain ⟨miss, b'⟩ := out
    obtain ⟨ext,good,here⟩ := emitRow_ok bank l i miss b' ih.good
    refine ⟨ih.ext.trans ext, good, ?_⟩
    intro mem later ctx o
    obtain ⟨lt,h⟩ := Array.getElem?_eq_some_iff.mp (later.get here)
    have tail := ih.runs mem (ext.trans later) ctx o
    simp only [nextInstr] at h
    split
    next flat =>
      rw [flatLoop, getElem!_pos mem _ lt, h, ite_eq_left flat]
      have hp : probeAt ctx o (o.get! ctx) = probe ctx o := by
        funext e
        simp only [probeAt, probe, Executable.matchRoot]
        split <;> rfl
      simp only [hp]
      simp only [flat] at tail
      simp only [expected, List.findSome?_cons, Item.eval] at tail ⊢
      rw [tail]
      cases (probe ctx o (bank i).base.exec).map action <;> rfl
    next flat =>
      intro regs valid
      rw [regLoop, getElem!_pos mem _ lt, h, ite_eq_right flat]
      simp only [flat] at tail
      simp only [(bank i).correct ctx o l regs valid, tail regs valid, expected,
        List.findSome?_cons, Item.eval]
      cases (probe ctx o (bank i).base.exec).map action <;> rfl

end Veir.Puddle.Bytecode
