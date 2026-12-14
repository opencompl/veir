module

import all Veir.PatternRewriter.Puddle.IR.Bytecode.Code
import all Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode.Jump
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.IR.Basic
import all Veir.IR.OpCode

/-! Ordered discrimination by producer shape. The bytecode compiler works
with references into the bank, so branch copies and tail keys stay small. -/

namespace Veir.Puddle.Bytecode
open Scoped Execution Many

structure Groups (n : Nat) where
  wild : List (Fin n) := []
  count : Nat := 0
  exact : Std.HashMap Many.Shape (List (Fin n)) := {}

def Groups.get (g : Groups n) : Option Many.Shape → List (Fin n)
  | none => g.wild
  | some k => g.exact[k]?.getD g.wild

private def Groups.add (g : Groups n) (i : Fin n) (r : Row) (p : Path) : Groups n :=
  match column p r with
  | some k => { g with exact := g.exact.insert k (i :: g.get (some k)) }
  | none => ⟨i :: g.wild, g.count + 1, g.exact.map fun _ rs => i :: rs⟩

/-- As in the explicit tree, distribute wildcards in registration order.
Abort during the split if the number of copies would exceed the budget. -/
def splitRows (bank : Bank n) (rows : List (Fin n)) (p : Path) (spare : Nat) :
    Option (Groups n) :=
  rows.foldrM (fun i g =>
    let next := g.add i (bank i).base p
    if next.count * next.exact.size > spare then none else some next) {}

private theorem Groups.get_add (g : Groups n) (i : Fin n) (r : Row) (p : Path) (k : Option Many.Shape) :
    (g.add i r p).get k = if compatible p k r then i :: g.get k else g.get k := by
  cases h : column p r with
  | none =>
    cases k with
    | none => simp [compatible, h, add, get]
    | some s =>
      simp only [compatible, h, add, get, Std.HashMap.getElem?_map]
      cases g.exact[s]? <;> rfl
  | some t =>
    cases k with
    | none => simp [compatible, h, add, get]
    | some s =>
      by_cases e : t = s <;> simp [compatible, h, add, get, Std.HashMap.getElem?_insert, e]

theorem splitRows_eq {bank : Bank n} {rows p spare g}
    (h : splitRows bank rows p spare = some g) (ctx : Context) (o : OperationPtr) :
    expected bank (g.get ((Many.read ctx (o.get! ctx) p).map shape)) ctx o =
      expected bank rows ctx o := by
  let k := (Many.read ctx (o.get! ctx) p).map shape
  change expected bank (g.get k) ctx o = _
  induction rows generalizing g with
  | nil =>
    simp [splitRows] at h
    subst g
    cases k <;> simp [Groups.get]
  | cons i rows ih =>
    simp only [splitRows, List.foldrM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨prev, hp, hn⟩ := h
    split at hn
    · contradiction
    cases hn
    rw [Groups.get_add]
    have tail := ih hp
    split
    · simp only [expected, List.findSome?_cons] at tail ⊢
      rw [tail]
    next bad =>
      have miss : probe ctx o (bank i).base.exec = none := by
        apply Classical.byContradiction
        intro hit
        apply bad
        unfold compatible
        cases e : column p (bank i).base with
        | none => rfl
        | some s =>
          have eq : k = some s := by
            apply (bank i).sound ctx o hit
            obtain ⟨a, b, h, _⟩ := List.lookup_eq_some_iff.mp e
            simp [h]
          simp [eq]
      rw [tail]
      simp [expected, Item.eval, miss]

end Veir.Puddle.Bytecode
