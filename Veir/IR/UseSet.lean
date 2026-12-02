module

public import Veir.IR.Fields

public section
namespace Veir

variable {OpInfo : Type} [IsOpCode OpInfo] {ctx : IRContext OpInfo}

namespace OpOperandPtr

/-- Restrict a traversal-local use set to one value. The membership guard is
against the supplied use set, not an IR allocation table; allocation is certified
by `huses`. It also makes the filter predicate total on nonmembers. -/
def filterUsesOf (uses : Std.ExtHashSet OpOperandPtr) (ctx : IRContext OpInfo)
    (value : ValuePtr) (huses : ∀ use ∈ uses, use.InBounds ctx) : Std.ExtHashSet OpOperandPtr :=
  uses.filter fun use => if h : use ∈ uses then decide (use.getValue ctx (huses use h) = value) else false

@[grind →]
theorem mem_filterUsesOf_inBounds (huses : ∀ use ∈ uses, use.InBounds ctx)
    (hmem : use ∈ filterUsesOf uses ctx value huses) : use.InBounds ctx := by
  exact huses use (Std.ExtHashSet.mem_of_mem_filter hmem)

@[simp, grind =]
theorem mem_filterUsesOf (huses : ∀ use ∈ uses, use.InBounds ctx)
    (hin : use.InBounds ctx) :
    use ∈ filterUsesOf uses ctx value huses ↔ use ∈ uses ∧ use.getValue ctx hin = value := by
  simp only [filterUsesOf, Std.ExtHashSet.mem_filter]
  by_cases h : use ∈ uses <;> simp [h]

@[simp, grind =]
theorem filterUsesOf_empty (huses : ∀ use ∈ (∅ : Std.ExtHashSet OpOperandPtr), use.InBounds ctx) :
    filterUsesOf ∅ ctx value huses = ∅ := by
  simp [filterUsesOf]

@[simp, grind =]
theorem filterUsesOf_erase (huses : ∀ use ∈ uses, use.InBounds ctx)
    (herase : ∀ use ∈ uses.erase removed, use.InBounds ctx) :
    filterUsesOf (uses.erase removed) ctx value herase =
      (filterUsesOf uses ctx value huses).erase removed := by
  ext use
  by_cases hin : use.InBounds ctx
  · simp [mem_filterUsesOf, hin, and_assoc, and_left_comm, and_comm]
  · have hn : use ∉ uses := by intro h; exact hin (huses use h)
    simp [filterUsesOf, hn]

@[grind =]
theorem filterUsesOf_insert (huses : ∀ use ∈ uses, use.InBounds ctx)
    (hinsert : ∀ use ∈ uses.insert added, use.InBounds ctx) (hin : added.InBounds ctx) :
    filterUsesOf (uses.insert added) ctx value hinsert =
      if added.getValue ctx hin = value then (filterUsesOf uses ctx value huses).insert added
      else filterUsesOf uses ctx value huses := by
  ext use
  by_cases halloc : use.InBounds ctx
  · by_cases heq : added.getValue ctx hin = value <;>
      simp [heq, mem_filterUsesOf, halloc] <;> grind
  · have hn : use ∉ uses := by intro h; exact halloc (huses use h)
    have hne : use ≠ added := by intro h; subst use; exact halloc hin
    by_cases heq : added.getValue ctx hin = value <;> grind

end OpOperandPtr

namespace BlockOperandPtr

def filterUsesOf (uses : Std.ExtHashSet BlockOperandPtr) (ctx : IRContext OpInfo)
    (block : BlockPtr) (huses : ∀ use ∈ uses, use.InBounds ctx) : Std.ExtHashSet BlockOperandPtr :=
  uses.filter fun use => if h : use ∈ uses then decide (use.getValue ctx (huses use h) = block) else false

@[grind →]
theorem mem_filterUsesOf_inBounds (huses : ∀ use ∈ uses, use.InBounds ctx)
    (hmem : use ∈ filterUsesOf uses ctx block huses) : use.InBounds ctx := by
  exact huses use (Std.ExtHashSet.mem_of_mem_filter hmem)

@[simp, grind =]
theorem mem_filterUsesOf (huses : ∀ use ∈ uses, use.InBounds ctx)
    (hin : use.InBounds ctx) :
    use ∈ filterUsesOf uses ctx block huses ↔ use ∈ uses ∧ use.getValue ctx hin = block := by
  simp only [filterUsesOf, Std.ExtHashSet.mem_filter]
  by_cases h : use ∈ uses <;> simp [h]

@[simp, grind =]
theorem filterUsesOf_empty (huses : ∀ use ∈ (∅ : Std.ExtHashSet BlockOperandPtr), use.InBounds ctx) :
    filterUsesOf ∅ ctx block huses = ∅ := by
  simp [filterUsesOf]

@[simp, grind =]
theorem filterUsesOf_erase (huses : ∀ use ∈ uses, use.InBounds ctx)
    (herase : ∀ use ∈ uses.erase removed, use.InBounds ctx) :
    filterUsesOf (uses.erase removed) ctx block herase =
      (filterUsesOf uses ctx block huses).erase removed := by
  ext use
  by_cases hin : use.InBounds ctx
  · simp [mem_filterUsesOf, hin, and_assoc, and_left_comm, and_comm]
  · have hn : use ∉ uses := by intro h; exact hin (huses use h)
    simp [filterUsesOf, hn]

@[grind =]
theorem filterUsesOf_insert (huses : ∀ use ∈ uses, use.InBounds ctx)
    (hinsert : ∀ use ∈ uses.insert added, use.InBounds ctx) (hin : added.InBounds ctx) :
    filterUsesOf (uses.insert added) ctx block hinsert =
      if added.getValue ctx hin = block then (filterUsesOf uses ctx block huses).insert added
      else filterUsesOf uses ctx block huses := by
  ext use
  by_cases halloc : use.InBounds ctx
  · by_cases heq : added.getValue ctx hin = block <;>
      simp [heq, mem_filterUsesOf, halloc] <;> grind
  · have hn : use ∉ uses := by intro h; exact halloc (huses use h)
    have hne : use ≠ added := by intro h; subst use; exact halloc hin
    by_cases heq : added.getValue ctx hin = block <;> grind

end BlockOperandPtr
end Veir
