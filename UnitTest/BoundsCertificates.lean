import Veir

open Veir

-- Classical decisions needed by specifications cannot become runtime allocation checks.
/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'proofPropDecidable', which is 'noncomputable'
-/
#guard_msgs in
private def allocationDecision (ctx : IRContext OpCode) (op : OperationPtr) : Bool :=
  decide (op.InBounds ctx)

-- Ignore the generic, noncomputable instance used only by logical specifications.
-- Any allocation-specific executable instance must still make this test fail.
attribute [-instance] Veir.proofPropDecidable

-- Allocation predicates must not regain executable decision procedures.
example (_ctx : IRContext OpCode) :
    (∀ _ : OperationPtr, True) ∧
    (∀ _ : BlockPtr, True) ∧
    (∀ _ : RegionPtr, True) ∧
    (∀ _ : OpResultPtr, True) ∧
    (∀ _ : OpOperandPtr, True) ∧
    (∀ _ : BlockOperandPtr, True) ∧
    (∀ _ : BlockArgumentPtr, True) ∧
    (∀ _ : ValuePtr, True) ∧
    (∀ _ : OpOperandPtrPtr, True) ∧
    (∀ _ : BlockOperandPtrPtr, True) ∧
    (∀ _ : GenericPtr, True) ∧
    (∀ _ : InsertPoint, True) ∧
    (∀ _ : BlockInsertPoint, True) := by
  repeat' apply And.intro
  all_goals intro ptr
  all_goals fail_if_success have _ : Decidable (ptr.InBounds _ctx) := inferInstance
  all_goals trivial

-- The allocator's erased invariant supplies freshness without looking up a key.
example (ctx : IRContext OpCode) : ¬ (OperationPtr.mk ctx.nextID).InBounds ctx := by
  intro h
  have hlt := OperationPtr.id_lt_nextID h
  simp at hlt

example (ctx : IRContext OpCode) : ¬ (BlockPtr.mk ctx.nextID).InBounds ctx := by
  intro h
  have hlt := BlockPtr.id_lt_nextID h
  simp at hlt

example (ctx : IRContext OpCode) : ¬ (RegionPtr.mk ctx.nextID).InBounds ctx := by
  intro h
  have hlt := RegionPtr.id_lt_nextID h
  simp at hlt
