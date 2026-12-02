module

public import Veir.Dominance.Basic
public import Veir.IR.Dominance

-- TODO: Remove these and make `_eq` definitions
import all Veir.Dominance.Basic
import all Veir.IR.Dominance
import all Veir.IR.Basic

open Veir

theorem getFirstOp_some (bb : BlockPtr) (ctx : WfIRContext OpCode) :
    bb.getFirstOp! ctx.raw = some op → op.getParent! ctx.raw = bb := by
  intro h
  obtain ⟨array, hChain⟩ := ctx.wellFormed.opChain bb (BlockPtr.inBounds_of_getFirstOp!_eq_some h)
  apply hChain.opParent
  replace h := hChain.first.symm.trans h
  exact Array.mem_of_getElem? h

theorem getFirstOp_some_eq (bb₁ bb₂ : BlockPtr) (ctx : WfIRContext OpCode) :
    bb₁.getFirstOp! ctx.raw = some op ∧ bb₂.getFirstOp! ctx.raw = some op → bb₁ = bb₂ := by
  intro ⟨h₁, h₂⟩
  replace h₁ := getFirstOp_some bb₁ ctx h₁
  replace h₂ := getFirstOp_some bb₂ ctx h₂
  rw [h₁] at h₂
  injections

theorem insertPointStart_eq (bb₁ bb₂ : BlockPtr) (ctx : WfIRContext OpCode) :
    InsertPoint.atStart! bb₁ ctx.raw = InsertPoint.atStart! bb₂ ctx.raw ↔ bb₁ = bb₂ := by
  constructor
  · intro h
    simp only [InsertPoint.atStart!_eq] at h
    cases h₁ : bb₁.getFirstOp! ctx.raw <;> cases h₂ : bb₂.getFirstOp! ctx.raw <;> simp only [h₁, h₂] at h <;> injections
    subst_eqs
    apply getFirstOp_some_eq bb₁ bb₂ ctx
    constructor <;> assumption
  · intro h
    rw [h]
