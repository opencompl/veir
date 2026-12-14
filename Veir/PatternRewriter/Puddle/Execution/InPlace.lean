module

public import Veir.PatternRewriter.Puddle.Execution.Optimized
import all Veir.PatternRewriter.Puddle.Execution.Retag
import all Veir.PatternRewriter.Puddle.Execution.Optimized
import all Veir.PatternRewriter.Puddle.Execution.Optimized.Apply
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.IR.Basic

/-! In-place lowering for single-producer scoped Puddle rules. -/

namespace Veir.Puddle.Scoped.Many

open Optimized

/-- A merged matcher preserves the incoming action flag on a miss. -/
public abbrev Step := InPlace.Step true

open InPlace

private def proposal (hit : Hit) (ctx : IRContext OpCode) (o : OperationPtr) :
    Option Single.Producer := do
  let read ← hit.exec.preview
  let p ← read.val hit.env
  if Fits p ctx o then some p else none

@[noinline] private def evalTree (tree : Decision) (ctx : IRContext OpCode)
    (o : OperationPtr) (root : Veir.Operation OpCode) := tree.evalAt ctx o root

@[inline] private def RootIndex.select {slots} (idx : RootIndex slots) (ctx : IRContext OpCode)
    (o : OperationPtr) : Option Hit :=
  let root := o.get! ctx
  match idx.lookup root.opType with
  | none => none
  | some tree => evalTree tree ctx o root

@[noinline] private def runHit (hit : Hit) (rw : PatternRewriter OpCode)
    (o : OperationPtr) (h : o.InBounds rw.ctx.raw) : Option (PatternRewriter OpCode) :=
  match proposal hit rw.ctx.raw o with
  | none => Apply.commit (o.getNumResults! rw.ctx.raw) hit rw o
  | some p => some (updateRoot rw o h p)

@[inline] public def RootIndex.runInPlace {slots} (idx : RootIndex slots) :
    RewritePattern OpCode := fun rw o h =>
  match idx.select rw.ctx.raw o with
  | none => some rw
  | some hit => runHit hit rw o h

private theorem proposed (hit : Hit) (ctx : WfIRContext OpCode) (o : OperationPtr)
    (p : Single.Producer) (hp : proposal hit ctx.raw o = some p) :
    Fits p ctx.raw o ∧ hit.exec.rewrite ctx hit.env = p.materialize ctx := by
  simp only [proposal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨read, _, q, hq, he⟩ := hp
  split at he
  · cases he
    exact ⟨by assumption, read.property hit.env _ hq ctx⟩
  · contradiction

private theorem original {slots} (idx : RootIndex slots) (rw : PatternRewriter OpCode)
    (o : OperationPtr) (h : o.InBounds rw.ctx.raw) :
    idx.run rw o h = match idx.select rw.ctx.raw o with
      | none => some rw
      | some hit => Apply.commit (o.getNumResults! rw.ctx.raw) hit rw o := by
  simp only [RootIndex.run, RootIndex.select]
  cases idx.lookup (o.get! rw.ctx.raw).opType <;> rfl

public theorem inPlace_correct (ps : List PatternDef) (cfg : Config) (slots : RootSlots)
    (rw : PatternRewriter OpCode) (o : OperationPtr) (h : o.InBounds rw.ctx.raw) :
    Step (ordered (ps.map PatternDef.lower)) rw o h
      (((compileFused ps cfg).toDense slots).runInPlace rw o h) := by
  let idx := (compileFused ps cfg).toDense slots
  have ref : finish rw.ctx (idx.select rw.ctx.raw o) = ordered (ps.map PatternDef.lower) rw.ctx o := by
    rw [← fused_interpret_eq ps cfg]
    simp only [idx, RootIndex.select, lookup_eq (compileFused ps cfg).index slots,
      Index.interpret, Index.select]
    rfl
  have fallback : Step (ordered (ps.map PatternDef.lower)) rw o h (idx.run rw o h) := by
    rw [Fused.toDense_eq, fused_eq]
    exact .ordinary
  rw [original] at fallback
  change Step _ _ _ _ (idx.runInPlace rw o h)
  unfold RootIndex.runInPlace
  cases sel : idx.select rw.ctx.raw o with
  | none => rw [sel] at fallback; exact fallback
  | some hit =>
    rw [sel] at fallback ref
    simp only [runHit]
    cases hp : proposal hit rw.ctx.raw o with
    | none => exact fallback
    | some p =>
      have ⟨fits, emitted⟩ := proposed hit rw.ctx o p hp
      apply InPlace.update_correct rw o h p fits
      rw [← ref]
      simp only [finish, emitted]

end Veir.Puddle.Scoped.Many
