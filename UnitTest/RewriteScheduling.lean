module

import all Veir.Benchmarks
import all Veir.Rewriter.WfRewriter.Basic
import all Veir.Input
meta import Veir.Input
meta import Veir.Benchmarks

open Veir Veir.Benchmarks Veir.Benchmarks.Custom

namespace RewriteScheduling

private def drain (fuel : Nat) (worklist : PatternRewriter.Worklist) : Option (List Nat) :=
  match fuel with
  | 0 => if worklist.isEmpty then some [] else none
  | n + 1 =>
    match worklist.pop with
    | (none, rest) => if rest.isEmpty then some [] else none
    | (some op, rest) => (op.id :: ·) <$> drain n rest

private def ptr (id : Nat) : OperationPtr := ⟨id⟩

private def worklistChecks : Bool :=
  drain 10 .empty == some [] &&
  drain 10 (((PatternRewriter.Worklist.empty.push (ptr 1)).push (ptr 2)).push (ptr 3)) == some [3, 2, 1] &&
  drain 10 (((PatternRewriter.Worklist.empty.push (ptr 1)).push (ptr 2)).push (ptr 1)) == some [2, 1] &&
  drain 10 ((((PatternRewriter.Worklist.empty.push (ptr 1)).push (ptr 2)).push (ptr 3)).remove (ptr 2)) == some [3, 1] &&
  drain 10 (((((PatternRewriter.Worklist.empty.push (ptr 1)).push (ptr 2)).push (ptr 3)).remove (ptr 2)).remove (ptr 3)) == some [1] &&
  drain 10 ((PatternRewriter.Worklist.empty.push (ptr 1)).remove (ptr 4)) == some [1]

#guard drain 10 .empty == some []
#guard drain 10 (((PatternRewriter.Worklist.empty.push (ptr 1)).push (ptr 2)).push (ptr 3)) == some [3, 2, 1]
#guard drain 10 (((PatternRewriter.Worklist.empty.push (ptr 1)).push (ptr 2)).push (ptr 1)) == some [2, 1]
#guard drain 10 ((((PatternRewriter.Worklist.empty.push (ptr 1)).push (ptr 2)).push (ptr 3)).remove (ptr 2)) == some [3, 1]
#guard drain 10 (((((PatternRewriter.Worklist.empty.push (ptr 1)).push (ptr 2)).push (ptr 3)).remove (ptr 2)).remove (ptr 3)) == some [1]
#guard drain 10 ((PatternRewriter.Worklist.empty.push (ptr 1)).remove (ptr 4)) == some [1]

/-- Deleting a future original must skip it; encountering a detached original would fail. -/
private def eraseNextImpl : RawPattern := fun ctx op hop => do
  if (op.getParent ctx.raw hop).isNone then none
  else
    rlet some next := op.getNextOp ctx.raw hop | return ⟨ctx, []⟩
    have hn : next.InBounds ctx.raw := by grind
    if next.getOpType ctx.raw hn = .builtin .module then return ⟨ctx, []⟩
    if hregions : next.getNumRegions ctx.raw hn = 0 then
      if huses : !next.hasUses ctx.raw hn then
        return ⟨WfRewriter.eraseOp ctx next (fun _ => hregions) (fun _ => huses) hn, [next]⟩
      else none
    else none

private def eraseNext : Pattern where
  run := eraseNextImpl
  preservesModule := by
    intro ctx op hop output root hRoot hRun
    have hModule : root.getOpType ctx.raw hRoot.inBounds = .builtin .module :=
      (OperationPtr.getOpType!_eq_getOpType hRoot.inBounds).symm.trans hRoot.opcode
    rcases output with ⟨output, erased⟩
    simp only [eraseNextImpl] at hRun
    repeat (any_goals split at hRun)
    all_goals try simp only [Option.pure_apply, Option.some.injEq, Result.mk.injEq] at hRun
    all_goals
      read_bounds
      read_conditions
      grind (gen := 20) only [ModuleRoot.afterErase]
  preservesLive := by
    intro ctx op hop output hRun candidate hin hLive
    rcases output with ⟨output, erased⟩
    simp only [eraseNextImpl] at hRun
    repeat (any_goals split at hRun)
    all_goals try simp only [Option.pure_apply, Option.some.injEq, Result.mk.injEq] at hRun
    all_goals
      read_bounds
      read_conditions
      grind only [List.mem_cons, List.not_mem_nil, WfRewriter.eraseOp_operation_inBounds]

/-- Insertions must not extend the original schedule. -/
private def insertBeforeImpl : RawPattern := fun ctx op hop => do
  match hCreate : WfRewriter.createOp ctx Test.test #[] #[] #[] #[] () (some (.before op)) with
  | none => none
  | some (output, _) => return ⟨output, []⟩

private def insertBefore : Pattern where
  run := insertBeforeImpl
  preservesModule := by
    intro ctx op hop output root hRoot hRun
    simp only [insertBeforeImpl] at hRun
    split at hRun <;> try simp_all only [Option.pure_apply, Option.some.injEq]
    all_goals grind only [ModuleRoot.afterCreate]
  preservesLive := by
    intro ctx op hop output hRun candidate hin _
    simp only [insertBeforeImpl] at hRun
    split at hRun <;> try simp_all only [Option.pure_apply, Option.some.injEq]
    all_goals grind only [WfRewriter.createOp_operation_inBounds]

/-- A moved-but-allocated original must also be skipped by the first-block scope check. -/
private def detachNextImpl : RawPattern := fun ctx op hop => do
  if (op.getParent ctx.raw hop).isNone then none
  else
    rlet some next := op.getNextOp ctx.raw hop | return ⟨ctx, []⟩
    have hn : next.InBounds ctx.raw := by grind
    return ⟨WfRewriter.detachOpIfAttached ctx next hn, []⟩

private theorem module_afterDetach {ctx : WfIRContext OpCode} {root op : OperationPtr}
    {hop : op.InBounds ctx.raw} (hRoot : ModuleRoot ctx root) :
    ModuleRoot (WfRewriter.detachOpIfAttached ctx op hop) root := by
  have hout : root.InBounds (WfRewriter.detachOpIfAttached ctx op hop).raw := by
    apply (GenericPtr.iff_operation root).mp
    exact WfRewriter.detachOpIfAttached_inBounds_iff.mpr
      ((GenericPtr.iff_operation root).mpr hRoot.inBounds)
  refine ⟨hout, ?_⟩
  have hcode := OperationPtr.getOpType!_detachOpIfAttached
    (ctx := ctx.raw) (operation := root) (op' := op)
    (hCtx := ctx.wellFormed.inBounds) (hOp := hop)
  exact hcode.trans hRoot.opcode

private def detachNext : Pattern where
  run := detachNextImpl
  preservesModule := by
    intro ctx op hop output root hRoot hRun
    rcases output with ⟨output, erased⟩
    simp only [detachNextImpl] at hRun
    repeat (any_goals split at hRun)
    all_goals simp at hRun
    all_goals obtain ⟨rfl, rfl⟩ := hRun
    all_goals first | exact hRoot | exact module_afterDetach hRoot
  preservesLive := by
    intro ctx op hop output hRun candidate hin _
    rcases output with ⟨output, erased⟩
    simp only [detachNextImpl] at hRun
    repeat (any_goals split at hRun)
    all_goals simp at hRun
    all_goals obtain ⟨rfl, rfl⟩ := hRun
    all_goals first
      | exact hin
      | apply (GenericPtr.iff_operation candidate).mp
        exact WfRewriter.detachOpIfAttached_inBounds_iff.mpr
          ((GenericPtr.iff_operation candidate).mpr hin)

/-- Keep parsing and mutation in a runtime-input scope, rather than caching a parsed context. -/
@[noinline]
private def checkSchedule (mode : Nat) (mlir : String) : Bool := Id.run do
  let .ok ⟨ctx, root, _, hroot⟩ := Veir.Input.parseSourceStringWithBounds mlir.toUTF8
    | return false
  let some before := firstBlockOps ctx root hroot | return false
  let ids := before.map (·.val.id)
  let pattern := if mode = 0 then eraseNext else if mode = 1 then detachNext else insertBefore
  let some output := rewriteForwards ctx root hroot pattern | return false
  let some after := firstBlockOps output.val root output.property | return false
  let finalIDs := after.map (·.val.id)
  if mode < 2 then
    return finalIDs == ids.extract 0 1 ++ ids.extract 2 3
  else
    return finalIDs.size == 2 * ids.size && finalIDs.filter ids.contains == ids

private def fourOperations := r#""builtin.module"() ({
  "test.test"() : () -> ()
  "test.test"() : () -> ()
  "test.test"() : () -> ()
  "test.test"() : () -> ()
}) : () -> ()"#

#guard checkSchedule 0 fourOperations
#guard checkSchedule 1 fourOperations
#guard checkSchedule 2 fourOperations
#guard checkSchedule 2 r#""builtin.module"() ({ ^bb0: }) : () -> ()"#

/-- Also run these ownership-sensitive cases in the freshly linked native test executable. -/
public def passed : Bool :=
  worklistChecks && checkSchedule 0 fourOperations && checkSchedule 1 fourOperations &&
  checkSchedule 2 fourOperations &&
  checkSchedule 2 r#""builtin.module"() ({ ^bb0: }) : () -> ()"#

#guard passed

end RewriteScheduling
