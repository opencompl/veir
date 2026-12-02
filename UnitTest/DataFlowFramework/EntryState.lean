import UnitTest.DataFlowFramework.Helpers

import Veir.Analysis.DataFlow.SparseForwardDataFlowAnalysis

open Veir
open Veir.SparseForwardDataFlowAnalysis

namespace EntryStateTest

/-- Use the explicit bottom constructor as the test domain's least element. -/
private instance : Bot TestDomain where
  bot := .bottom

/-- Use the explicit top constructor as the test domain's greatest element. -/
private instance : Top TestDomain where
  top := .top

/-- Join test values by retaining the greatest bitwidth observed, bounded by top. -/
private instance : Join TestDomain where
  join
    | .bottom, rhs => rhs
    | lhs, .bottom => lhs
    | .top, _ => .top
    | _, .top => .top
    | .value lhs, .value rhs => .value (max lhs rhs)

/-- Register `.test` as a sparse fact containing the test domain. -/
private instance : SparseFactSpec .test TestDomain where
  Metadata := Unit
  payloadEq := rfl

/--
Use an integer value's bitwidth as its entry state.

Returning distinct values for `i8` and `i16` arguments verifies that the hook
receives the target SSA value and IR context rather than applying a fixed state.
-/
private def entryState (value : ValuePtr) (irCtx : WfIRContext OpCode)
    (hv : value.InBounds irCtx.raw) : TestDomain :=
  match (value.getType irCtx.raw hv).val with
  | .integerType type => .value type.bitwidth
  | _ => .bottom

/-- This analysis obtains facts only from `entryState`; operations add no updates. -/
private def transfer
    (op : OperationPtr)
    (_operands : Array TestDomain)
    (irCtx : WfIRContext OpCode) (hop : op.InBounds irCtx.raw) : Array TestDomain :=
  Array.replicate (op.getNumResults irCtx.raw hop) ⊥

/-- Sparse test analysis configured with the type-sensitive entry-state hook. -/
private def customEntryStateAnalysis : DataFlowAnalysis :=
  SparseForwardDataFlowAnalysis.new .test .test transfer (entryState := entryState)

/-- Sparse test analysis using the framework's default top entry state. -/
private def defaultEntryStateAnalysis : DataFlowAnalysis :=
  SparseForwardDataFlowAnalysis.new .test .test transfer

/-- Read the test lattice element attached to an SSA value. -/
private def getElement {bounds : LatticeAnchor → Prop}
    (value : ValuePtr) (dfCtx : DataFlowContext bounds) : TestDomain :=
  SparseFact.getElement .test value dfCtx

/-- Compare one named SSA value's state with the expected test-domain value. -/
private def checkValue {bounds : LatticeAnchor → Prop}
    (name : String)
    (expected : TestDomain)
    {ctx : IRContext OpCode} (recovered : RecoveredNames ctx)
    (dfCtx : DataFlowContext bounds) : MismatchReport := Id.run do
  let some ⟨value, hvalue⟩ := recovered.values[name]?
    | return #[s!"{name}: missing SSA value"]
  let observed := getElement value dfCtx
  if observed = expected then
    return #[]
  else
    return #[s!"{name}: expected {repr expected}, observed {repr observed}"]

/-- Check that an implicit bottom value has no stored sparse fact. -/
private def checkNoFact {bounds : LatticeAnchor → Prop}
    (name : String)
    {ctx : IRContext OpCode} (recovered : RecoveredNames ctx)
    (dfCtx : DataFlowContext bounds) : MismatchReport := Id.run do
  let some ⟨value, hvalue⟩ := recovered.values[name]?
    | return #[s!"{name}: missing SSA value"]
  match dfCtx.getFact? .test (.ValuePtr value) with
  | none => return #[]
  | some _ => return #[s!"{name}: expected no stored fact for bottom"]

/--
Input shared by the custom and default entry-state checks. It exercises both places
where entry-state facts participate in sparse propagation:

* `entryArg` and `forwardedArg` are entry-block arguments whose states cannot yet
  come from call sites.
* `fallbackArg` verifies that the state of `forwardedArg` propagates through a
  valid `cf.br` to a non-entry block argument.
-/
private def testInput := r#""builtin.module"() ({
^module:
  "func.func"() <{function_type = (i8, i16) -> (), sym_name = "entry_state"}> ({
  ^entry(%entryArg : i8, %forwardedArg : i16):
    %implicitBottom = "test.test"() : () -> i32
    "cf.br"(%forwardedArg) [^fallback] : (i16) -> ()
  ^fallback(%fallbackArg : i16):
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()"#

/-- Verify that an analysis can override the default with a type-sensitive entry state. -/
private def testCustomEntryState : String :=
  runWithAnalyses testInput #[customEntryStateAnalysis] fun top dfCtx ctx htop =>
    match recoverNames top ctx testInput with
    | .error err => #[err]
    | .ok recovered =>
      checkValue "entryArg" (.value 8) recovered dfCtx ++
        checkValue "fallbackArg" (.value 16) recovered dfCtx ++
        checkNoFact "implicitBottom" recovered dfCtx

/-- Verify that omitting the entry-state hook conservatively assigns top. -/
private def testDefaultEntryState : String :=
  runWithAnalyses testInput #[defaultEntryStateAnalysis] fun top dfCtx ctx htop =>
    match recoverNames top ctx testInput with
    | .error err => #[err]
    | .ok recovered =>
      checkValue "entryArg" .top recovered dfCtx ++
        checkValue "fallbackArg" .top recovered dfCtx ++
        checkNoFact "implicitBottom" recovered dfCtx

/--
info: "ok"
-/
#guard_msgs in
#eval! testCustomEntryState

/--
info: "ok"
-/
#guard_msgs in
#eval! testDefaultEntryState

end EntryStateTest
