import UnitTest.DataFlowFramework.Helpers

import Veir.Analysis.DominanceAnalysis
import Veir.IR.Dominance
import Veir.Rewriter.WfRewriter.Basic

open Std (HashSet)
open Veir
open Veir.Input

/-- Expected dominance information for one named block in the test harness. -/
private structure ExpectedBlockDominators where
  name : String
  doms : HashSet String
  immediateDom : String

/-- Expected dominance result for one pair of named operations. -/
private structure ExpectedOperationDominance where
  dominator : String
  dominated : String
  dominates : Bool
  properDom : Bool

/--
Whether a block properly dominates itself, which it does exactly when it sits in
a graph region: there is no ordering between points in such a region.
-/
private def selfProperlyDominates (block : BlockPtr) (irCtx : WfIRContext OpCode) : Bool :=
  match block.getParent! irCtx.raw with
  | none => false
  | some region => !region.hasSSADominance irCtx

/--
Compare one expected dominator label against the observed dominance information.

This is the completeness half of the reachable block check: every expected
dominator must be observed.
-/
private def compareExpectedDominator
    (block : BlockPtr)
    (expectedDom : String)
    (recovered : RecoveredNames)
    (expected : ExpectedBlockDominators)
    (domInfo : DominanceInfo)
    (irCtx : WfIRContext OpCode) : MismatchReport := Id.run do
  let some expectedBlock := recovered.blocks[expectedDom]?
    | return #[s!"dominators {expected.name}: missing block label {expectedDom}"]
  let shouldProperlyDom := expectedDom ≠ expected.name || selfProperlyDominates block irCtx
  let mut report := #[]
  if !expectedBlock.dominates block domInfo irCtx then
    report := report.push s!"dominators {expected.name}: missing expected dominator {expectedDom}"
  if expectedBlock.properlyDominates block domInfo irCtx ≠ shouldProperlyDom then
    report := report.push
      s!"dominators {expected.name}: unexpected properlyDominates result for {expectedDom}"
  return report

/--
Compare one observed block label against the expected dominator list.

This is the soundness half of the reachable block check: every observed
dominator must be expected.
-/
private def compareObservedDominator
    (block : BlockPtr)
    (observedName : String)
    (observedBlock : BlockPtr)
    (expected : ExpectedBlockDominators)
    (domInfo : DominanceInfo)
    (irCtx : WfIRContext OpCode) : MismatchReport := Id.run do
  let observedByRelation := observedBlock.dominates block domInfo irCtx
  let observedProperly := observedBlock.properlyDominates block domInfo irCtx
  let mut report := #[]
  let selfProper := selfProperlyDominates block irCtx
  if observedProperly ≠ (observedByRelation && (observedBlock ≠ block || selfProper)) then
    report := report.push
      s!"dominators {expected.name}: dominates/properlyDominates disagree on {observedName}"
  if observedByRelation && !expected.doms.contains observedName then
    report := report.push s!"dominators {expected.name}: unexpected dominator {observedName}"
  if observedProperly &&
      (!expected.doms.contains observedName || (observedName = expected.name && !selfProper)) then
    report := report.push s!"dominators {expected.name}: unexpected proper dominator {observedName}"
  report


/--
Compare `BlockPtr.immediateDominator?` against the expected block label.
-/
private def compareImmediateDominator
    (recovered : RecoveredNames)
    (expected : ExpectedBlockDominators)
    (domInfo : DominanceInfo)
    (_irCtx : WfIRContext OpCode) : MismatchReport := Id.run do
  let some block := recovered.blocks[expected.name]?
    | return #[s!"idom {expected.name}: missing block label"]
  if expected.doms.isEmpty then
    return if (block.immediateDominator? domInfo).isNone then #[]
      else #[s!"idom {expected.name}: unreachable block has an immediate dominator"]
  let some observedIDom := block.immediateDominator? domInfo
    | return #[s!"idom {expected.name}: expected immediate dominator {expected.immediateDom}, observed none"]
  let some expectedIDom := recovered.blocks[expected.immediateDom]?
    | return #[s!"idom {expected.name}: missing block label {expected.immediateDom}"]
  if observedIDom = expectedIDom then
    return #[]
  let observedName :=
    (recovered.blocks.toList.findSome? fun (name, block) =>
      if block = observedIDom then some name else none).getD "none"
  return #[s!"idom {expected.name}: expected {expected.immediateDom}, observed {observedName}"]

/--
Compare the observed dominator information against the
expected dominator information for one reachable block.

This runs both passes of the reachable block check: every expected dominator must
be observed, and every observed dominator must be expected.
-/
private def compareReachableDominators
    (block : BlockPtr)
    (recovered : RecoveredNames)
    (expected : ExpectedBlockDominators)
    (domInfo : DominanceInfo)
    (irCtx : WfIRContext OpCode) : MismatchReport := Id.run do
  let mut report := #[]
  for expectedDom in expected.doms.toArray do
    report := report ++ compareExpectedDominator
      block expectedDom recovered expected domInfo irCtx
  for (observedName, observedBlock) in recovered.blocks.toList do
    report := report ++ compareObservedDominator
      block observedName observedBlock expected domInfo irCtx
  report

/--
Compare the observed dominator information against the
expected dominator information for one named block.

An empty expected dominator set means the block should be unreachable.
-/
private def compareDominators
    (recovered : RecoveredNames)
    (expected : ExpectedBlockDominators)
    (domInfo : DominanceInfo)
    (irCtx : WfIRContext OpCode) : MismatchReport := Id.run do
  let some block := recovered.blocks[expected.name]?
    | return #[s!"dominators {expected.name}: missing block label"]
  let observedReachable := block.isReachable domInfo
  match expected.doms.isEmpty, observedReachable with
  | true, false =>
      return #[]
  | true, true =>
      return #[s!"dominators {expected.name}: expected unreachable block, observed initialized state"]
  | false, false =>
      return #[s!"dominators {expected.name}: expected initialized state, observed unreachable block"]
  | false, true =>
      return compareReachableDominators block recovered expected domInfo irCtx

/--
Compare the observed dominator relation against an expected map keyed by block
label.
-/
private def compareNamedDominators
    (recovered : RecoveredNames)
    (expectations : Array ExpectedBlockDominators)
    (domInfo : DominanceInfo)
    (irCtx : WfIRContext OpCode) : MismatchReport := Id.run do
  let mut report := #[]
  for expected in expectations do
    report := report ++ compareDominators recovered expected domInfo irCtx
    report := report ++ compareImmediateDominator recovered expected domInfo irCtx
  report

/-- Resolve a named SSA value to the operation that defines it. -/
private def getNamedOperation?
    (recovered : RecoveredNames)
    (name : String) : Option OperationPtr := do
  let value ← recovered.values[name]?
  value.definingOp?

/--
Compare one expected operation dominance relation.
-/
private def compareOperationDominance
    (recovered : RecoveredNames)
    (expected : ExpectedOperationDominance)
    (domInfo : DominanceInfo)
    (irCtx : WfIRContext OpCode) : MismatchReport := Id.run do
  let some dominator := getNamedOperation? recovered expected.dominator
    | return #[s!"op dominance {expected.dominator}->{expected.dominated}: missing dominator"]
  let some dominated := getNamedOperation? recovered expected.dominated
    | return #[s!"op dominance {expected.dominator}->{expected.dominated}: missing dominated op"]

  let observedDominates := dominator.dominates dominated domInfo irCtx
  let observedProperly := dominator.properlyDominates dominated domInfo irCtx
  let mut report := #[]
  if observedDominates ≠ expected.dominates then
    report := report.push
      s!"op dominance {expected.dominator}->{expected.dominated}: expected dominates={expected.dominates}, observed {observedDominates}"
  if observedProperly ≠ expected.properDom then
    report := report.push
      s!"op dominance {expected.dominator}->{expected.dominated}: expected properlyDominates={expected.properDom}, observed {observedProperly}"
  if observedProperly && !observedDominates then
    report := report.push
      s!"op dominance {expected.dominator}->{expected.dominated}: properlyDominates without dominates"
  report

/--
Compare the observed operation dominance relation against an expected list keyed
by SSA result names.
-/
private def compareNamedOperationDominance
    (recovered : RecoveredNames)
    (expectations : Array ExpectedOperationDominance)
    (domInfo : DominanceInfo)
    (irCtx : WfIRContext OpCode) : MismatchReport := Id.run do
  let mut report := #[]
  for expected in expectations do
    report := report ++ compareOperationDominance recovered expected domInfo irCtx
  report

namespace DominanceAnalysis

/-- The two kinds of result checked by the dominance test harness. -/
private inductive Expectations where
  | blocks (expected : Array ExpectedBlockDominators)
  | operations (expected : Array ExpectedOperationDominance)

/--
Run the dominance analysis test harness on one MLIR snippet.
-/
private def run
    (mlir : String)
    (expected : Expectations)
    (verifyAfterParse : Bool := true) : String := Id.run do
  match parseSourceString mlir.toUTF8 (verifyAfterParse := verifyAfterParse) with
  | .error err =>
      return s!"parse failed: {err}"
  | .ok (ctx, top, _) =>
    let domInfo := Veir.DominanceAnalysis top ctx
    match recoverNames top ctx mlir with
    | Except.error err =>
        return renderReport #[err]
    | Except.ok recovered =>
        let report :=
          match expected with
          | .blocks expected => compareNamedDominators recovered expected domInfo ctx
          | .operations expected =>
              compareNamedOperationDominance recovered expected domInfo ctx
        return renderReport report

/-
  Test: loop with a backedge
            ┌───┐
            │ 0 │
            └─┬─┘
              │
              │
            ┌─▼─┐
            │ 1 ◄──┐
            └─┬─┘  │
              │    │
              │    │
            ┌─▼─┐  │
            │ 2 ├──┘
            └───┘
-/
def testDomLoop : String :=
  run
    r#""func.func"() <{sym_name = "f", function_type = () -> ()}> ({
^bb0:
  "cf.br"() [^bb1] : () -> ()
^bb1:
  "cf.br"() [^bb2] : () -> ()
^bb2:
  "cf.br"() [^bb1] : () -> ()
}) : () -> ()"#
    (.blocks
    #[ { name := "bb0", doms := { "bb0" },               immediateDom := "bb0" }
     , { name := "bb1", doms := { "bb0", "bb1" },        immediateDom := "bb0" }
     , { name := "bb2", doms := { "bb0", "bb1", "bb2" }, immediateDom := "bb1" }
     ])

/-
  Test: diamond
         ┌───┐
      ┌──┤ 0 ├──┐
      │  └───┘  │
    ┌─▼─┐     ┌─▼─┐
    │ 1 │     │ 2 │
    └─┬─┘     └─┬─┘
      │  ┌───┐  │
      └──► 3 ◄──┘
         └───┘
-/
def testDomDiamond : String :=
  run
    r#""func.func"() <{sym_name = "f", function_type = (i1) -> ()}> ({
^bb0(%cond : i1):
  "cf.cond_br"(%cond) [^bb1, ^bb2]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^bb1:
  "cf.br"() [^bb3] : () -> ()
^bb2:
  "cf.br"() [^bb3] : () -> ()
^bb3:
  "func.return"() : () -> ()
}) : () -> ()"#
    (.blocks
    #[ { name := "bb0", doms := { "bb0" },        immediateDom := "bb0" }
     , { name := "bb1", doms := { "bb0", "bb1" }, immediateDom := "bb0" }
     , { name := "bb2", doms := { "bb0", "bb2" }, immediateDom := "bb0" }
     , { name := "bb3", doms := { "bb0", "bb3" }, immediateDom := "bb0" }
     ])

/-
  Test: straight line
        ┌───┐
        │ 0 │
        └─┬─┘
          │
        ┌─▼─┐
        │ 1 │
        └─┬─┘
          │
        ┌─▼─┐
        │ 2 │
        └─┬─┘
          │
        ┌─▼─┐
        │ 3 │
        └───┘
-/
def testDomLine : String :=
  run
    r#""func.func"() <{sym_name = "f", function_type = () -> ()}> ({
^bb0:
  "cf.br"() [^bb1] : () -> ()
^bb1:
  "cf.br"() [^bb2] : () -> ()
^bb2:
  "cf.br"() [^bb3] : () -> ()
^bb3:
  "func.return"() : () -> ()
}) : () -> ()"#
    (.blocks
    #[ { name := "bb0", doms := { "bb0" },                      immediateDom := "bb0" }
     , { name := "bb1", doms := { "bb0", "bb1" },               immediateDom := "bb0" }
     , { name := "bb2", doms := { "bb0", "bb1", "bb2" },        immediateDom := "bb1" }
     , { name := "bb3", doms := { "bb0", "bb1", "bb2", "bb3" }, immediateDom := "bb2" }
     ])

/-
  Test: entry branches to a while-loop or to an if-statement, then join.
                      ┌───┐
                  ┌───┤ 0 ├───┐
                  │   └───┘   │
                ┌─▼─┐       ┌─▼─┐
              ┌─► 1 │    ┌──┤ 2 ├──┐
              │ └─┬─┘    │  └───┘  │
              │   │    ┌─▼─┐     ┌─▼─┐
              │ ┌─▼─┐  │ 3 │     │ 4 │
              └─┤ 5 │  └─┬─┘     └─┬─┘
                └─┬─┘    │  ┌───┐  │
                  │      └──► 6 ◄──┘
                  │         └─┬─┘
                  │   ┌───┐   │
                  └───► 7 ◄───┘
                      └───┘
-/
def testDomIfLoopIf : String :=
  run
    r#""func.func"() <{sym_name = "f", function_type = (i1) -> ()}> ({
^bb0(%cond : i1):
  "cf.cond_br"(%cond) [^bb1, ^bb2]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^bb1:
  "cf.br"() [^bb5] : () -> ()
^bb2:
  "cf.cond_br"(%cond) [^bb3, ^bb4]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^bb3:
  "cf.br"() [^bb6] : () -> ()
^bb4:
  "cf.br"() [^bb6] : () -> ()
^bb5:
  "cf.cond_br"(%cond) [^bb1, ^bb7]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^bb6:
  "cf.br"() [^bb7] : () -> ()
^bb7:
  "func.return"() : () -> ()
}) : () -> ()"#
    (.blocks
    #[ { name := "bb0", doms := { "bb0" },               immediateDom := "bb0" }
     , { name := "bb1", doms := { "bb0", "bb1" },        immediateDom := "bb0" }
     , { name := "bb2", doms := { "bb0", "bb2" },        immediateDom := "bb0" }
     , { name := "bb3", doms := { "bb0", "bb2", "bb3" }, immediateDom := "bb2" }
     , { name := "bb4", doms := { "bb0", "bb2", "bb4" }, immediateDom := "bb2" }
     , { name := "bb5", doms := { "bb0", "bb1", "bb5" }, immediateDom := "bb1" }
     , { name := "bb6", doms := { "bb0", "bb2", "bb6" }, immediateDom := "bb2" }
     , { name := "bb7", doms := { "bb0", "bb7" },        immediateDom := "bb0" }
     ])

/-
  Test: nested sibling regions inside the same outer block.

          ┌───────────────┐
          │ ┌───┐   ┌───┐ │
          │ │ 1 │ 0 │ 2 │ │
          │ └───┘   └───┘ │
          └───────────────┘

  The outer block dominates both nested entry blocks, but sibling nested blocks
  do not dominate each other.
-/
def testDomNestedRegions : String :=
  run r#""builtin.module"() ({
^bb0:
  "test.test"() ({
  ^bb1:
    "test.test"() : () -> ()
  }) : () -> ()
  "test.test"() ({
  ^bb2:
    "test.test"() : () -> ()
  }) : () -> ()
}) : () -> ()"#
    (.blocks
    #[ { name := "bb0", doms := { "bb0" },        immediateDom := "bb0" }
     , { name := "bb1", doms := { "bb0", "bb1" }, immediateDom := "bb1" }
     , { name := "bb2", doms := { "bb0", "bb2" }, immediateDom := "bb2" }
     ])

/-
  Test: diamond, nested region inside the join block.
            ┌───┐
        ┌───┤ 0 ├───┐
        │   └───┘   │
      ┌─▼─┐       ┌─▼─┐
      │ 1 │       │ 2 │
      └─┬─┘       └─┬─┘
        │ ┌───────┐ │
        │ │   3   │ │
        │ │ ┌───┐ │ │
        └─► │ 4 │ ◄─┘
          │ └───┘ │
          └───────┘
-/
def testDomDiamondNestedJoin : String :=
  run r#""func.func"() <{sym_name = "f", function_type = (i1) -> ()}> ({
^bb0(%cond : i1):
  "cf.cond_br"(%cond) [^bb1, ^bb2]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^bb1:
  "cf.br"() [^bb3] : () -> ()
^bb2:
  "cf.br"() [^bb3] : () -> ()
^bb3:
  "test.test"() ({
^bb4:
    "test.test"() : () -> ()
  }) : () -> ()
  "func.return"() : () -> ()
}) : () -> ()"#
    (.blocks
    #[ { name := "bb0", doms := { "bb0" },               immediateDom := "bb0" }
     , { name := "bb1", doms := { "bb0", "bb1" },        immediateDom := "bb0" }
     , { name := "bb2", doms := { "bb0", "bb2" },        immediateDom := "bb0" }
     , { name := "bb3", doms := { "bb0", "bb3" },        immediateDom := "bb0" }
     , { name := "bb4", doms := { "bb0", "bb3", "bb4" }, immediateDom := "bb4" }
     ])

/-
  Test: two levels of nesting.
        ┌───────────┐
        │     0     │
        │ ┌───────┐ │
        │ │   1   │ │
        │ │ ┌───┐ │ │
        │ │ │ 2 │ │ │
        │ │ └───┘ │ │
        │ └───────┘ │
        └───────────┘
-/
def testDomTwoLevelNested : String :=
  run r#""builtin.module"() ({
^bb0:
  "test.test"() : () -> ()
  "test.test"() ({
^bb1:
    "test.test"() : () -> ()
    "test.test"() ({
^bb2:
      "test.test"() : () -> ()
    }) : () -> ()
  }) : () -> ()
}) : () -> ()"#
    (.blocks
    #[ { name := "bb0", doms := { "bb0" },               immediateDom := "bb0" }
     , { name := "bb1", doms := { "bb0", "bb1" },        immediateDom := "bb1" }
     , { name := "bb2", doms := { "bb0", "bb1", "bb2" }, immediateDom := "bb2" }
     ])
/-
  Test: Diamond with a loop
  ┌────────┐
  │      ┌─▼─┐
  │   ┌──┤ 0 ├──┐
  │   │  └───┘  │
  │ ┌─▼─┐     ┌─▼─┐
  │ │ 1 │     │ 2 ├──┐
  │ └─┬─┘     └─┬─┘  │
  │   │  ┌───┐  │  ┌─▼─┐
  │   └──► 3 ◄──┘  │ 4 │
  │      └─┬─┘     └───┘
  └────────┘
-/
def testDomDiamondLoop: String :=
  run r#""func.func"() <{sym_name = "f", function_type = (i1) -> ()}> ({
^entry(%cond : i1):
  "cf.br"() [^bb0] : () -> ()
^bb0:
  "cf.cond_br"(%cond) [^bb1, ^bb2]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^bb1:
  "cf.br"() [^bb3] : () -> ()
^bb2:
  "cf.cond_br"(%cond) [^bb3, ^bb4]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^bb3:
  "cf.br"() [^bb0] : () -> ()
^bb4:
  "func.return"() : () -> ()
}) : () -> ()"#
    (.blocks
    #[ { name := "entry", doms := { "entry" },                      immediateDom := "entry" }
     , { name := "bb0",   doms := { "entry", "bb0" },               immediateDom := "entry" }
     , { name := "bb1",   doms := { "entry", "bb0", "bb1" },        immediateDom := "bb0" }
     , { name := "bb2",   doms := { "entry", "bb0", "bb2" },        immediateDom := "bb0" }
     , { name := "bb3",   doms := { "entry", "bb0", "bb3" },        immediateDom := "bb0" }
     , { name := "bb4",   doms := { "entry", "bb0", "bb2", "bb4" }, immediateDom := "bb2" }
     ])

/-
  Test: changing an ancestor in an immediate dominator chain revisits every
  computation that read that ancestor.
-/
def testDomAncestorUpdate : String :=
  run r#""func.func"() <{sym_name = "f", function_type = (i1, i1, i1) -> ()}> ({
^entry(%a : i1, %b : i1, %c : i1):
  "cf.cond_br"(%a, %a) [^left, ^def] <{operandSegmentSizes = array<i32: 1, 0, 1>}> : (i1, i1) -> ()
^left:
  "cf.br"() [^join] : () -> ()
^def(%v : i1):
  "cf.br"() [^use] : () -> ()
^mid(%unused : i1):
  "cf.br"() [^tail] : () -> ()
^use:
  "cf.br"(%v) [^mid] : (i1) -> ()
^join:
  "cf.cond_br"(%b, %a) [^mid, ^left] <{operandSegmentSizes = array<i32: 1, 1, 0>}> : (i1, i1) -> ()
^tail:
  "cf.cond_br"(%c) [^join, ^use] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
}) : () -> ()"#
    (.blocks
    #[ { name := "entry", doms := { "entry" },                immediateDom := "entry" }
     , { name := "left",  doms := { "entry", "left" },        immediateDom := "entry" }
     , { name := "def",   doms := { "entry", "def" },         immediateDom := "entry" }
     , { name := "mid",   doms := { "entry", "mid" },         immediateDom := "entry" }
     , { name := "use",   doms := { "entry", "use" },         immediateDom := "entry" }
     , { name := "join",  doms := { "entry", "join" },        immediateDom := "entry" }
     , { name := "tail",  doms := { "entry", "mid", "tail" }, immediateDom := "mid" }
     ])
    (verifyAfterParse := false)

/-
  Test: operation dominance across nested regions
-/
def testOpDomNestedRegions : String :=
  run r#""builtin.module"() ({
^bb0:
  %outer = "test.test"() ({
  ^bb1:
    %inner = "test.test"() : () -> i32
  }) : () -> i32
  %otherOuter = "test.test"() ({
  ^bb2:
    %siblingInner = "test.test"() : () -> i32
  }) : () -> i32
}) : () -> ()"#
    (.operations
    #[ { dominator := "outer",      dominated := "outer",        dominates := true,  properDom := true  }
     , { dominator := "outer",      dominated := "inner",        dominates := true,  properDom := true  }
     , { dominator := "outer",      dominated := "otherOuter",   dominates := true,  properDom := true  }
     , { dominator := "outer",      dominated := "siblingInner", dominates := true,  properDom := true  }
     , { dominator := "inner",      dominated := "siblingInner", dominates := false, properDom := false }
     , { dominator := "otherOuter", dominated := "inner",        dominates := true,  properDom := true  }
     , { dominator := "otherOuter", dominated := "siblingInner", dominates := true,  properDom := true  }
     ])

/-
  Test: two levels of nested operation dominance.
-/
def testOpDomTwoLevelNested : String :=
  run r#""builtin.module"() ({
^bb0:
  %top = "test.test"() ({
  ^bb1:
    %middle = "test.test"() ({
    ^bb2:
      %leaf = "test.test"() : () -> i32
    }) : () -> i32
  }) : () -> i32
}) : () -> ()"#
    (.operations
    #[ { dominator := "top",    dominated := "middle", dominates := true, properDom := true  }
     , { dominator := "top",    dominated := "leaf",   dominates := true, properDom := true  }
     , { dominator := "middle", dominated := "leaf",   dominates := true, properDom := true  }
     , { dominator := "leaf",   dominated := "leaf",   dominates := true, properDom := true  }
     ])

/-
  Test: operation dominance across two blocks in the same nested function region.
-/
def testOpDomSameRegionTwoBlocks : String :=
  run r#""builtin.module"() ({
^bb0:
  %outer = "test.test"() ({
  ^nested:
    "func.func"() <{sym_name = "f", function_type = () -> ()}> ({
    ^bb1:
      %entry = "test.test"() : () -> i32
      "cf.br"() [^bb2] : () -> ()
    ^bb2:
      %exit = "test.test"() : () -> i32
      "func.return"() : () -> ()
    }) : () -> ()
  }) : () -> i32
}) : () -> ()"#
    (.operations
    #[ { dominator := "entry", dominated := "entry", dominates := true,  properDom := false }
     , { dominator := "entry", dominated := "exit",  dominates := true,  properDom := true  }
     , { dominator := "exit",  dominated := "entry", dominates := false, properDom := false }
     , { dominator := "outer", dominated := "entry", dominates := true,  properDom := true  }
     , { dominator := "outer", dominated := "exit",  dominates := true,  properDom := true  }
     ])

/-
  Test: an operation in the entry block properly dominates an operation in an
  unreachable block, which has no immediate dominator. The reverse is false,
  and an operation in the unreachable block dominates itself only non-properly.
-/
def testOpDomUnreachableBlock : String :=
  run r#""func.func"() <{sym_name = "f", function_type = () -> ()}> ({
^bb0:
  %entry = "test.test"() : () -> i32
  "func.return"() : () -> ()
^bb1:
  %dead = "test.test"() : () -> i32
  "func.return"() : () -> ()
}) : () -> ()"#
    (.operations
    #[ { dominator := "entry", dominated := "dead",  dominates := true,  properDom := true  }
     , { dominator := "dead",  dominated := "entry", dominates := false, properDom := false }
     , { dominator := "dead",  dominated := "dead",  dominates := true,  properDom := false }
     ])

/-
  Test: dominance information remains usable after deleting the first operation of an
  intermediate block without changing the CFG.
-/
def testDomAfterFirstOpErasure : String :=
  let mlir := r#""func.func"() <{sym_name = "f", function_type = () -> ()}> ({
^bb0:
  %dominator = "test.test"() : () -> i32
  "cf.br"() [^bb1] : () -> ()
^bb1:
  %erased = "test.test"() : () -> i32
  "cf.br"() [^bb2] : () -> ()
^bb2:
  %dominated = "test.test"() : () -> i32
  "func.return"() : () -> ()
}) : () -> ()"#
  Id.run do
    match parseSourceString mlir.toUTF8 with
    | .error err =>
        return s!"parse failed: {err}"
    | .ok (ctx, top, _) =>
      let domInfo := Veir.DominanceAnalysis top ctx
      let .ok recovered := recoverNames top ctx mlir
        | return renderReport #["failed to recover names"]
      let some dominator := getNamedOperation? recovered "dominator"
        | return renderReport #["missing dominator operation"]
      let some erased := getNamedOperation? recovered "erased"
        | return renderReport #["missing operation to erase"]
      let some dominated := getNamedOperation? recovered "dominated"
        | return renderReport #["missing dominated operation"]
      let some entryBlock := recovered.blocks["bb0"]?
        | return renderReport #["missing entry block"]
      let some middleBlock := recovered.blocks["bb1"]?
        | return renderReport #["missing intermediate block"]

      let newCtx := WfRewriter.eraseOp! ctx erased
      let mut report := #[]
      if !dominator.properlyDominates dominated domInfo newCtx then
        report := report.push
          "operation dominance was invalidated by erasing the first op of a block"
      if middleBlock.immediateDominator? domInfo ≠ some entryBlock then
        report := report.push "intermediate block lost its immediate dominator"
      return renderReport report

/-
  Test: the verifier's use check orders two operations of the same block by the
  positions it is given, instead of walking the block. `%def` dominates its use
  at the actual positions, and no longer does once the two positions are
  swapped.
-/
def testUseDomSameBlockPositions : String :=
  let mlir := r#""builtin.module"() ({
^bb0:
  "func.func"() <{function_type = () -> (), sym_name = "f"}> ({
  ^bb1:
    %def = "test.test"() : () -> i32
    %use = "test.test"(%def) : (i32) -> i32
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()"#
  Id.run do
    match parseSourceString mlir.toUTF8 with
    | .error err =>
        return s!"parse failed: {err}"
    | .ok (ctx, top, _) =>
      let domInfo := Veir.DominanceAnalysis top ctx
      let .ok recovered := recoverNames top ctx mlir
        | return renderReport #["failed to recover names"]
      let some value := recovered.values["def"]?
        | return renderReport #["missing defined value"]
      let some defOp := getNamedOperation? recovered "def"
        | return renderReport #["missing defining operation"]
      let some useOp := getNamedOperation? recovered "use"
        | return renderReport #["missing using operation"]

      let positions := ctx.opPositions
      let swapped :=
        (positions.insert defOp positions[useOp]!).insert useOp positions[defOp]!
      let mut report := #[]
      if !value.properlyDominatesUse useOp domInfo positions ctx then
        report := report.push "a value does not dominate a later use in its block"
      if value.properlyDominatesUse useOp domInfo swapped ctx then
        report := report.push "same-block order did not come from the positions"
      return renderReport report

/--
An irreducible CFG where changing an ancestor's immediate dominator must
trigger another full sweep. With successor-only worklist propagation, bb2
incorrectly retains bb4 as its immediate dominator: bb3's chain changes when
bb5's immediate dominator changes, but bb3's own immediate dominator does not.
-/
def testDomIrreducibleAncestorChange : String :=
  run r#""func.func"() <{sym_name = "f", function_type = (i1) -> ()}> ({
^bb0(%cond : i1):
  "cf.cond_br"(%cond) [^bb1, ^bb4]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^bb1:
  "cf.br"() [^bb5] : () -> ()
^bb2:
  "cf.br"() [^bb1] : () -> ()
^bb3:
  "cf.cond_br"(%cond) [^bb2, ^bb4]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^bb4:
  "cf.cond_br"(%cond) [^bb2, ^bb5]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^bb5:
  "cf.cond_br"(%cond) [^bb3, ^bb5]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
}) : () -> ()"#
    (.blocks
    #[ { name := "bb0", doms := { "bb0" },               immediateDom := "bb0" }
     , { name := "bb1", doms := { "bb0", "bb1" },        immediateDom := "bb0" }
     , { name := "bb2", doms := { "bb0", "bb2" },        immediateDom := "bb0" }
     , { name := "bb3", doms := { "bb0", "bb5", "bb3" }, immediateDom := "bb5" }
     , { name := "bb4", doms := { "bb0", "bb4" },        immediateDom := "bb0" }
     , { name := "bb5", doms := { "bb0", "bb5" },        immediateDom := "bb0" }
     ])

/-- Ignore unreachable predecessors, including a dead cycle, and handle repeated edges. -/
def testDomUnreachablePredecessors : String :=
  run r#""func.func"() <{sym_name = "f", function_type = (i1) -> ()}> ({
^entry(%cond : i1):
  "cf.br"() [^live] : () -> ()
^dead:
  "cf.cond_br"(%cond) [^dead, ^join]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^join:
  "func.return"() : () -> ()
^live:
  "cf.cond_br"(%cond) [^join, ^join]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
}) : () -> ()"#
    (.blocks
    #[ { name := "entry", doms := { "entry" },                 immediateDom := "entry" }
     , { name := "dead",  doms := {},                          immediateDom := "" }
     , { name := "live",  doms := { "entry", "live" },         immediateDom := "entry" }
     , { name := "join",  doms := { "entry", "live", "join" }, immediateDom := "live" }
     ])

/-- Empty regions produce no block dominance entries. -/
def testDomEmptyRegion : String := Id.run do
  let mlir := r#""func.func"() <{sym_name = "f", function_type = () -> ()}> ({}) : () -> ()"#
  match parseSourceString mlir.toUTF8 with
  | .error err =>
      return s!"parse failed: {err}"
  | .ok (ctx, top, _) =>
      let domInfo := Veir.DominanceAnalysis top ctx
      return if domInfo.blocks.isEmpty then renderReport #[]
        else renderReport #["empty region has a block dominance entry"]

/-- Check immediate dominators and reverse postorder in a long chain of self-loops. -/
def testDomSelfLoopChain : String := Id.run do
  let count := 256
  let mut lines := #[
    "\"func.func\"() <{sym_name = \"f\", function_type = (i1) -> ()}> ({",
    "^bb0(%cond : i1):",
    "  \"cf.br\"() [^bb1] : () -> ()"]
  for offset in [:count - 1] do
    let block := count - 1 - offset
    lines := lines.push s!"^bb{block}:"
    if block = count - 1 then
      lines := lines.push "  \"func.return\"() : () -> ()"
    else
      lines := lines.push
        (s!"  \"cf.cond_br\"(%cond) [^bb{block}, ^bb{block + 1}] " ++
          "<{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()")
  let mlir := String.intercalate "\n" (lines.push "}) : () -> ()").toList
  match parseSourceString mlir.toUTF8 with
  | .error err =>
      return s!"parse failed: {err}"
  | .ok (ctx, top, _) =>
      let domInfo := Veir.DominanceAnalysis top ctx
      let .ok recovered := recoverNames top ctx mlir
        | return renderReport #["failed to recover names"]
      let mut report := #[]
      for block in [:count] do
        let some blockPtr := recovered.blocks[s!"bb{block}"]?
          | return renderReport #[s!"missing block bb{block}"]
        let some expectedIDom := recovered.blocks[s!"bb{block - 1}"]?
          | return renderReport #[s!"missing block bb{block - 1}"]
        if blockPtr.immediateDominator? domInfo ≠ some expectedIDom then
          report := report.push s!"idom bb{block}: expected bb{block - 1}"
        let expectedNext := recovered.blocks[s!"bb{block + 1}"]?
        let observedNext := (domInfo.get? blockPtr).bind (·.nextInReversePostOrder)
        if observedNext ≠ expectedNext then
          report := report.push s!"unexpected reverse-postorder successor for bb{block}"
      return renderReport report
/--
info: "ok"
-/
#guard_msgs in
#eval! testDomLoop

/--
info: "ok"
-/
#guard_msgs in
#eval! testDomDiamond

/--
info: "ok"
-/
#guard_msgs in
#eval! testDomLine

/--
info: "ok"
-/
#guard_msgs in
#eval! testDomIfLoopIf

/--
info: "ok"
-/
#guard_msgs in
#eval! testDomNestedRegions

/--
info: "ok"
-/
#guard_msgs in
#eval! testDomDiamondNestedJoin

/--
info: "ok"
-/
#guard_msgs in
#eval! testDomTwoLevelNested

/--
info: "ok"
-/
#guard_msgs in
#eval! testDomDiamondLoop

/--
info: "ok"
-/
#guard_msgs in
#eval! testDomAncestorUpdate

/--
info: "ok"
-/
#guard_msgs in
#eval! testOpDomNestedRegions

/--
info: "ok"
-/
#guard_msgs in
#eval! testOpDomTwoLevelNested

/--
info: "ok"
-/
#guard_msgs in
#eval! testOpDomSameRegionTwoBlocks

/--
info: "ok"
-/
#guard_msgs in
#eval! testOpDomUnreachableBlock

/--
info: "ok"
-/
#guard_msgs in
#eval! testDomAfterFirstOpErasure

/--
info: "ok"
-/
#guard_msgs in
#eval! testUseDomSameBlockPositions

/-- info: "ok" -/
#guard_msgs in
#eval! testDomIrreducibleAncestorChange

/-- info: "ok" -/
#guard_msgs in
#eval! testDomUnreachablePredecessors

/-- info: "ok" -/
#guard_msgs in
#eval! testDomEmptyRegion

/-- info: "ok" -/
#guard_msgs in
#eval! testDomSelfLoopChain

end DominanceAnalysis
