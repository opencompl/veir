module

public import Std.Data.HashSet
import Std.Data.DHashMap.Lemmas
public import Veir.Analysis.DataFlow.Facts
public import Veir.IR.WellFormed

open Std (DHashMap HashMap HashSet)

public section

namespace Veir

/-!
# Dataflow framework 
-/

/--
The solver state containing all dataflow facts and the worklist of program points 
to call transfer functions on.
-/
structure DataFlowContext (bounds : LatticeAnchor → Prop := fun _ => True) where
  lattice : DHashMap FactKey (Fact ·.kind)
  registeredAnalyses : HashSet AnalysisKind
  workList : WorkList (fun point => bounds (.InsertPoint point))
  factsIn : ∀ key fact, lattice.get? key = some fact →
    bounds key.anchor ∧ Fact.DependentsIn (fun point => bounds (.InsertPoint point)) fact

def DataFlowContext.empty {bounds : LatticeAnchor → Prop} : DataFlowContext bounds :=
  { lattice := ∅
    registeredAnalyses := ∅
    workList := .empty
    factsIn := by simp }

/--
Implement this class to register a custom type to be recognized as
a fact type by the dataflow framework.
-/
class FactSpec (kind : FactKind) where
  /--
  Default state a fact starts in. Typically either bottom or top. 
  -/
  mkDefault : Fact kind
  /-- A new fact does not schedule uncertified dependents. -/
  mkDefault_noDependents : mkDefault.dependents = #[] := by rfl
  /--
  Hook that's called when the fact changes state. Typically used to
  enqueue a fact's dependents because it changed.
  -/
  propagate : {bounds : LatticeAnchor → Prop} → (fact : Fact kind) → (anchor : LatticeAnchor) →
    DataFlowContext bounds → (irCtx : WfIRContext OpCode) →
    (∀ a, bounds a ↔ a.InBounds irCtx.raw) → bounds anchor →
    Fact.DependentsIn (fun point => bounds (.InsertPoint point)) fact → DataFlowContext bounds

/--
Render facts belonging to one analysis after the dataflow solver reaches a
fixpoint.  The callback is analysis specific because fact payloads are
heterogeneous.
-/
structure DataFlowPrinter where
  name : String
  format? : {bounds : LatticeAnchor → Prop} →
    (anchor : LatticeAnchor) → DataFlowContext bounds → (irCtx : WfIRContext OpCode) →
    anchor.InBounds irCtx.raw → Option String

namespace Fact

/--
Construct the default fact for a given lattice anchor. 
-/
def mkDefault (kind : FactKind) [FactSpec kind] : Fact kind :=
  FactSpec.mkDefault (kind := kind)

/--
Run the fact kind's propagation hook.
-/
def propagate {bounds : LatticeAnchor → Prop} [FactSpec kind]
    (fact : Fact kind) (anchor : LatticeAnchor) (ctx : DataFlowContext bounds)
    (irCtx : WfIRContext OpCode) (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw)
    (hanchor : bounds anchor)
    (hdeps : Fact.DependentsIn (fun point => bounds (.InsertPoint point)) fact) : DataFlowContext bounds :=
  FactSpec.propagate (kind := kind) fact anchor ctx irCtx hbounds hanchor hdeps

end Fact

/--
A single transfer problem scheduled by the fixpoint solver.
-/
structure DataFlowAnalysis where
  /--
  Tag to identify the implemented analysis.
  -/
  kind : AnalysisKind
  /--
  Given the top level operation pointer, initializes the analysis to a valid state.
  This often involves enqueueing some number of work items into the work list, such
  as every SSA value reachable from the top level operation pointer.
  -/
  init : {bounds : LatticeAnchor → Prop} → (top : OperationPtr) → DataFlowContext bounds →
    (irCtx : WfIRContext OpCode) → (∀ a, bounds a ↔ a.InBounds irCtx.raw) →
    top.InBounds irCtx.raw → DataFlowContext bounds
  /--
  The transfer function, visiting the given `InsertPoint`.
  -/
  visit : {bounds : LatticeAnchor → Prop} → (point : InsertPoint) → DataFlowContext bounds →
    (irCtx : WfIRContext OpCode) → (∀ a, bounds a ↔ a.InBounds irCtx.raw) →
    point.InBounds irCtx.raw → DataFlowContext bounds
  /-- Optional renderer for this analysis's facts. -/
  printer? : Option DataFlowPrinter := none

namespace DataFlowContext

variable {bounds : LatticeAnchor → Prop}

/--
Enqueue one transfer problem onto the worklist.
-/
def enqueue (ctx : DataFlowContext bounds) (workItem : WorkItem)
    (hin : bounds (.InsertPoint workItem.1) := by grind) : DataFlowContext bounds :=
  { ctx with workList := ctx.workList.enqueue workItem hin }

/-- Return whether the given analysis is registered in the current fixpoint loop. -/
def hasAnalysis (ctx : DataFlowContext bounds) (analysisKind : AnalysisKind) : Bool :=
  ctx.registeredAnalyses.contains analysisKind

/--
Read the fact of kind `kind` stored at `anchor`, if any.
-/
def getFact? (kind : FactKind) [FactSpec kind]
    (ctx : DataFlowContext bounds) (anchor : LatticeAnchor) : Option (Fact kind) :=
  ctx.lattice.get? { anchor, kind }

/--
Read the fact of kind `kind` at `anchor`, creating the default fact if it is absent.
Note that this doesn't modify the context.
-/
def getOrMkFact (kind : FactKind) [spec : FactSpec kind]
    (ctx : DataFlowContext bounds) (anchor : LatticeAnchor) : Fact kind :=
  match ctx.getFact? kind anchor with
  | some fact => fact
  | none => Fact.mkDefault kind

/--
Overwrite the stored fact of kind `kind` for `anchor`. 
-/
private def setFact (kind : FactKind) [FactSpec kind]
    (ctx : DataFlowContext bounds) (anchor : LatticeAnchor) (fact : Fact kind)
    (hanchor : bounds anchor) (hdeps : Fact.DependentsIn (fun point => bounds (.InsertPoint point)) fact) :
    DataFlowContext bounds :=
  { ctx with lattice := ctx.lattice.insert { anchor, kind } fact
             factsIn := by
               intro key value hlookup
               by_cases heq : key = { anchor, kind }
               · subst key
                 have : value = fact := by simpa using hlookup.symm
                 subst value
                 exact ⟨hanchor, hdeps⟩
               · apply ctx.factsIn key value
                 simpa [Std.DHashMap.get?_insert, heq, Ne.symm heq] using hlookup }

@[grind .]
theorem getOrMkFact_dependentsIn (kind : FactKind) [spec : FactSpec kind]
    (ctx : DataFlowContext bounds) (anchor : LatticeAnchor) :
    Fact.DependentsIn (fun point => bounds (.InsertPoint point)) (ctx.getOrMkFact kind anchor) := by
  unfold getOrMkFact getFact?
  split
  · exact (ctx.factsIn _ _ (by assumption)).2
  · simp [Fact.DependentsIn, Fact.mkDefault, spec.mkDefault_noDependents]

/--
Apply an update with `f` to the fact of kind `kind` stored at `anchor`. 
-/
def modifyFact (kind : FactKind) [FactSpec kind]
    (ctx : DataFlowContext bounds) (anchor : LatticeAnchor) (f : Fact kind → Fact kind)
    (hanchor : bounds anchor := by grind)
    (hf : ∀ fact, Fact.DependentsIn (fun point => bounds (.InsertPoint point)) fact →
      Fact.DependentsIn (fun point => bounds (.InsertPoint point)) (f fact) := by grind) :
    DataFlowContext bounds :=
  let current := ctx.getOrMkFact kind anchor
  ctx.setFact kind anchor (f current) hanchor (hf current (getOrMkFact_dependentsIn _ ctx anchor))

/--
Apply an update with `f` to the fact of kind `kind` stored at `anchor` and 
`propagate` if it changed.
-/
def modifyFactAndPropagate (kind : FactKind) [spec : FactSpec kind]
    (ctx : DataFlowContext bounds) (anchor : LatticeAnchor)
    (f : Fact kind → Fact kind × Bool) (irCtx : WfIRContext OpCode)
    (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw)
    (hanchor : bounds anchor := by grind)
    (hf : ∀ fact, Fact.DependentsIn (fun point => bounds (.InsertPoint point)) fact →
      Fact.DependentsIn (fun point => bounds (.InsertPoint point)) (f fact).1 := by grind) :
    DataFlowContext bounds :=
  let current := ctx.getOrMkFact kind anchor
  let output := f current
  let fact := output.1
  let changed := output.2
  have hdeps : Fact.DependentsIn (fun point => bounds (.InsertPoint point)) fact :=
    hf current (getOrMkFact_dependentsIn _ ctx anchor)
  let ctx := ctx.setFact kind anchor fact hanchor hdeps
  if changed then
    fact.propagate anchor ctx irCtx hbounds hanchor hdeps
  else
    ctx

end DataFlowContext

/--
Map for analyses involved in the fixpoint loop. When the fixpoint
loop pops a workitem off the worklist, it receives an `AnalysisKind`.
This object serves to map that kind back to the `DataFlowAnalysis` it
belongs to.
-/
abbrev AnalysesMap := HashMap AnalysisKind DataFlowAnalysis

/--
Run the worklist solver to completion.

Returns `Option` since `run` may run forever.
TODO: Eventually prove via monotonicity that this is in fact impossible.
-/
partial def run {bounds : LatticeAnchor → Prop} (analysesMap : AnalysesMap)
    (ctx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw) : Option (DataFlowContext bounds) :=
  let (workItem?, workList) := ctx.workList.dequeueCertified?
  let ctx := { ctx with workList }
  match workItem? with
  | none => some ctx
  | some item =>
    let point := item.val.1
    let analysisKind := item.val.2
    have hpoint : point.InBounds irCtx.raw :=
      (hbounds (.InsertPoint point)).mp item.property
    match analysesMap.get? analysisKind with
    | some analysis =>
      let ctx := analysis.visit point ctx irCtx hbounds hpoint
      run analysesMap ctx irCtx hbounds
    | none =>
      panic! s!"analysis {reprStr analysisKind} is not registered"

/--
Initialize the registered analyses and run the worklist solver to a fixpoint.

Returns `some` whenever it terminates.
-/
def fixpointSolve (top : OperationPtr) (analyses : Array DataFlowAnalysis)
    (irCtx : WfIRContext OpCode) (htop : top.InBounds irCtx.raw := by grind) :
    Option (DataFlowContext (fun anchor => anchor.InBounds irCtx.raw)) := Id.run do
  let mut ctx : DataFlowContext (fun anchor => anchor.InBounds irCtx.raw) := DataFlowContext.empty
  let mut registeredAnalysesMap : AnalysesMap := ∅
  for analysis in analyses do
    registeredAnalysesMap := registeredAnalysesMap.insert analysis.kind analysis
    ctx := { ctx with registeredAnalyses := ctx.registeredAnalyses.insert analysis.kind }
  for analysis in analyses do
    ctx := analysis.init top ctx irCtx (by intro a; rfl) htop
  run registeredAnalysesMap ctx irCtx (by intro a; rfl)

end Veir
