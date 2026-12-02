module

public import Veir.Analysis.DataFlowFramework
public import Veir.Analysis.DataFlow.Domains.AbstractDomain

public section

namespace Veir

/--
Implement this class to register a custom type to be recognized as
a sparse fact type by the dataflow framework.
-/
class SparseFactSpec (kind : FactKind) (Domain : outParam Type) where
  Metadata : Type
  [metadataInhabited : Inhabited Metadata]
  metadataOfResult : OpCode → Domain → Metadata :=
    fun _ _ => metadataInhabited.default
  payloadEq : FactPayload kind = SparsePayload Domain Metadata

instance SparseFactSpec.instInhabitedMetadata
    {kind : FactKind} {Domain : Type} [spec : SparseFactSpec kind Domain] :
    Inhabited spec.Metadata :=
  spec.metadataInhabited

/-- Sparse constant facts record the operation that produced a known constant. -/
instance SparseFactSpec.sparseConstant :
    SparseFactSpec .sparseConstant AbstractConstant where
  Metadata := Option OpCode
  metadataOfResult op
    | .constant _ => some op
    | _ => none
  payloadEq := rfl

namespace SparseFact

variable {kind : FactKind} {Domain : Type}
variable [spec : SparseFactSpec kind Domain]
variable {bounds : LatticeAnchor → Prop}

def getPayload (fact : Fact kind) : SparsePayload Domain spec.Metadata :=
  cast SparseFactSpec.payloadEq fact.payload

def setPayload (fact : Fact kind) (payload : SparsePayload Domain spec.Metadata) :
    Fact kind :=
  { fact with payload := cast (Eq.symm SparseFactSpec.payloadEq) payload }

@[simp, grind =]
theorem setPayload_dependentsIn (pointIn : InsertPoint → Prop) (fact : Fact kind)
    (payload : SparsePayload Domain spec.Metadata) :
    Fact.DependentsIn pointIn (setPayload fact payload) ↔ Fact.DependentsIn pointIn fact := by
  rfl

def latticeElement (fact : Fact kind) : Domain :=
  (getPayload fact).latticeElement

def mkPayload (latticeElement : Domain) (metadata : spec.Metadata := default) :
    SparsePayload Domain spec.Metadata :=
  { latticeElement, metadata }

/--
Propagate a sparse lattice update by revisiting dependents and all users of the
updated SSA value for subscribed analyses.
-/
def propagate (state : Fact kind) (anchor : LatticeAnchor)
    (dfCtx : DataFlowContext bounds) (irCtx : WfIRContext OpCode)
    (hbounds : ∀ a, bounds a ↔ a.InBounds irCtx.raw) (hanchor : bounds anchor)
    (hdeps : Fact.DependentsIn (fun point => bounds (.InsertPoint point)) state) :
    DataFlowContext bounds := Id.run do
  let mut dfCtx := { dfCtx with workList := state.enqueueDependents dfCtx.workList hdeps }
  match hkind : anchor with
  | .ValuePtr ssaValue =>
    have hv : ssaValue.InBounds irCtx.raw := by
      have h := (hbounds anchor).mp hanchor
      simpa [hkind, LatticeAnchor.InBounds] using h
    let mut maybeUse : {ptr : Option OpOperandPtr // ptr.maybe OpOperandPtr.InBounds irCtx.raw} :=
      ⟨ssaValue.getFirstUse irCtx.raw hv, by grind⟩
    while hu : maybeUse.val.isSome do
      let use := maybeUse.val.get hu
      have huse : use.InBounds irCtx.raw := by grind
      let user := use.getOwner irCtx.raw huse
      have huser : user.InBounds irCtx.raw := by grind
      match hpoint : InsertPoint.after? user irCtx.raw huser with
      | some point =>
        for analysisKind in state.subscribers do
          dfCtx := dfCtx.enqueue (point, analysisKind)
            ((hbounds (.InsertPoint point)).mpr (by grind))
      | none => pure ()
      maybeUse := ⟨use.getNextUse irCtx.raw huse, by grind⟩
  | _ =>
    pure ()
  dfCtx

section

variable [Bot Domain]

/-- Default sparse lattice fact for the given anchor. -/
def mkDefault : Fact kind :=
  { payload := cast (Eq.symm SparseFactSpec.payloadEq) (mkPayload (kind := kind) ⊥) }

instance : FactSpec kind where
  mkDefault := SparseFact.mkDefault (kind := kind)
  propagate := SparseFact.propagate (kind := kind)

end

def getElement (kind : FactKind) [SparseFactSpec kind Domain] [FactSpec kind]
    [Bot Domain] (ssaValue : ValuePtr) (dfCtx : DataFlowContext bounds) : Domain :=
  match dfCtx.getFact? kind (.ValuePtr ssaValue) with
  | some state => latticeElement state
  | none => ⊥

end SparseFact

end Veir
