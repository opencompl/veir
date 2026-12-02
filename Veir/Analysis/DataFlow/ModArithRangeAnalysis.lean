module

public import Veir.Analysis.DataFlow.Domains.IntegerRangeDomain
public import Veir.Analysis.DataFlow.SparseForwardDataFlowAnalysis
import Veir.Analysis.DataFlow.Printer

public section

namespace Veir
namespace ModArithRangeAnalysis

instance : SparseFactSpec .modArithRange IntegerRangeLattice where
  Metadata := Unit
  payloadEq := rfl

def kind : AnalysisKind := .modArithRange

/-- Read the current range without discarding the solver's certificates. -/
def getRange {bounds : LatticeAnchor → Prop} (value : ValuePtr)
    (dfCtx : DataFlowContext bounds) : IntegerRangeLattice :=
  SparseFact.getElement .modArithRange value dfCtx

/-- The normalized unsigned representatives of a certified ModArith value. -/
def canonicalRange (value : ValuePtr) (irCtx : IRContext OpCode)
    (hv : value.InBounds irCtx := by grind) : IntegerRangeLattice :=
  match (value.getType irCtx hv).val with
  | .modArithType mt =>
    let modulus := mt.modulus.value
    if h : 0 < modulus then
      .interval { lower := 0, upper := modulus - 1, lower_le_upper := by omega }
    else ⊤
  | _ => ⊤

private def applyReduction (op : OperationPtr) (raw : IntegerRangeLattice)
    (irCtx : WfIRContext OpCode) (hop : op.InBounds irCtx.raw)
    (hresult : (op.getResult 0 : ValuePtr).InBounds irCtx.raw) : IntegerRangeLattice :=
  let hasNoReduction :=
    match (op.getAttributes irCtx.raw hop).entries.find? (fun entry => entry.1 == "reduction".toUTF8) with
    | some (_, .stringAttr attr) => attr.value == "none".toUTF8
    | _ => false
  if hasNoReduction then raw else canonicalRange (op.getResult 0) irCtx.raw hresult

private def constantRange (op : OperationPtr) (irCtx : WfIRContext OpCode)
    (hop : op.InBounds irCtx.raw) (hresult : (op.getResult 0 : ValuePtr).InBounds irCtx.raw)
    (hcode : op.getOpType irCtx.raw hop = .mod_arith .constant) : IntegerRangeLattice :=
  let props := op.getProperties irCtx.raw (OpCode.mod_arith Mod_Arith.constant) hop (by grind)
  match ((op.getResult 0 : ValuePtr).getType irCtx.raw hresult).val with
  | .modArithType mt =>
    let modulus := mt.modulus.value
    if 0 < modulus then IntegerRangeLattice.singleton (props.value.value % modulus) else ⊤
  | _ => ⊤

/-- Infer result ranges, conservatively handling unsupported operations and shapes. -/
def transfer (op : OperationPtr) (operands : Array IntegerRangeLattice)
    (irCtx : WfIRContext OpCode) (hop : op.InBounds irCtx.raw := by grind) :
    Array IntegerRangeLattice := Id.run do
  let numResults := op.getNumResults irCtx.raw hop
  let pessimisticUpdates := (op.getResults irCtx.raw hop).attach.map fun result =>
    have hv := OperationPtr.getResults_mem_inBounds hop result.val result.property
    match (result.val.getType irCtx.raw hv).val with
    | .modArithType _ => ⊤
    | _ => ⊥
  rlet true := decide (0 < numResults) | return pessimisticUpdates
  have hpositive : 0 < op.getNumResults irCtx.raw hop := by grind
  have hresult : (op.getResult 0 : ValuePtr).InBounds irCtx.raw := by grind
  if op.getNumRegions irCtx.raw hop ≠ 0 then return pessimisticUpdates
  match hcode : op.getOpType irCtx.raw hop with
  | .mod_arith .constant => return Array.replicate numResults (constantRange op irCtx hop hresult hcode)
  | .mod_arith .add =>
    match operands[0]?, operands[1]? with
    | some IntegerRangeLattice.bottom, _ | _, some IntegerRangeLattice.bottom => return Array.replicate numResults ⊥
    | some lhs, some rhs =>
      return Array.replicate numResults (applyReduction op (IntegerRangeLattice.add lhs rhs) irCtx hop hresult)
    | _, _ => return pessimisticUpdates
  | .mod_arith .sub =>
    match operands[0]?, operands[1]? with
    | some IntegerRangeLattice.bottom, _ | _, some IntegerRangeLattice.bottom => return Array.replicate numResults ⊥
    | some lhs, some rhs =>
      match ((op.getResult 0 : ValuePtr).getType irCtx.raw hresult).val with
      | .modArithType mt =>
        let shifted := IntegerRangeLattice.add lhs (IntegerRangeLattice.singleton mt.modulus.value)
        return Array.replicate numResults (applyReduction op (IntegerRangeLattice.sub shifted rhs) irCtx hop hresult)
      | _ => return pessimisticUpdates
    | _, _ => return pessimisticUpdates
  | .mod_arith .mul =>
    match operands[0]?, operands[1]? with
    | some IntegerRangeLattice.bottom, _ | _, some IntegerRangeLattice.bottom => return Array.replicate numResults ⊥
    | some lhs, some rhs =>
      return Array.replicate numResults (applyReduction op (IntegerRangeLattice.mul lhs rhs) irCtx hop hresult)
    | _, _ => return pessimisticUpdates
  | _ => return pessimisticUpdates

end ModArithRangeAnalysis

private def isModArithValue (value : ValuePtr) (irCtx : WfIRContext OpCode)
    (hv : value.InBounds irCtx.raw) : Bool :=
  match (value.getType irCtx.raw hv).val with
  | .modArithType _ => true
  | _ => false

private def printer : DataFlowPrinter :=
  .sparse "mod_arith.range" .modArithRange (shouldPrint := isModArithValue)

def ModArithRangeAnalysis : DataFlowAnalysis :=
  { SparseForwardDataFlowAnalysis.new .modArithRange ModArithRangeAnalysis.kind
      (fun op operands ctx hop => ModArithRangeAnalysis.transfer op operands ctx hop)
      (entryState := fun value irCtx hv => ModArithRangeAnalysis.canonicalRange value irCtx.raw hv) with
    printer? := some printer }

end Veir
