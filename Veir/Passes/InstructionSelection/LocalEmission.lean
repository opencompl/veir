module

public import Veir.Pass
public import Veir.PatternRewriter.Basic

public section
namespace Veir

/-- Traversal-local live registers and emitted operations. The certificates are erased. -/
structure LocalEmissionOf (oldBounds : GenericPtr → Prop) (n : Nat) where
  ctx : WfIRContext OpCode
  ops : Array OperationPtr
  refs : Vector ValuePtr n
  preserves : ∀ ptr : GenericPtr, oldBounds ptr → ptr.InBounds ctx.raw
  opsIn : ∀ op ∈ ops, op.InBounds ctx.raw
  refsIn : ∀ i : Fin n, refs[i].InBounds ctx.raw

abbrev LocalEmission (initial : WfIRContext OpCode) (n : Nat) :=
  LocalEmissionOf (fun ptr => ptr.InBounds initial.raw) n

namespace LocalEmission

variable {initial : WfIRContext OpCode} {n : Nat}

@[inline]
def start (ctx : WfIRContext OpCode) (refs : Vector ValuePtr n)
    (h : ∀ i : Fin n, refs[i].InBounds ctx.raw) : LocalEmission ctx n :=
  ⟨ctx, #[], refs, by grind, by simp, h⟩

/-- Force context-free metadata before handing the context to a mutating builder. -/
@[noinline]
def startWithSnapshot (ctx : WfIRContext OpCode) (refs : Vector ValuePtr n)
    (h : ∀ i : Fin n, refs[i].InBounds ctx.raw) (snapshot : α) : LocalEmission ctx n × α :=
  (start ctx refs h, snapshot)

@[inline]
def value (state : LocalEmission initial n) (i : Fin n) : ValuePtr := state.refs[i]

@[grind .]
theorem value_inBounds (state : LocalEmission initial n) (i : Fin n) :
    (state.value i).InBounds state.ctx.raw := state.refsIn i

@[grind .]
theorem original_value_inBounds (state : LocalEmission initial n) {v : ValuePtr}
    (hv : v.InBounds initial.raw) : v.InBounds state.ctx.raw := by
  have h := state.preserves (.value v) (by simpa using hv)
  simpa using h

@[grind .]
theorem original_operation_inBounds (state : LocalEmission initial n) {op : OperationPtr}
    (hop : op.InBounds initial.raw) : op.InBounds state.ctx.raw := by
  have h := state.preserves (.operation op) (by simpa using hop)
  simpa using h

@[inline]
def copy (state : LocalEmission initial n) (dst src : Fin n) : LocalEmission initial n := {
  state with
  refs := state.refs.set dst (state.value src)
  refsIn := by
    intro i
    change ((state.refs.set dst (state.value src))[i.val]).InBounds state.ctx.raw
    rw [Vector.getElem_set]
    split
    · exact state.value_inBounds src
    · exact state.refsIn i }

@[inline]
def emitValue (state : LocalEmission initial n) (slot : Fin n) (code : OpCode)
    (type : TypeAttr) (operands : Array ValuePtr) (props : propertiesOf code)
    (hoper : ∀ v ∈ operands, v.InBounds state.ctx.raw := by grind) :
    Option (LocalEmission initial n) := do
  rlet! (ctx, op) ← WfRewriter.createOp state.ctx code #[type] operands #[] #[] props none
  have hop : op.InBounds ctx.raw := by grind
  have hresult : (op.getResult 0 : ValuePtr).InBounds ctx.raw := by
    apply (ValuePtr.inBounds_opResult _ _).mpr
    exact WfRewriter.createOp_result_inBounds (ctx := state.ctx)
      (opType := code) (resultTypes := #[type]) (operands := operands)
      (blockOperands := #[]) (regions := #[]) (properties := props) (ip := none)
      (hoper := hoper) (hblocks := by simp) (hregions := by simp) (hip := by simp [Option.maybe_def])
      (by grind) 0 (by simp)
  return {
    ctx
    ops := state.ops.push op
    refs := state.refs.set slot (op.getResult 0)
    preserves := by
      intro ptr hp
      have h := state.preserves ptr hp
      grind
    opsIn := by
      intro candidate hmem
      simp only [Array.mem_push] at hmem
      rcases hmem with hmem | rfl
      · have h := state.opsIn candidate hmem
        grind
      · exact hop
    refsIn := by
      intro i
      change ((state.refs.set slot (op.getResult 0))[i.val]).InBounds ctx.raw
      rw [Vector.getElem_set]
      split
      · exact hresult
      · have h := state.refsIn i
        grind }

@[inline]
def emitVoid (state : LocalEmission initial n) (code : OpCode)
    (operands : Array ValuePtr) (props : propertiesOf code)
    (hoper : ∀ v ∈ operands, v.InBounds state.ctx.raw := by grind) :
    Option (LocalEmission initial n) := do
  rlet! (ctx, op) ← WfRewriter.createOp state.ctx code #[] operands #[] #[] props none
  return {
    ctx
    ops := state.ops.push op
    refs := state.refs
    preserves := by intro ptr hp; have h := state.preserves ptr hp; grind
    opsIn := by
      intro candidate hmem
      simp only [Array.mem_push] at hmem
      rcases hmem with hmem | rfl
      · have h := state.opsIn candidate hmem
        grind
      · grind
    refsIn := by intro i; have h := state.refsIn i; grind }

@[inline]
def imm (state : LocalEmission initial n) (slot : Fin n) (code : Riscv)
    (h : Riscv.propertiesOf code = RISCVImmediateProperties) (operands : Array ValuePtr) (value : Int)
    (hoper : ∀ v ∈ operands, v.InBounds state.ctx.raw := by grind) :
    Option (LocalEmission initial n) :=
  state.emitValue slot (.riscv code) RegisterType.mk operands
    (cast h.symm (RISCVImmediateProperties.mk (BitVec.ofInt 64 value))) hoper

@[inline]
def unit (state : LocalEmission initial n) (slot : Fin n) (code : Riscv)
    (h : Riscv.propertiesOf code = Unit) (operands : Array ValuePtr)
    (hoper : ∀ v ∈ operands, v.InBounds state.ctx.raw := by grind) :
    Option (LocalEmission initial n) :=
  state.emitValue slot (.riscv code) RegisterType.mk operands (cast h.symm ()) hoper

@[inline]
def castReg (state : LocalEmission initial n) (slot : Fin n) (value : ValuePtr)
    (hv : value.InBounds state.ctx.raw := by grind) : Option (LocalEmission initial n) :=
  state.emitValue slot (.builtin .unrealized_conversion_cast) RegisterType.mk #[value] ()

@[inline]
def load (state : LocalEmission initial n) (slot : Fin n) (width : Nat) (addr : ValuePtr)
    (props : RISCVMemProperties) (unsigned : Bool := false)
    (haddr : addr.InBounds state.ctx.raw := by grind) : Option (LocalEmission initial n) :=
  let ⟨code, properties⟩ : (code : OpCode) × propertiesOf code :=
    match unsigned, width with
    | true, 1 => ⟨.riscv .lbu, props⟩
    | true, 2 => ⟨.riscv .lhu, props⟩
    | true, _ => ⟨.riscv .lwu, props⟩
    | false, 1 => ⟨.riscv .lb, props⟩
    | false, 2 => ⟨.riscv .lh, props⟩
    | false, 4 => ⟨.riscv .lw, props⟩
    | false, _ => ⟨.riscv .ld, props⟩
  state.emitValue slot code RegisterType.mk #[addr] properties

@[inline]
def store (state : LocalEmission initial n) (width : Nat) (value addr : ValuePtr)
    (props : RISCVMemProperties)
    (hvalue : value.InBounds state.ctx.raw := by grind)
    (haddr : addr.InBounds state.ctx.raw := by grind) : Option (LocalEmission initial n) :=
  let ⟨code, properties⟩ : (code : OpCode) × propertiesOf code := match width with
    | 1 => ⟨.riscv .sb, props⟩
    | 2 => ⟨.riscv .sh, props⟩
    | 4 => ⟨.riscv .sw, props⟩
    | _ => ⟨.riscv .sd, props⟩
  state.emitVoid code #[value, addr] properties

@[inline]
def finish (state : LocalEmission initial n) (values : Array ValuePtr)
    (hvalues : ∀ v ∈ values, v.InBounds state.ctx.raw := by grind) : LocalRewriteResult initial := {
  ctx := state.ctx
  replacements := some (state.ops, values)
  preserves := state.preserves
  operationsIn := by intro ops values h op hop; cases h; exact state.opsIn op hop
  valuesIn := by intro ops values h value hv; cases h; exact hvalues value hv }

end LocalEmission

/-- A detached sequence producing one value. -/
structure LocalValueResultOf (oldBounds : GenericPtr → Prop) where
  ctx : WfIRContext OpCode
  ops : Array OperationPtr
  value : ValuePtr
  preserves : ∀ ptr : GenericPtr, oldBounds ptr → ptr.InBounds ctx.raw
  opsIn : ∀ op ∈ ops, op.InBounds ctx.raw
  valueIn : value.InBounds ctx.raw

abbrev LocalValueResult (initial : WfIRContext OpCode) :=
  LocalValueResultOf (fun ptr => ptr.InBounds initial.raw)

@[inline]
def LocalEmission.finishValue {initial : WfIRContext OpCode} {n : Nat}
    (state : LocalEmission initial n) (slot : Fin n) : LocalValueResult initial :=
  ⟨state.ctx, state.ops, state.value slot, state.preserves, state.opsIn, state.value_inBounds slot⟩

@[inline]
def LocalValueResult.refl (ctx : WfIRContext OpCode) (value : ValuePtr)
    (hv : value.InBounds ctx.raw) : LocalValueResult ctx :=
  ⟨ctx, #[], value, by grind, by simp, hv⟩

@[inline]
def LocalValueResultOf.bind {oldBounds : GenericPtr → Prop} (first : LocalValueResultOf oldBounds)
    (build : (ctx : WfIRContext OpCode) → (value : ValuePtr) → value.InBounds ctx.raw →
      Option (LocalValueResult ctx)) : Option (LocalValueResultOf oldBounds) := do
  let ⟨ctx, ops, value, preserves, opsIn, valueIn⟩ := first
  let second ← build ctx value valueIn
  return {
    ctx := second.ctx
    ops := ops ++ second.ops
    value := second.value
    preserves := fun ptr hp => second.preserves ptr (preserves ptr hp)
    opsIn := by
      intro op hop
      simp only [Array.mem_append] at hop
      rcases hop with hop | hop
      · have h := second.preserves (.operation op) (by simpa using opsIn op hop)
        simpa using h
      · exact second.opsIn op hop
    valueIn := second.valueIn }

@[inline]
def LocalValueResult.finish {initial : WfIRContext OpCode} (result : LocalValueResult initial) :
    LocalRewriteResult initial := {
  ctx := result.ctx
  replacements := some (result.ops, #[result.value])
  preserves := result.preserves
  operationsIn := by intro ops values h op hop; cases h; exact result.opsIn op hop
  valuesIn := by
    intro ops values h value hv
    cases h
    simp only [Array.mem_singleton] at hv
    subst value
    exact result.valueIn }

@[inline]
def createDetachedValue (ctx : WfIRContext OpCode) (code : OpCode) (type : TypeAttr)
    (operands : Array ValuePtr) (props : propertiesOf code)
    (hoper : ∀ v ∈ operands, v.InBounds ctx.raw := by grind) : Option (LocalValueResult ctx) := do
  rlet! (output, op) ← WfRewriter.createOp ctx code #[type] operands #[] #[] props none
  have hvalue : (op.getResult 0 : ValuePtr).InBounds output.raw := by
    apply (ValuePtr.inBounds_opResult _ _).mpr
    exact WfRewriter.createOp_result_inBounds (ctx := ctx)
      (opType := code) (resultTypes := #[type]) (operands := operands)
      (blockOperands := #[]) (regions := #[]) (properties := props) (ip := none)
      (hoper := hoper) (hblocks := by simp) (hregions := by simp) (hip := by simp [Option.maybe_def])
      (by grind) 0 (by simp)
  return ⟨output, #[op], op.getResult 0, by grind, by grind, hvalue⟩

/-- A local sequence with a growing list of certified boundary registers. -/
structure LocalConstructionOf (oldBounds : GenericPtr → Prop) where
  ctx : WfIRContext OpCode
  ops : Array OperationPtr
  values : Array ValuePtr
  preserves : ∀ ptr : GenericPtr, oldBounds ptr → ptr.InBounds ctx.raw
  opsIn : ∀ op ∈ ops, op.InBounds ctx.raw
  valuesIn : ∀ value ∈ values, value.InBounds ctx.raw

abbrev LocalConstruction (initial : WfIRContext OpCode) :=
  LocalConstructionOf (fun ptr => ptr.InBounds initial.raw)

/-- Consume the old context before calling a builder; retain only context-free pointer arrays. -/
@[inline]
def LocalConstructionOf.appendM {oldBounds : GenericPtr → Prop} (state : LocalConstructionOf oldBounds)
    (build : (ctx : WfIRContext OpCode) → (values : Array ValuePtr) →
      (∀ v ∈ values, v.InBounds ctx.raw) →
      (∀ ptr : GenericPtr, oldBounds ptr → ptr.InBounds ctx.raw) → Option (LocalValueResult ctx)) :
    Option (LocalConstructionOf oldBounds) := do
  let ⟨ctx, ops, values, preserves, opsIn, valuesIn⟩ := state
  let second ← build ctx values valuesIn preserves
  return {
    ctx := second.ctx
    ops := ops ++ second.ops
    values := values.push second.value
    preserves := fun ptr hp => second.preserves ptr (preserves ptr hp)
    opsIn := by
      intro op hop
      simp only [Array.mem_append] at hop
      rcases hop with hop | hop
      · have h := second.preserves (.operation op) (by simpa using opsIn op hop)
        simpa using h
      · exact second.opsIn op hop
    valuesIn := by
      intro value hv
      simp only [Array.mem_push] at hv
      rcases hv with hv | rfl
      · have h := second.preserves (.value value) (by simpa using valuesIn value hv)
        simpa using h
      · exact second.valueIn }

@[inline]
def LocalConstructionOf.buildValueM {oldBounds : GenericPtr → Prop} (state : LocalConstructionOf oldBounds)
    (build : (ctx : WfIRContext OpCode) → (values : Array ValuePtr) →
      (∀ v ∈ values, v.InBounds ctx.raw) →
      (∀ ptr : GenericPtr, oldBounds ptr → ptr.InBounds ctx.raw) → Option (LocalValueResult ctx)) :
    Option (LocalValueResultOf oldBounds) := do
  let ⟨ctx, ops, values, preserves, opsIn, valuesIn⟩ := state
  let second ← build ctx values valuesIn preserves
  return {
    ctx := second.ctx
    ops := ops ++ second.ops
    value := second.value
    preserves := fun ptr hp => second.preserves ptr (preserves ptr hp)
    opsIn := by
      intro op hop
      simp only [Array.mem_append] at hop
      rcases hop with hop | hop
      · have h := second.preserves (.operation op) (by simpa using opsIn op hop)
        simpa using h
      · exact second.opsIn op hop
    valueIn := second.valueIn }

namespace LocalConstruction
variable {initial : WfIRContext OpCode}

@[inline]
def start (ctx : WfIRContext OpCode) : LocalConstruction ctx := ⟨ctx, #[], #[], by grind, by simp, by simp⟩

@[inline, expose]
def append (first : LocalConstruction initial) (second : LocalValueResult first.ctx) :
    LocalConstruction initial := {
  ctx := second.ctx
  ops := first.ops ++ second.ops
  values := first.values.push second.value
  preserves := fun ptr hp => second.preserves ptr (first.preserves ptr hp)
  opsIn := by
    intro op hop
    simp only [Array.mem_append] at hop
    rcases hop with hop | hop
    · have h := second.preserves (.operation op) (by simpa using first.opsIn op hop)
      simpa using h
    · exact second.opsIn op hop
  valuesIn := by
    intro value hv
    simp only [Array.mem_push] at hv
    rcases hv with hv | rfl
    · have h := second.preserves (.value value) (by simpa using first.valuesIn value hv)
      simpa using h
    · exact second.valueIn }

@[grind .]
theorem original_value_inBounds (state : LocalConstruction initial) {value : ValuePtr}
    (hv : value.InBounds initial.raw) : value.InBounds state.ctx.raw := by
  have h := state.preserves (.value value) (by simpa using hv)
  simpa using h

@[inline]
def emitVoid (state : LocalConstruction initial) (code : OpCode) (operands : Array ValuePtr)
    (props : propertiesOf code) (hoper : ∀ v ∈ operands, v.InBounds state.ctx.raw := by grind) :
    Option (LocalConstruction initial) := do
  rlet! (ctx, op) ← WfRewriter.createOp state.ctx code #[] operands #[] #[] props none
  return {
    ctx
    ops := state.ops.push op
    values := state.values
    preserves := by intro ptr hp; have h := state.preserves ptr hp; grind
    opsIn := by
      intro candidate hc
      simp only [Array.mem_push] at hc
      rcases hc with hc | rfl
      · have h := state.opsIn candidate hc; grind
      · grind
    valuesIn := by intro value hv; have h := state.valuesIn value hv; grind }

@[inline]
def finish (state : LocalConstruction initial) (values : Array ValuePtr)
    (hvalues : ∀ v ∈ values, v.InBounds state.ctx.raw := by grind) : LocalRewriteResult initial := {
  ctx := state.ctx
  replacements := some (state.ops, values)
  preserves := state.preserves
  operationsIn := by intro ops values h op hop; cases h; exact state.opsIn op hop
  valuesIn := by intro ops values h value hv; cases h; exact hvalues value hv }

end LocalConstruction

/-- Return the initial state and the original result type together, preventing a delayed context read. -/
@[noinline]
def LocalEmission.startWithResultType (ctx : WfIRContext OpCode) (op : OperationPtr)
    (refs : Vector ValuePtr n) (h : ∀ i : Fin n, refs[i].InBounds ctx.raw)
    (hresult : (ValuePtr.opResult (op.getResult 0)).InBounds ctx.raw := by grind) :
    LocalEmission ctx n × TypeAttr :=
  (LocalEmission.start ctx refs h, (ValuePtr.opResult (op.getResult 0)).getType ctx.raw hresult)

@[noinline]
def LocalConstruction.startWithResultType (ctx : WfIRContext OpCode) (op : OperationPtr)
    (hresult : (ValuePtr.opResult (op.getResult 0)).InBounds ctx.raw := by grind) :
    LocalConstruction ctx × TypeAttr :=
  (LocalConstruction.start ctx, (ValuePtr.opResult (op.getResult 0)).getType ctx.raw hresult)

namespace LocalEmissionOf
export LocalEmission (value value_inBounds original_value_inBounds original_operation_inBounds
  copy emitValue emitVoid imm unit castReg load store finish finishValue)
end LocalEmissionOf
namespace LocalValueResultOf
export LocalValueResult (finish)
end LocalValueResultOf
namespace LocalConstructionOf
export LocalConstruction (append original_value_inBounds emitVoid finish)
end LocalConstructionOf

end Veir
