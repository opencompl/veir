module

public import Veir.Pass
public import Veir.Rewriter.OperationScope
import Veir.Meta.Tactic.Bounds

namespace Veir

/-- Signed cases paired with their original successor indices. -/
public def llvmSwitchCases (width : Nat) (bits : Array Nat) : Array (Int × Nat) :=
  (bits.mapIdx fun i b => ((BitVec.ofNat width b).toInt, i + 1)).mergeSort
    (fun a b => a.1 ≤ b.1)

private structure SwitchWorkOf (oldBounds : GenericPtr → Prop) where
  extension : ContextExtensionOf (OpInfo := OpCode) oldBounds
  ip : InsertPoint
  ipIn : ip.InBounds extension.ctx.raw

private abbrev SwitchWork (initial : WfIRContext OpCode) :=
  SwitchWorkOf (fun ptr => ptr.InBounds initial.raw)

private def eraseSwitch {initial : WfIRContext OpCode} (scope : OperationScope initial)
    (op : OperationPtr) (hop : op.InBounds scope.ctx.raw) : Option (OperationScope initial) := do
  if hregions : op.getNumRegions scope.ctx.raw = 0 then
    if huses : !op.hasUses scope.ctx.raw then
      return scope.eraseOp op
        (fun _ => hregions)
        (fun _ => huses) hop
  none

/-- Lower a switch, keeping deletion information local to this execution. -/
public def convertLLVMSwitch {initial : WfIRContext OpCode} (scope : OperationScope initial)
    (op : OperationPtr) (hop : op.InBounds scope.ctx.raw) : Option (OperationScope initial) := do
  let ctx := scope.ctx
  rlet .llvm .switch := op.getOpType ctx.raw hop | return scope
  let props := op.getProperties ctx.raw (OpCode.llvm .switch)
  rlet! value ← (op.getOperands ctx.raw)[0]?
  have hvalue : value.InBounds ctx.raw := by
    apply OperationPtr.getOperands_inBounds (operation := op) (by grind) hop
    grind [Array.mem_of_getElem?]
  let type := value.getType ctx.raw
  let .integerType intType := type.val | none
  rlet! defaultDest ← (op.getSuccessors ctx.raw)[0]?
  have hdefault : (defaultDest : BlockPtr).InBounds ctx.raw := by
    apply OperationPtr.getSuccessors_inBounds (by grind) hop
    grind [Array.mem_of_getElem?]
  rlet! defaultOperands ← BranchOpInterface.getSuccessorOperands? op 0 ctx.raw
  let defaultArgs := defaultOperands.forwardedOperands
  have hdefaultArgs : ∀ v ∈ defaultArgs, v.InBounds ctx.raw := by grind
  let cases := llvmSwitchCases intType.bitwidth (← props.caseValues? intType.bitwidth).bits
  if cases.isEmpty then
    rlet! (next, _) ← scope.createOp (.gmir .g_br) #[] defaultArgs
      #[defaultDest] #[] () (some (.before op))
    eraseSwitch next op (by grind)
  else
    rlet! block ← op.getParent ctx.raw
    rlet! region ← block.getParent ctx.raw
    let blockIP : BlockInsertPoint := match block.getNextBlock ctx.raw with
      | some next => BlockInsertPoint.before next
      | none => BlockInsertPoint.atEnd region
    have hblockIP : blockIP.InBounds ctx.raw := by dsimp only [blockIP]; split <;> grind
    let mut work : SwitchWork ctx := ⟨ContextExtension.refl ctx, .before op, by simpa using hop⟩
    for h : i in [:cases.size] do
      let (caseValue, succIndex) := cases[i]
      have hopNow := work.extension.operation_inBounds hop
      rlet! dest ← (op.getSuccessors work.extension.ctx.raw)[succIndex]?
      have hdest : (dest : BlockPtr).InBounds work.extension.ctx.raw := by
        apply OperationPtr.getSuccessors_inBounds (by grind) hopNow
        grind [Array.mem_of_getElem?]
      rlet! forwarded ← BranchOpInterface.getSuccessorOperands? op succIndex work.extension.ctx.raw
      let args := forwarded.forwardedOperands
      have hargs : ∀ v ∈ args, v.InBounds work.extension.ctx.raw := by grind
      let isLast := i + 1 = cases.size
      let nextArgs := if isLast then defaultArgs else #[]
      have hnextArgs : ∀ v ∈ nextArgs, v.InBounds work.extension.ctx.raw := by
        dsimp only [nextArgs]
        split
        · intro v hv; exact work.extension.value_inBounds (hdefaultArgs v hv)
        · simp
      let created : ContextExtension.CreatedBlock work.extension.ctx ←
        if isLast then
          pure {
            extension := ContextExtension.refl work.extension.ctx
            block := defaultDest
            blockIn := by simpa using work.extension.block_inBounds hdefault }
        else
          (ContextExtension.refl work.extension.ctx).createBlock #[] (some blockIP)
            (by
              have h := BlockInsertPoint.inBounds_mono work.extension.preserves blockIP hblockIP
              simpa using h)
      let next := created.block
      have hnext := created.blockIn
      let extension := created.extension
      have hip := extension.insertPoint_inBounds work.ipIn
      let ⟨extension, constant, hconstant, hpreserves⟩ ← extension.createValue (OpCode.gmir .g_constant) type
        #[] (GMIRConstantProperties.mk (.ofInt caseValue intType)) (some work.ip)
        (hip := by simpa using extension.insertPoint_inBounds work.ipIn)
      have hvalueNow := extension.value_inBounds (work.extension.value_inBounds hvalue)
      have hnext : next.InBounds extension.ctx.raw := by
        have h := hpreserves (.block next) (by simpa using hnext)
        simpa using h
      let ⟨extension, cmp, hcmp, hpreserves⟩ ← extension.createValue (OpCode.gmir .g_icmp) (IntegerType.signless 1)
        #[value, constant] (IcmpProperties.mk .eq) (some work.ip)
        (hoper := by bounds)
        (hip := by simpa using extension.insertPoint_inBounds work.ipIn)
      have hnext : next.InBounds extension.ctx.raw := by
        have h := hpreserves (.block next) (by simpa using hnext)
        simpa using h
      let branchProps : GMIRBrCondProperties :=
        { operandSegmentSizes := { elementType := .signless 32, values := #[1, args.size, nextArgs.size] } }
      have hargsNow : ∀ v ∈ args, v.InBounds extension.ctx.raw := by
        intro v hv; exact extension.value_inBounds (hargs v hv)
      have hnextArgsNow : ∀ v ∈ nextArgs, v.InBounds extension.ctx.raw := by
        intro v hv; exact extension.value_inBounds (hnextArgs v hv)
      rlet! (extension, _) ← extension.createOp (OpCode.gmir .g_brcond) #[]
        (#[cmp] ++ args ++ nextArgs) #[dest, next] #[] branchProps (some work.ip)
        (hoper := by
          simp only [Array.forall_mem_append, Array.forall_mem_singleton]
          exact ⟨⟨hcmp, hargsNow⟩, hnextArgsNow⟩)
        (hsucc := by
          intro target htarget
          simp at htarget
          rcases htarget with rfl | rfl
          · exact extension.block_inBounds hdest
          · exact hnext)
        (hip := by simpa using extension.insertPoint_inBounds work.ipIn)
      let combined := work.extension.trans extension
      if isLast then
        work := ⟨combined, work.ip, by
          simpa [combined, ContextExtension.trans] using extension.insertPoint_inBounds work.ipIn⟩
      else
        work := ⟨combined, .atEnd next, by
          have hnextNow : next.InBounds extension.ctx.raw := by grind (ematch := 10)
          simpa [combined, ContextExtension.trans] using hnextNow⟩
    let next := scope.extend work.extension
    eraseSwitch next op (by simpa [next] using work.extension.operation_inBounds hop)

public def convertLLVMSwitches (ctx : WfIRContext OpCode) (root : OperationPtr)
    (hroot : root.InBounds ctx.raw) : Except String {ctx' : WfIRContext OpCode // root.InBounds ctx'.raw} := do
  let mut scope := OperationScope.start ctx
  for op in ctx.raw.operationPtrs do
    if hnot : op.val ∉ scope.deleted then
      let some next := convertLLVMSwitch scope op.val (scope.survives op.val op.property hnot)
        | throw "llvm-to-gmir: cannot translate a switch"
      scope := next
  scope.finish root hroot

end Veir
