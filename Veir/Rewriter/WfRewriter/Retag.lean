module

public import Veir.IR.WellFormed
import all Veir.IR.WellFormed
import all Veir.IR.Fields
import all Veir.IR.Mutators
import all Veir.IR.Basic
import all Veir.IR.OpCode
import Veir.IR.GetSet
import Veir.IR.InBounds

/-! Change the opcode and properties while retaining all SSA and structural fields. -/

namespace Veir

variable {OpInfo : Type} [IsOpCode OpInfo]

public def OperationPtr.retag (op : OperationPtr) (ctx : IRContext OpInfo)
    (kind : OpKind OpInfo) (h : op.InBounds ctx) : IRContext OpInfo :=
  op.set ctx {op.get ctx h with opType := kind.1, properties := kind.2, attrs := DictionaryAttr.empty}

variable {ctx : IRContext OpInfo} {op : OperationPtr} {kind : OpKind OpInfo} {h : op.InBounds ctx}

attribute [local grind _=_]
  OperationPtr.getNextOp!_def OperationPtr.getPrevOp!_def OperationPtr.getParent!_def
  OperationPtr.getAttributes!_def OpOperandPtr.getNextUse!_def OpOperandPtr.getBack!_def
  OpOperandPtr.getOwner!_def OpOperandPtr.getValue!_def BlockOperandPtr.getNextUse!_def
  BlockOperandPtr.getBack!_def BlockOperandPtr.getOwner!_def BlockOperandPtr.getValue!_def
  OpResultPtr.getType!_def OpResultPtr.getFirstUse!_def OpResultPtr.getOwner!_def OpResultPtr.getIndex!_def
  BlockPtr.getParent!_def BlockPtr.getFirstUse!_def BlockPtr.getFirstOp!_def
  BlockPtr.getLastOp!_def BlockPtr.getNextBlock!_def BlockPtr.getPrevBlock!_def
  BlockArgumentPtr.getType!_def BlockArgumentPtr.getFirstUse!_def
  BlockArgumentPtr.getIndex!_def BlockArgumentPtr.getLoc!_def
  BlockArgumentPtr.getOwner!_def RegionPtr.getParent!_def RegionPtr.getFirstBlock!_def
  RegionPtr.getLastBlock!_def

section
setup_grind_with_get_set_definitions
attribute [local grind] OperationPtr.retag

attribute [local grind] BlockOperandPtrPtr.InBounds BlockOperandPtr.InBounds OperationPtr.InBounds
  RegionPtr.InBounds OpResultPtr.InBounds BlockPtr.InBounds OpOperandPtr.InBounds
  BlockArgumentPtr.InBounds

private theorem bounds (ptr : GenericPtr) :
    ptr.InBounds (op.retag ctx kind h) ↔ ptr.InBounds ctx := by
  grind
end

attribute [local grind =] bounds

private theorem OperationPtr.get!_retag (p : OperationPtr) :
    p.get! (op.retag ctx kind h) = if p = op then
      {p.get! ctx with opType := kind.1, properties := kind.2, attrs := DictionaryAttr.empty}
    else p.get! ctx := by
  grind [retag, set, get!]

attribute [local grind =] OperationPtr.get!_retag

@[local grind =] private theorem BlockPtr_same (p : BlockPtr) :
    p.get! (op.retag ctx kind h) = p.get! ctx := rfl

@[local grind =] private theorem RegionPtr_same (p : RegionPtr) :
    p.get! (op.retag ctx kind h) = p.get! ctx := rfl

@[local grind =] private theorem BlockArgumentPtr_same (p : BlockArgumentPtr) :
    p.get! (op.retag ctx kind h) = p.get! ctx := rfl

@[local grind =] private theorem OpOperandPtr_same (p : OpOperandPtr) :
    p.get! (op.retag ctx kind h) = p.get! ctx := by
  unfold OpOperandPtr.get!
  grind

@[local grind =] private theorem BlockOperandPtr_same (p : BlockOperandPtr) :
    p.get! (op.retag ctx kind h) = p.get! ctx := by
  unfold BlockOperandPtr.get!
  grind

@[local grind =] private theorem OpResultPtr_same (p : OpResultPtr) :
    p.get! (op.retag ctx kind h) = p.get! ctx := by
  unfold OpResultPtr.get!
  grind

attribute [local grind] OperationPtr.getNumResults! OperationPtr.getNumOperands!
  OperationPtr.getNumRegions! OperationPtr.getRegion! OperationPtr.getNumSuccessors!
  BlockPtr.getNumArguments! ValuePtr.getFirstUse!
attribute [local grind cases] ValuePtr
attribute [local grind =] Option.maybe_def

section
attribute [local grind] IRContext.FieldsInBounds OpResultPtr.FieldsInBounds BlockArgumentPtr.FieldsInBounds
  OpOperandPtr.FieldsInBounds BlockOperandPtr.FieldsInBounds Operation.FieldsInBounds
  Block.FieldsInBounds RegionPtr.FieldsInBounds BlockOperandPtrPtr.InBounds

private theorem fields :
    ctx.FieldsInBounds → (op.retag ctx kind h).FieldsInBounds := by
  prove_fieldsInBounds_operation ctx
end

attribute [local grind .] fields

public theorem OperationPtr.retag_wellFormed (ctx : IRContext OpInfo) (op : OperationPtr)
    (kind : OpKind OpInfo) (hop : op.InBounds ctx) (hctx : ctx.WellFormed) :
    (op.retag ctx kind hop).WellFormed := by
  have ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hctx
  constructor
  · grind
  · intro val hval
    have ⟨array, harray⟩ := h₂ val (by grind)
    exists array
    simp only [Std.ExtHashSet.filter_empty] at harray ⊢
    apply ValuePtr.DefUse.unchanged harray (ctx' := op.retag ctx kind hop) <;> grind
  · intro blk hblk
    have ⟨array, harray⟩ := h₃ blk (by grind)
    exists array
    simp only [Std.ExtHashSet.filter_empty] at harray ⊢
    apply BlockPtr.DefUse.unchanged harray (ctx' := op.retag ctx kind hop) <;> grind
  · intro blk hblk
    have ⟨array, harray⟩ := h₄ blk (by grind)
    exists array
    apply BlockPtr.OpChain_unchanged harray (ctx' := op.retag ctx kind hop) <;> grind
  · intro reg hreg
    have ⟨array, harray⟩ := h₅ reg (by grind)
    exists array
    apply RegionPtr.blockChain_unchanged harray (ctx' := op.retag ctx kind hop) <;> grind
  · intro op' hop'
    have h_wf := h₆ op' (by grind)
    apply OperationPtr.WellFormed_unchanged h_wf (ctx' := op.retag ctx kind hop) <;> grind (ematch := 12)
  · intro blk hblk
    have h_wf := h₇ blk (by grind)
    apply BlockPtr.WellFormed_unchanged h_wf (ctx' := op.retag ctx kind hop) <;> grind (ematch := 12)
  · intro reg hreg
    have h_wf := h₈ reg (by grind)
    apply RegionPtr.WellFormed_unchanged h_wf (ctx' := op.retag ctx kind hop) <;> grind (ematch := 12)

public def WfRewriter.retag (ctx : WfIRContext OpInfo) (op : OperationPtr)
    (kind : OpKind OpInfo) (h : op.InBounds ctx.raw) : WfIRContext OpInfo :=
  ⟨op.retag ctx.raw kind h, op.retag_wellFormed ctx.raw kind h ctx.wellFormed⟩

/-- Only the root entry changes. It keeps the old results, use chains,
operands, regions and list links, and receives the attributes of a new op. -/
public theorem WfRewriter.retag_eq (ctx : WfIRContext OpInfo) (op : OperationPtr)
    (kind : OpKind OpInfo) (h : op.InBounds ctx.raw) :
    (retag ctx op kind h).raw = {ctx.raw with
      operations := ctx.raw.operations.insert op
        {ctx.raw.operations[op]! with opType := kind.1, properties := kind.2, attrs := DictionaryAttr.empty}} := by
  change op.retag ctx.raw kind h = op.set ctx.raw
    {op.get! ctx.raw with opType := kind.1, properties := kind.2, attrs := DictionaryAttr.empty}
  rw [OperationPtr.get!_eq_get h]
  rfl

end Veir
