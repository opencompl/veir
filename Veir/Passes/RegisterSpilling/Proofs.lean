module

public import Veir.Interpreter.Basic
public import Veir.Interpreter.Refinement.Basic
public import Veir.Verifier
public import Veir.Dialects.RISCV_RegAlloc.InterpreterLemmas
import all Veir.Passes.RegisterSpilling.RegisterSpilling

public section

namespace Veir

/-!
  # Register spilling: spill and reload

  The spilling pass saves a value with `riscv_regalloc.spill` to a stack slot and brings it
  back with `riscv_regalloc.reload`. This file proves, against the interpreter, that this pair
  returns the value that was saved (`spill_reload_roundtrip`), and states that spilling a block
  preserves its semantics (`RegisterSpilling.spillBlock_preservesSemantics`, not yet proven).
-/

/--
A value saved with `riscv_regalloc.spill` is given back unchanged by a `riscv_regalloc.reload`
of the slot the spill returned. This is the pair of operations the spilling pass inserts to
spill and reload a value.
-/
theorem spill_reload_roundtrip (mem mem' : MemoryState) (operands slot : Array RuntimeValue)
    (action : Option ControlFlowAction) (spillTypes reloadTypes : Array TypeAttr)
    (spillBlocks reloadBlocks : Array BlockPtr)
    (h : interpretOp' (.riscv_regalloc .spill) () spillTypes operands spillBlocks mem =
      .ok (slot, mem', action)) :
    interpretOp' (.riscv_regalloc .reload) () reloadTypes slot reloadBlocks mem' =
      .ok (operands, mem', none) := by
  simp only [interpretOp'] at h ⊢
  cases hs : Riscv_RegAlloc.interpretOp' .spill () spillTypes operands spillBlocks with
  | none => simp [hs] at h
  | some r =>
    rw [hs] at h
    cases h
    simp [Riscv_RegAlloc.reloading_returns_spilled_value hs]

/--
Spilling a block preserves its semantics: interpreting the operations of `block` is refined by
interpreting the operations of the spilled block.

Informally: `interpretOpList block.ops ⊒ interpretOpList (spillBlock block).ops`.

The two runs start from related states (`hstate`) and end in related states with the same
control flow action. `mapping` sends every value of `ctx` to the value of the same name in
`newCtx` (`hmapping`): spilling only adds operations, so the values of the original block keep
their names.

This theorem is private because `spillBlock` is private to its module.
-/
private theorem RegisterSpilling.spillBlock_preservesSemantics
    {ctx newCtx : WfIRContext OpCode} {root : OperationPtr} (hVerif : newCtx.Verified root)
    {block : BlockPtr} (blockIn : block.InBounds ctx.raw) (blockIn' : block.InBounds newCtx.raw)
    {numRegisters : Nat} {slots : Std.HashMap ValuePtr ValuePtr}
    (hspill : spillBlock ctx block numRegisters = .ok (newCtx, slots))
    {mapping : ValueMapping ctx newCtx} (hmapping : ∀ value, (mapping value).val = value.val)
    {state : InterpreterState ctx} {state' : InterpreterState newCtx}
    (hstate : state.isRefinedBy state' mapping) :
    Interp.isRefinedBy
      (fun (r : InterpreterState ctx × Option ControlFlowAction)
           (r' : InterpreterState newCtx × Option ControlFlowAction) =>
        r.1.isRefinedBy r'.1 mapping ∧ ControlFlowAction.optionIsRefinedBy r.2 r'.2)
      (interpretOpList (block.operationList ctx.raw).toList state
        (by grind [BlockPtr.operationListWF, BlockPtr.OpChain]))
      (interpretOpList (block.operationList newCtx.raw).toList state'
        (by grind [BlockPtr.operationListWF, BlockPtr.OpChain])) := by
  sorry

theorem preserve (h: spillBlock ctx block numRegisters = .ok (newCtx, slots)) : In

end Veir
