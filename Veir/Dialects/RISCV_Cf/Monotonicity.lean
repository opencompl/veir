module

public import Veir.Interpreter.Refinement.MonoTactic
public import Veir.Interpreter.CTreeRefinement.Monotone

import all Veir.Interpreter.Basic
import all Veir.Dialects.RISCV_Cf.OpInfo
import all Veir.Interpreter.Refinement.Basic
import all Veir.Interpreter.Interp
import all Veir.Interpreter.CTreeInterpreter

public section

/-!
# Monotonicity of the `riscv_cf` interpreter

`riscv_cf.branch` and `riscv_cf.return` pass their operands on. The conditional branches read
registers, which refine only to themselves, and pass a slice of their operands on. `func` and
`call` fail and `unreachable` is undefined behavior. None touches memory, so each returns the refined
memory it is given.

A `riscv_cf` opcode runs its `Interp` semantics in CTrees, so it meets its CTree obligation as well,
on top of the conformance of its results.
-/

namespace Veir

/-- A register operand of an array is one of its refinements too. -/
theorem RuntimeValue.getElem?_reg_of_arrayIsRefinedBy {a b : Array RuntimeValue} (h : a ⊒ b)
    {i : Nat} {r : Data.RISCV.Reg} (hi : a[i]? = some (.reg r)) : b[i]? = some (.reg r) := by
  obtain ⟨v', h0, hv⟩ := RuntimeValue.getElem?_of_arrayIsRefinedBy h hi
  rwa [RuntimeValue.reg_of_isRefinedBy hv] at h0

/-- Closes a goal whose source fails or that relates the same results. -/
local macro "rcf_close" h:ident m:ident : tactic => `(tactic| simp [Interp.isRefinedBy,
  OperationResult.isRefinedBy, Bind.bind, Interp.liftM_none_eq, ControlFlowAction.optionIsRefinedBy,
  ControlFlowAction.isRefinedBy, $h:ident, RuntimeValue.arrayIsRefinedBy_extract $h:ident,
  RuntimeValue.arrayIsRefinedBy_extract_size $h:ident, $m:ident])

/-- A `riscv_cf` operation is monotone in its operands and its memory. -/
instance riscv_cf_monotone (op : Riscv_Cf) : InterpretOp'Monotone (.riscv_cf op) where
  monotone _ _ _ _ _ _ _ h hMem := by
    simp only [interpretOp']
    cases op <;> simp only [Riscv_Cf.interpretOp']
    case func | call | unreachable | branch | «return» =>
      first | (rcf_close h hMem; done) | (split <;> rcf_close h hMem)
    -- The branches on one register.
    case beqz | bnez =>
      split
      · split
        · next r hr =>
          simp only [RuntimeValue.getElem?_reg_of_arrayIsRefinedBy h hr]
          split
          · split <;> rcf_close h hMem
          · rcf_close h hMem
        · rcf_close h hMem
      · rcf_close h hMem
    -- The branches on two registers.
    all_goals
      split
      · split
        · next r hr =>
          simp only [RuntimeValue.getElem?_reg_of_arrayIsRefinedBy h hr]
          split
          · next r' hr' =>
            simp only [RuntimeValue.getElem?_reg_of_arrayIsRefinedBy h hr']
            split
            · split <;> rcf_close h hMem
            · rcf_close h hMem
          · rcf_close h hMem
        · rcf_close h hMem
      · rcf_close h hMem

/-- A `riscv_cf` opcode other than `riscv_cf.call` runs its `Interp` semantics in CTrees. A call
triggers a `CallE` effect on its arguments, so refined arguments make a different call. -/
instance [ResultsConform (.riscv_cf .func)] : InterpretCTreeMonotone (.riscv_cf .func) := ⟨.of_lift fun _ _ _ _ _ _ => rfl⟩
instance [ResultsConform (.riscv_cf .branch)] : InterpretCTreeMonotone (.riscv_cf .branch) := ⟨.of_lift fun _ _ _ _ _ _ => rfl⟩
instance [ResultsConform (.riscv_cf .beqz)] : InterpretCTreeMonotone (.riscv_cf .beqz) := ⟨.of_lift fun _ _ _ _ _ _ => rfl⟩
instance [ResultsConform (.riscv_cf .bnez)] : InterpretCTreeMonotone (.riscv_cf .bnez) := ⟨.of_lift fun _ _ _ _ _ _ => rfl⟩
instance [ResultsConform (.riscv_cf .beq)] : InterpretCTreeMonotone (.riscv_cf .beq) := ⟨.of_lift fun _ _ _ _ _ _ => rfl⟩
instance [ResultsConform (.riscv_cf .bne)] : InterpretCTreeMonotone (.riscv_cf .bne) := ⟨.of_lift fun _ _ _ _ _ _ => rfl⟩
instance [ResultsConform (.riscv_cf .blt)] : InterpretCTreeMonotone (.riscv_cf .blt) := ⟨.of_lift fun _ _ _ _ _ _ => rfl⟩
instance [ResultsConform (.riscv_cf .bge)] : InterpretCTreeMonotone (.riscv_cf .bge) := ⟨.of_lift fun _ _ _ _ _ _ => rfl⟩
instance [ResultsConform (.riscv_cf .bltu)] : InterpretCTreeMonotone (.riscv_cf .bltu) := ⟨.of_lift fun _ _ _ _ _ _ => rfl⟩
instance [ResultsConform (.riscv_cf .bgeu)] : InterpretCTreeMonotone (.riscv_cf .bgeu) := ⟨.of_lift fun _ _ _ _ _ _ => rfl⟩
instance [ResultsConform (.riscv_cf .unreachable)] : InterpretCTreeMonotone (.riscv_cf .unreachable) := ⟨.of_lift fun _ _ _ _ _ _ => rfl⟩
instance [ResultsConform (.riscv_cf .«return»)] : InterpretCTreeMonotone (.riscv_cf .«return») := ⟨.of_lift fun _ _ _ _ _ _ => rfl⟩

end Veir

end
