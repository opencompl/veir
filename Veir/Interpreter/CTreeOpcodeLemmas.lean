module

public import Veir.Interpreter.CTreeInterpreter
import all Veir.Interpreter.CTreeInterpreter
import all Veir.Interpreter.CTree
import all Veir.Dialects.LLVM.Interpreter
import all Veir.Dialects.GMIR.Interpreter
import all Veir.Dialects.Builtin.Interpreter
import all Veir.Dialects.RISCV.Interpreter

public section

namespace Veir

open _root_.CTree

/-- Lifting a deterministic interpreter outcome introduces no infinite or external behavior. -/
theorem PureOrErr.liftedInterp {EIn CIn : Type} {E : EIn → Type} {C : CIn → Type}
    [ErrorE -< E] [UBE -< E] (outcome : Interp α) :
    PureOrErr (liftM outcome : CTree E C α) := by
  cases outcome <;>
    simp [liftM, monadLift, MonadLift.monadLift, Veir.fail, Veir.ub,
      _root_.CTree.CTree.trigger_def, Bind.bind]
  exact .ret _

/-- The call opcodes, whose interpretation triggers a `CallE` effect. -/
@[expose]
def OpCode.isCall : OpCode → Bool
  | .llvm .call | .func .call | .riscv_cf .call => true
  | _ => false

/-- The LLVM opcode interpreter only returns, chooses, or reports failure/UB, except for a call. -/
theorem Llvm.interpretOpCTree_pureOrErr (code : Llvm) (properties : propertiesOf code)
    (types : Array TypeAttr) (operands : Array RuntimeValue) (successors : Array BlockPtr)
    (memory : MemoryState) (notCall : code ≠ .call) :
    PureOrErr (Llvm.interpretOpCTree (E := CallE ⊕ₑ (ErrorE ⊕ₑ UBE))
      code properties types operands successors memory) := by
  unfold interpretOpCTree
  split
  · split
    · split
      all_goals
        repeat first
        | exact PureOrErr.ret _
        | exact PureOrErr.fail
        | split
        | simp only [CTree.choose_def, CTree.tau_def, Bind.bind, _root_.CTree.CTree.bind_tau,
            _root_.CTree.CTree.bind_ret, Pure.pure, Veir.fail, CTree.trigger_def, _root_.CTree.CTree.bind_vis]
        | apply PureOrErr.tau; intro
    · simpa only [Veir.fail, CTree.trigger_def, Bind.bind, _root_.CTree.CTree.bind_vis] using
        (PureOrErr.fail (E := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) (C := FreezeC) (k := _))
  · exact absurd rfl notCall
  · exact PureOrErr.liftedInterp _

/-- The GMIR opcode interpreter has the same finite return/choice/error shape. -/
theorem GMIR.interpretOpCTree_pureOrErr (code : GMIR) (properties : propertiesOf code)
    (types : Array TypeAttr) (operands : Array RuntimeValue) (successors : Array BlockPtr)
    (memory : MemoryState) :
    PureOrErr (GMIR.interpretOpCTree (E := CallE ⊕ₑ (ErrorE ⊕ₑ UBE))
      code properties types operands successors memory) := by
  unfold interpretOpCTree
  split
  · repeat first
    | exact PureOrErr.ret _
    | exact PureOrErr.fail
    | split
    | simp only [CTree.tau_def, Veir.fail, CTree.trigger_def, Bind.bind,
        _root_.CTree.CTree.bind_vis]
    | apply PureOrErr.tau; intro
  · repeat first
    | exact PureOrErr.ret _
    | exact PureOrErr.fail
    | split
    | simp only [CTree.choose_def, CTree.tau_def, Bind.bind, _root_.CTree.CTree.bind_tau,
        _root_.CTree.CTree.bind_ret, Pure.pure, Veir.fail, CTree.trigger_def, _root_.CTree.CTree.bind_vis]
    | apply PureOrErr.tau; intro
  · apply PureOrErr.bind _ _ (PureOrErr.liftedInterp _)
    rintro ⟨results, mem, action⟩
    dsimp
    split
    · split
      · simp only [CTree.tau_def]
        apply PureOrErr.tau
        intro msb
        exact .ret _
      · exact .ret _
    · exact .ret _
  · exact PureOrErr.liftedInterp _

/-- Builtin conversion choices also terminate at a return, failure, or UB node. -/
theorem Builtin.interpretOpCTree_pureOrErr (code : Builtin) (properties : propertiesOf code)
    (types : Array TypeAttr) (operands : Array RuntimeValue) (successors : Array BlockPtr)
    (memory : MemoryState) :
    PureOrErr (Builtin.interpretOpCTree (E := CallE ⊕ₑ (ErrorE ⊕ₑ UBE))
      code properties types operands successors memory) := by
  unfold interpretOpCTree
  all_goals simp only [Builtin.interpretUnrealizedConversionCastCTree]
  repeat first
  | exact PureOrErr.ret _
  | exact PureOrErr.fail (E := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) (C := FreezeC)
  | split
  | simp only [Builtin.byteToIntCTree, Builtin.intToRegCTree, Builtin.byteToRegCTree,
      CTree.choose_def, CTree.tau_def, Bind.bind,
      _root_.CTree.CTree.bind_tau, _root_.CTree.CTree.bind_ret,
      Pure.pure, Veir.fail, CTree.trigger_def, _root_.CTree.CTree.bind_vis]
  | apply PureOrErr.tau; intro

/-- A RISC-V load lifts a finite memory outcome and then chooses its poison bits. -/
theorem riscvLoadCTree_pureOrErr (imm12 : BitVec 12) (operands : Array RuntimeValue)
    (memory : MemoryState) (bytes : Nat) (extension : LoadExtension) :
    PureOrErr (riscvLoadCTree (E := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) imm12 operands memory bytes extension) := by
  unfold riscvLoadCTree
  split
  · apply PureOrErr.bind _ _ (PureOrErr.liftedInterp _)
    intro value
    simp only [CTree.choose_def, CTree.tau_def, Bind.bind,
      _root_.CTree.CTree.bind_tau, _root_.CTree.CTree.bind_ret]
    apply PureOrErr.tau
    intro bits
    exact .ret _
  · simpa only [Veir.fail, CTree.trigger_def, Bind.bind, _root_.CTree.CTree.bind_vis] using
      (PureOrErr.fail (E := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) (C := FreezeC) (k := _))

/-- RISC-V opcode execution only lifts a finite outcome or executes a finite load choice. -/
theorem Riscv.interpretOpCTree_pureOrErr (code : Riscv) (properties : propertiesOf code)
    (types : Array TypeAttr) (operands : Array RuntimeValue) (successors : Array BlockPtr)
    (memory : MemoryState) :
    PureOrErr (Riscv.interpretOpCTree (E := CallE ⊕ₑ (ErrorE ⊕ₑ UBE))
      code properties types operands successors memory) := by
  unfold interpretOpCTree
  split <;> first
    | exact riscvLoadCTree_pureOrErr _ _ _ _ _
    | exact PureOrErr.liftedInterp _

/-- Raw execution of an opcode other than a call has no visible effects other than failure and UB.
This is a statement about the tree shape, not independence from the input memory. A call triggers
a `CallE` effect, so it is excluded. -/
theorem CTree.interpretOp'_pureOrErr (code : OpCode) (properties : propertiesOf code)
    (types : Array TypeAttr) (operands : Array RuntimeValue) (successors : Array BlockPtr)
    (memory : MemoryState) (regions : Array RegionPtr := #[]) (notCall : code.isCall = false) :
    PureOrErr (CTree.interpretOp' code properties types operands successors memory regions) := by
  cases code <;> rename_i op
  case llvm =>
    exact Llvm.interpretOpCTree_pureOrErr _ _ _ _ _ _ (by rintro rfl; simp [OpCode.isCall] at notCall)
  case func =>
    cases op <;> first
      | exact PureOrErr.liftedInterp _
      | exact absurd notCall (by simp [OpCode.isCall])
  case riscv_cf =>
    cases op <;> first
      | exact PureOrErr.liftedInterp _
      | exact absurd notCall (by simp [OpCode.isCall])
  all_goals simp only [CTree.interpretOp']
  all_goals first
    | exact GMIR.interpretOpCTree_pureOrErr _ _ _ _ _ _
    | exact Builtin.interpretOpCTree_pureOrErr _ _ _ _ _ _
    | exact Riscv.interpretOpCTree_pureOrErr _ _ _ _ _ _
    | exact PureOrErr.liftedInterp _

/-- A call cannot return through `PureOrErr.CanInterpretTo`: its `CallE` effect is neither a
failure nor UB, so a statement about the successful outcomes of an opcode holds for calls. -/
theorem interpretCall_not_canInterpretTo_ok {P : Type} (callOpInterface : CallOpInterface P)
    (properties : P) (operands : Array RuntimeValue) (mem : MemoryState)
    (result : Array RuntimeValue × MemoryState × Option ControlFlowAction) :
    ¬ PureOrErr.CanInterpretTo
      (interpretCall (E := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) (C := FreezeC) callOpInterface properties
        operands mem) (.ok result) := by
  intro h
  have trigger : ∀ (event : CallEIn)
      (k : CallE event → FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction)),
      ¬ PureOrErr.CanInterpretTo
        (CTree.bind (CTree.trigger (SubE := CallE) (E := CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) (C := FreezeC)
          event) k) (.ok result) := by
    intro event k h
    simp [PureOrErr.CanInterpretTo.vis_iff, CTree.trigger_def] at h
  unfold interpretCall at h
  dsimp only at h
  repeat' split at h
  all_goals
    simp only [Bind.bind] at h
    rw [PureOrErr.CanInterpretTo.bind_iff] at h
    simp only [reduceCtorEq, and_false, or_false] at h
    obtain ⟨callee, -, h⟩ := h
    exact trigger _ _ h

end Veir
