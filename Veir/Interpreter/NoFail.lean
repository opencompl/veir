module

public import Veir.Verifier
public import Veir.Interpreter.CTreeInterpreter
import all Veir.Interpreter.CTree

public section

/-!
# Interpreted verified operations do not fail
-/

open CTree

namespace Veir

/-! ## The CTrees that can fail -/

/--
`CTree.MayFail t` holds when `t` can fail: some finite path through its choices, and through
whatever its effects may answer, reaches an `ErrorE` effect.
-/
inductive CTree.MayFail {EIn CIn R : Type} {E : EIn → Type} {C : CIn → Type} [ErrorE -< E] :
    CTree E C R → Prop where
  /-- A tree that triggers an error fails. -/
  | fail (k : E (Subeffect.mapEff ErrorE E ErrorEIn.mk) → CTree E C R) :
      MayFail (CTree.vis (Subeffect.mapEff ErrorE E ErrorEIn.mk) k)
  /-- A choice fails when one of its branches fails. -/
  | tau (c : C1In ⊕ CIn) k : ∀ x, MayFail (k x) → MayFail (CTree.tauG c k)
  /-- A visible effect fails when its continuation fails on one of the answers. -/
  | vis (e : EIn) (k : E e → CTree E C R) (x : E e) : MayFail (k x) → MayFail (CTree.vis e k)

namespace CTree.MayFail

variable {EIn CIn R : Type} {E : EIn → Type} {C : CIn → Type} [ErrorE -< E]

/-- An interpreter failure fails. -/
@[simp, grind .]
theorem fail_self : MayFail (Veir.fail : CTree E C R) := by
  simp only [Veir.fail, CTree.trigger_def, Bind.bind, CTree.CTree.bind_vis]
  exact .fail _

/-- A lifted `Interp` computation that fails fails. -/
theorem monadLift_of_isFail [UBE -< E] {x : Interp R} (h : x.isFail = true) :
    MayFail (monadLift x : CTree E C R) := by
  cases x <;> simp_all [Interp.isFail, monadLift, MonadLift.monadLift]

/-- A lifted `Interp` computation that cannot fail does not fail in `Interp`. -/
theorem isFail_eq_false_of_not_monadLift [UBE -< E] {x : Interp R}
    (h : ¬ MayFail (monadLift x : CTree E C R)) : x.isFail = false := by
  cases hx : x.isFail
  · rfl
  · exact absurd (monadLift_of_isFail hx) h

end CTree.MayFail

/-! ## Verified operations do not fail -/

/--
Assert for a given opcode that a verified operation matching this opcode does not fail when its
operands conform to the types its verifier permits.
-/
def OpCode.NoFail (opType : OpCode) : Prop :=
  ∀ (ctx : WfIRContext OpCode) (op : OperationPtr) (opIn : op.InBounds ctx.raw),
    op.getOpType ctx.raw opIn = opType →
    op.Verified ctx opIn →
    ∀ (operands : Array RuntimeValue) (mem : MemoryState),
      RuntimeValue.ArrayConforms operands (op.getOperandTypes! ctx.raw) →
      ¬ CTree.MayFail (op.interpretCTree opIn operands mem)

/--
`NoFail opType` holds when no verified operation of opcode `opType` fails on conforming operands,
as `OpCode.NoFail` states it.
-/
class NoFail (opType : OpCode) : Prop where
  noFail : opType.NoFail

/-- The CTree of a verified operation does not fail on operands that conform to its types. -/
theorem interpretCTree_not_mayFail {op : OperationPtr} {ctx : WfIRContext OpCode}
    {opIn : op.InBounds ctx.raw}
    (noFail : (op.getOpType ctx.raw opIn).NoFail)
    (opVerif : op.Verified ctx opIn)
    (conforms : RuntimeValue.ArrayConforms operands (op.getOperandTypes! ctx.raw))
    (mem : MemoryState) :
    ¬ CTree.MayFail (op.interpretCTree opIn operands mem) :=
  noFail ctx op opIn rfl opVerif operands mem conforms

end Veir

end
