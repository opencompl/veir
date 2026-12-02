module

public import Veir.Interpreter.NoFail

public section

/-!
# Ensure that no verified op fails

Either an op code proves that it does not fail or we assume it via an axiom.
-/

namespace Veir

/--
Assume that the CTree of every verified opcode does not fail on conforming operands.

This axiom makes it easy to identify proofs that depend on opcodes for
which the absence of failure was not yet established.
-/
axiom OpCode.noFail_assumed (opType : OpCode) : opType.NoFail

instance (priority := low) (opType : OpCode) : NoFail opType := by
  cases opType <;> rename_i op <;> cases op <;>
    first
      | infer_instance
      | exact ⟨OpCode.noFail_assumed _⟩

end Veir

end
