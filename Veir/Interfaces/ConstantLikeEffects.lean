module

public import Veir.GlobalOpInfo
import all Veir.GlobalOpInfo
import all Veir.IR.OpInfo
import all Veir.Dialects.Arith.OpInfo
import all Veir.Dialects.Builtin.OpInfo
import all Veir.Dialects.Cf.OpInfo
import all Veir.Dialects.Cir.OpInfo
import all Veir.Dialects.Comb.OpInfo
import all Veir.Dialects.Datapath.OpInfo
import all Veir.Dialects.Func.OpInfo
import all Veir.Dialects.GMIR.OpInfo
import all Veir.Dialects.GMIR_RISCV.OpInfo
import all Veir.Dialects.HW.OpInfo
import all Veir.Dialects.IO.OpInfo
import all Veir.Dialects.LLVM.OpInfo
import all Veir.Dialects.LLZK.Felt.OpInfo
import all Veir.Dialects.LLZK.Function.OpInfo
import all Veir.Dialects.LLZK.Include.OpInfo
import all Veir.Dialects.ModArith.OpInfo
import all Veir.Dialects.PDL.OpInfo
import all Veir.Dialects.RISCV.OpInfo
import all Veir.Dialects.RISCV_Cf.OpInfo
import all Veir.Dialects.RISCV_Stack.OpInfo
import all Veir.Dialects.RISCV_RegAlloc.OpInfo
import all Veir.Dialects.RV64.OpInfo
import all Veir.Dialects.SMT.OpInfo
import all Veir.Dialects.Seq.OpInfo
import all Veir.Dialects.Tensor.OpInfo
import all Veir.Dialects.Test.OpInfo
import all Veir.Dialects.Verif.OpInfo

/-!
# Constant-like operations have no memory effects

The docstring of `HasOpInfo.isConstantLike` requires a constant-like operation to
have no memory effects. This file proves that it holds for every dialect.
-/

namespace Veir

public section

/--
  A constant-like operation has no memory effects, as the docstring of
  `HasOpInfo.isConstantLike` requires. The proof goes dialect by dialect, so a
  constant-like op added without an effect-free declaration breaks it.
-/
theorem OpCode.getEffects_eq_none_of_isConstantLike
    (opType : OpCode) (properties : propertiesOf opType)
    (h : opType.isConstantLike = true) :
    HasOpInfo.getEffects opType properties = .none := by
  cases opType with
  -- Dialects whose constant-like ops sit among other ops with effects.
  | llvm op => cases op <;> simp_all [OpCode.isConstantLike, Llvm.isConstantLike,
      HasOpInfo.getEffects, OpCode.getEffects, Llvm.getEffects]
  | riscv op => cases op <;> simp_all [OpCode.isConstantLike, Riscv.isConstantLike,
      HasOpInfo.getEffects, OpCode.getEffects, Riscv.getEffects]
  | gmir op => cases op <;> simp_all [OpCode.isConstantLike, GMIR.isConstantLike,
      HasOpInfo.getEffects, OpCode.getEffects, GMIR.getEffects]
  -- Dialects whose ops all have no effects.
  | arith op => simp [HasOpInfo.getEffects, OpCode.getEffects, Arith.getEffects]
  | mod_arith op => simp [HasOpInfo.getEffects, OpCode.getEffects, Mod_Arith.getEffects]
  | hw op => simp [HasOpInfo.getEffects, OpCode.getEffects, HW.getEffects]
  | cir op => simp [HasOpInfo.getEffects, OpCode.getEffects, Cir.getEffects]
  | felt op => simp [HasOpInfo.getEffects, OpCode.getEffects, Felt.getEffects]
  -- Dialects with no constant-like ops: `h` is `false = true`.
  | riscv_cf op => simp [OpCode.isConstantLike, Riscv_Cf.isConstantLike] at h
  | riscv_stack op => simp [OpCode.isConstantLike, Riscv_Stack.isConstantLike] at h
  | riscv_regalloc op => simp [OpCode.isConstantLike, Riscv_RegAlloc.isConstantLike] at h
  | rv64 op => simp [OpCode.isConstantLike, Rv64.isConstantLike] at h
  | cf op => simp [OpCode.isConstantLike, Cf.isConstantLike] at h
  | comb op => simp [OpCode.isConstantLike, Comb.isConstantLike] at h
  | verif op => simp [OpCode.isConstantLike, Verif.isConstantLike] at h
  | builtin op => simp [OpCode.isConstantLike, Builtin.isConstantLike] at h
  | func op => simp [OpCode.isConstantLike, Func.isConstantLike] at h
  | datapath op => simp [OpCode.isConstantLike, Datapath.isConstantLike] at h
  | pdl op => simp [OpCode.isConstantLike, PDL.isConstantLike] at h
  | io op => simp [OpCode.isConstantLike, Io.isConstantLike] at h
  | gmir_riscv op => simp [OpCode.isConstantLike, GMIR_RISCV.isConstantLike] at h
  | test op => simp [OpCode.isConstantLike, Test.isConstantLike] at h
  | «include» op => simp [OpCode.isConstantLike, LLZK.Include.isConstantLike] at h
  | function op => simp [OpCode.isConstantLike, LLZK.Function.isConstantLike] at h
  | seq op => simp [OpCode.isConstantLike, Seq.isConstantLike] at h
  | tensor op => simp [OpCode.isConstantLike, Tensor.isConstantLike] at h
  | smt op => simp [OpCode.isConstantLike, SMT.isConstantLike] at h

/--
  The contrapositive, in the Boolean form used by `hMem`: an operation with
  memory effects is not constant-like.
-/
theorem OpCode.isConstantLike_eq_false_of_effects
    (opType : OpCode) (properties : propertiesOf opType)
    (h : (HasOpInfo.getEffects opType properties == .none) = false) :
    opType.isConstantLike = false := by
  cases hConst : opType.isConstantLike
  · rfl
  · simp [OpCode.getEffects_eq_none_of_isConstantLike opType properties hConst] at h

end

end Veir
