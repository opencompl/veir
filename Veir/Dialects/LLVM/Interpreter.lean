module

public import Veir.Interpreter.RuntimeValue
public import Veir.Interpreter.Memory
public import Veir.Interpreter.VariableState
public import Veir.Interpreter.CTree
public import Veir.DataLayout.RISCV64
public import Veir.Dialects.LLVM.OpInfo

public section

open CTree
open Veir.Data
/-!
  # CTree-based LLVM Interpreter

  This file contains relevant effects and
  a simple CTree interpreter for a subset of LLVM operations.
-/

namespace Veir

/--
The result of `llvm.vscale` as an integer of `w` bits, in a program that runs with `vscale`. It is
poison if the value does not fit in the result type.
-/
def Llvm.vscaleValue (vscale w : Nat) : LLVM.Int w :=
  if vscale < 2 ^ w then .val (BitVec.ofNat w vscale) else .poison

/--
Unless otherwise specified, default `vscale` is 2, the smallest one allowed by RV64 and RVV.
-/
def Llvm.defaultVscale : Nat := 2

/--
Interprets an LLVM operation using CTrees.
Fallback to the `Interp` based interpreter for operations that do not rely on non-determinism.

`vscale` is the scaling factor of a scalable vector.
In LLVM, it has to be a positive power of two that stays the same while a program runs,
and is only known at runtime.
-/
@[single_eq]
def Llvm.interpretOpCTree {EIn : Type} {E : EIn → Type}
    [CallE -< E] [ErrorE -< E] [UBE -< E] (opType : Veir.Llvm) (properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (blockOperands : Array BlockPtr)
    (mem : MemoryState) (layout : DataLayout := .riscv64)
    (vscale : Nat := Llvm.defaultVscale)
    : CTree E FreezeC (((Array RuntimeValue) × MemoryState × Option ControlFlowAction)) :=
  match opType with
  | .freeze => do
    let [val] := operands.toList | fail
    match val with
    | .int w val =>
        if let .val _ := val then
          return (#[.int w val], mem, none)
        else
          let (bv : FreezeC (.mk w)) ← CTree.choose (FreezeCIn.mk w)
          return (#[.int w (LLVM.Int.val bv)], mem, none)
    | .byte w val =>
        let bv : FreezeC (.mk w) ← CTree.choose (FreezeCIn.mk w)
        return (#[.byte w (.fromBitVec (val.fillPoison bv))], mem, none)
    | .addr .poison =>
        let address : FreezeC (.mk 64) ← CTree.choose (FreezeCIn.mk 64)
        return (#[.addr (.val ⟨UInt64.ofBitVec address⟩)], mem, none)
    | .addr (.val p) => return (#[.addr (.val p)], mem, none)
    | _ => fail
  /- `vscale` is only known when a program runs, and is interpreted here (and not in
     `Llvm.interpretOp'`) to avoid constant folding, which would fix the `vscale`. -/
  | .intr__vscale =>
    match resultTypes.toList, operands.toList with
    | [⟨.integerType intType, _⟩], [] =>
      /- In LLVM `vscale` must be a positive power of two. -/
      if ¬ vscale.isPowerOfTwo then fail else
      return (#[.int intType.bitwidth (Llvm.vscaleValue vscale intType.bitwidth)], mem, none)
    | _, _ => fail
  | .call => interpretCall Llvm.callInterface properties operands mem
  | other =>
    monadLift (Llvm.interpretOp' other properties resultTypes operands blockOperands mem layout)

end Veir
