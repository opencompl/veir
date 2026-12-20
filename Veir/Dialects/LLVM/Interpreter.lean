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
The result of `llvm.vscale` as an integer of `w` bits, on a target whose `vscale` is `vscale`:
poison if the value does not fit in the result type, as in LLVM.
-/
def Llvm.vscaleValue (vscale w : Nat) : LLVM.Int w :=
  if vscale < 2 ^ w then .val (BitVec.ofNat w vscale) else .poison

/--
The `vscale` a program is interpreted with unless another is given: 2, the smallest one RV64
with the V extension allows, as it requires `VLEN ≥ 128` and `vscale` is `VLEN / 64`.
-/
def Llvm.defaultVscale : Nat := 2

/--
Interprets an LLVM operation using CTrees.

`vscale` is the factor by which the length of a scalable vector such as `vector<[4]xi32>` is
multiplied. It is a parameter of its own and not part of the data layout: a target does not
fix it, it only has to be a positive power of two that stays the same while a program runs.
Fallback to the `Interp` based interpreter for operations that do not rely on non-determinism.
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
  /- `vscale` is only known when a program runs. It is interpreted here and not in
     `Llvm.interpretOp'`, which the constant folder evaluates operations with: folding
     `llvm.vscale` would bake the `vscale` of one target into the program. -/
  | .intr__vscale =>
    match resultTypes.toList, operands.toList with
    | [⟨.integerType intType, _⟩], [] =>
      /- LLVM requires `vscale` to be a positive power of two. -/
      if ¬ vscale.isPowerOfTwo then fail else
      return (#[.int intType.bitwidth (Llvm.vscaleValue vscale intType.bitwidth)], mem, none)
    | _, _ => fail
  | .call => interpretCall Llvm.callInterface properties operands mem
  | other =>
    monadLift (Llvm.interpretOp' other properties resultTypes operands blockOperands mem layout)

end Veir
