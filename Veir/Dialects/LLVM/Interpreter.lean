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

/-- A nondeterministic `w`-bit byte: any value, with any of its bits poison. -/
def Llvm.chooseByte {EIn : Type} {E : EIn → Type} (w : Nat) : CTree E FreezeC (LLVM.Byte w) := do
  let poison : FreezeC (.mk w) ← CTree.choose (FreezeCIn.mk w)
  let val : FreezeC (.mk w) ← CTree.choose (FreezeCIn.mk w)
  return ⟨val &&& ~~~poison, poison, by simp [BitVec.and_assoc]⟩

/--
The value of a volatile load of `type`: any value of that type, poison included. A volatile
location may be changed by something outside the program, such as a device behind MMIO, so
the load does not return what memory holds.
-/
def Llvm.chooseVolatileLoad {EIn : Type} {E : EIn → Type} [ErrorE -< E]
    (type : TypeAttr) (mem : MemoryState) : CTree E FreezeC RuntimeValue :=
  match type.val with
  | .integerType t => return .int t.bitwidth (← Llvm.chooseByte t.bitwidth).toInt
  | .byteType t => return .byte t.bitwidth (← Llvm.chooseByte t.bitwidth)
  | .llvmPointerType _ => return .addr (mem.ptrOfByte (← Llvm.chooseByte 64))
  | _ => fail

/--
Interprets an LLVM operation using CTrees.
Fallback to the `Interp` based interpreter for operations that do not rely on non-determinism.
-/
def Llvm.interpretOpCTree {EIn : Type} {E : EIn → Type}
    [CallE -< E] [ErrorE -< E] [UBE -< E] (opType : Veir.Llvm) (properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (blockOperands : Array BlockPtr)
    (mem : MemoryState) (layout : DataLayout := .riscv64)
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
  | .call => interpretCall Llvm.callInterface properties operands mem
  | .load => do
    /- The non-volatile semantics supplies the UB of a null, misaligned or out-of-bounds access. -/
    let (results, mem, action) ←
      monadLift (Llvm.interpretOp' .load properties resultTypes operands blockOperands mem layout)
    if !properties.volatile_ then return (results, mem, action)
    let [type] := resultTypes.toList | fail
    return (#[← Llvm.chooseVolatileLoad type mem], mem, action)
  | other =>
    monadLift (Llvm.interpretOp' other properties resultTypes operands blockOperands mem layout)

end Veir
