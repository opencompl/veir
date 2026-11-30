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
Interprets an LLVM operation using CTrees.
Fallback to the `Interp` based interpreter for operations that do not rely on non-determinism.
-/
def Llvm.interpretOpCTree {EIn : Type} {E : EIn → Type}
    [CallE -< E] [VolatileLoadE -< E] [VolatileStoreE -< E] [ErrorE -< E] [UBE -< E]
    (opType : Veir.Llvm) (properties : propertiesOf opType)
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
  | .load =>
    if !properties.volatile_ then
      monadLift (Llvm.interpretOp' .load properties resultTypes operands blockOperands mem layout)
    else do
      /- The environment answers a volatile load, which does not read `mem`. -/
      let [.addr addr] := operands.toList | fail
      let .val addr := addr | ub
      let [type] := resultTypes.toList | fail
      match type.val with
      | .integerType t =>
        let bits ← CTree.trigger (SubE := VolatileLoadE) ⟨addr, t.bitwidth⟩
        return (#[.int t.bitwidth (.val bits)], mem, none)
      | .byteType t =>
        let bits ← CTree.trigger (SubE := VolatileLoadE) ⟨addr, t.bitwidth⟩
        return (#[.byte t.bitwidth (.fromBitVec bits)], mem, none)
      | .llvmPointerType _ =>
        let bits ← CTree.trigger (SubE := VolatileLoadE) ⟨addr, 64⟩
        return (#[.addr (.val (mem.decode (UInt64.ofBitVec bits)))], mem, none)
      | _ => fail
  | .store =>
    if !properties.volatile_ then
      monadLift (Llvm.interpretOp' .store properties resultTypes operands blockOperands mem layout)
    else do
      /- The environment observes a volatile store, which does not write `mem`. -/
      let [val, .addr addr] := operands.toList | fail
      let .val addr := addr | ub
      CTree.trigger (SubE := VolatileStoreE) ⟨addr, val⟩
      return (#[], mem, none)
  | other =>
    monadLift (Llvm.interpretOp' other properties resultTypes operands blockOperands mem layout)

end Veir
