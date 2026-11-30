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
Write the ordinary memory touched by a volatile access, if it is allocated. `llvmStore` checks
the bounds and handles the value's representation and poison bits. Its access UB is ignored
here because a volatile access may instead address MMIO, including address zero. Other
interpreter failures still propagate. Alignment is checked before emitting the volatile event.
-/
private def storeVolatileMemory (mem : MemoryState) (addr : Pointer) (value : RuntimeValue)
    : Interp MemoryState :=
  match mem.llvmStore addr value with
  | .ub _ => .ok mem
  | result => result

/-- Apply an environment's update to the bytes touched by a volatile access. -/
private def applyVolatileMemoryUpdate (mem : MemoryState) (addr : Pointer) {bitwidth : Nat}
    (update : VolatileMemoryUpdate bitwidth) : Interp MemoryState :=
  match update with
  | none => .ok mem
  | some bits => storeVolatileMemory mem addr (.int _ (.val bits))

/-- Ask the environment for a load's value and apply its optional memory side effect. -/
private def interpretVolatileLoad {EIn : Type} {E : EIn → Type}
    [VolatileLoadE -< E] [ErrorE -< E] [UBE -< E]
    (addr : Pointer) (bitwidth : Nat) (mem : MemoryState)
    : CTree E FreezeC (BitVec bitwidth × MemoryState) := do
  let (bits, update) ← CTree.trigger (SubE := VolatileLoadE) ⟨addr, bitwidth⟩
  let mem ← monadLift (applyVolatileMemoryUpdate mem addr (bitwidth := bitwidth) update)
  return (bits, mem)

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
      /- The environment answers the load and may change the addressed memory. -/
      let [.addr addr] := operands.toList | fail
      let .val addr := addr | ub
      let [type] := resultTypes.toList | fail
      monadLift (addr.checkAlignment (Llvm.accessAlignment layout properties.alignment type.val))
      match type.val with
      | .integerType t =>
        let (bits, mem) ← interpretVolatileLoad addr t.bitwidth mem
        return (#[.int t.bitwidth (.val bits)], mem, none)
      | .byteType t =>
        let (bits, mem) ← interpretVolatileLoad addr t.bitwidth mem
        return (#[.byte t.bitwidth (.fromBitVec bits)], mem, none)
      | .llvmPointerType _ =>
        let (bits, mem) ← interpretVolatileLoad addr 64 mem
        return (#[.addr (.val (mem.decode (UInt64.ofBitVec bits)))], mem, none)
      | _ => fail
  | .store =>
    if !properties.volatile_ then
      monadLift (Llvm.interpretOp' .store properties resultTypes operands blockOperands mem layout)
    else do
      /- Store to ordinary memory when allocated, as well as notifying the environment. -/
      let [val, .addr addr] := operands.toList | fail
      let .val addr := addr | ub
      let some type := val.storedType | fail
      monadLift (addr.checkAlignment (Llvm.accessAlignment layout properties.alignment type))
      let some bitwidth := type.bitwidthOfType | fail
      let update ← CTree.trigger (SubE := VolatileStoreE) ⟨addr, val, bitwidth⟩
      let mem ← monadLift (storeVolatileMemory mem addr val)
      let mem ← monadLift (applyVolatileMemoryUpdate mem addr (bitwidth := bitwidth) update)
      return (#[], mem, none)
  | other =>
    monadLift (Llvm.interpretOp' other properties resultTypes operands blockOperands mem layout)

end Veir
