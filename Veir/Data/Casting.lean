module

public import Veir.Data.LLVM.Int.Basic
public import Veir.Data.LLVM.Int.Bitblast
public import Veir.Data.LLVM.Byte.Basic
public import Veir.Data.LLVM.Float.Basic
public import Veir.Data.RISCV.Reg.Basic
public import Veir.Data.RISCV.Reg.Float

import all Veir.Data.LLVM.Int.Bitblast
import all Veir.Data.LLVM.Byte.Basic
meta import Veir.Meta.Tactic.BVDecide

public section

/-!
  This file defines the conversions between different types used in lowering passes.
  These represent the semantics of `builtin.unrealized_conversion_cast` operations.
-/


/--
  Cast `LLVM.Int` to `RISCV.Reg`.
-/
def LLVM.Int.toReg (i : Veir.Data.LLVM.Int w) : Veir.Data.RISCV.Reg :=
  match i with
  | .poison => .mk 0#64
  | .val bv => .mk (bv.zeroExtend 64)

/--
  Cast `RISCV.Reg` to `LLVM.Int`.
-/
@[grind]
def RISCV.Reg.toInt (r : Veir.Data.RISCV.Reg) (w : Nat) : Veir.Data.LLVM.Int w :=
  Veir.Data.LLVM.Int.val (BitVec.zeroExtend w r.val)

@[veir_bv_normalize, grind =]
theorem toInt_eq_val {r : Veir.Data.RISCV.Reg} :
    (RISCV.Reg.toInt r 64).getValue = r.val := by
  simp [RISCV.Reg.toInt, Veir.Data.LLVM.Int.getValue]

@[veir_bv_normalize, grind =]
theorem toInt_isPoison {w : Nat} {r : Veir.Data.RISCV.Reg} :
    (RISCV.Reg.toInt r w).isPoison = false := by
  simp [RISCV.Reg.toInt, Veir.Data.LLVM.Int.isPoison]

@[veir_bv_normalize, grind =]
theorem toInt_getValue {w : Nat} {r : Veir.Data.RISCV.Reg} :
    (RISCV.Reg.toInt r w).getValue = (r.val).zeroExtend w := by
  simp [RISCV.Reg.toInt, Veir.Data.LLVM.Int.getValue]

@[veir_bv_normalize, grind =]
theorem val_toReg {w : Nat} {i : Veir.Data.LLVM.Int w} :
    (LLVM.Int.toReg i).val = if h : i.isPoison = true then 0#64 else i.getValue.zeroExtend 64 := by
  simp only [LLVM.Int.toReg, BitVec.truncate_eq_setWidth]
  split
  · simp [Veir.Data.LLVM.Int.isPoison]
  · simp [veir_bv_normalize]

@[simp, grind =]
theorem toReg_toInt_64 {r : Veir.Data.RISCV.Reg} :
    LLVM.Int.toReg (RISCV.Reg.toInt r 64) = r := by
  simp [LLVM.Int.toReg, RISCV.Reg.toInt]

/--
  An integer of at most 64 bits is refined by its round trip through a register.
-/
@[grind .]
theorem LLVM.Int.isRefinedBy_toInt_toReg {w : Nat} (hw : w ≤ 64) (i : Veir.Data.LLVM.Int w) :
    i ⊒ RISCV.Reg.toInt (LLVM.Int.toReg i) w := by
  grind [BitVec.setWidth_setWidth_of_le _ hw]

/--
  Cast `LLVM.Byte` to `RISCV.Reg`.
-/
def LLVM.Byte.toReg (b : Veir.Data.LLVM.Byte w) : Veir.Data.RISCV.Reg :=
  ⟨b.val.zeroExtend 64⟩

/--
  Cast `RISCV.Reg` to `LLVM.Byte`.
-/
@[grind]
def RISCV.Reg.toByte (r : Veir.Data.RISCV.Reg) (w : Nat) : Veir.Data.LLVM.Byte w :=
  ⟨BitVec.zeroExtend w r.val, 0, by simp⟩

@[veir_bv_normalize, grind =]
theorem toByte_eq_val {r : Veir.Data.RISCV.Reg} :
    (RISCV.Reg.toByte r 64).val = r.val := by
  simp [RISCV.Reg.toByte]

@[veir_bv_normalize, grind =]
theorem toByte_val {w : Nat} {r : Veir.Data.RISCV.Reg} :
    (RISCV.Reg.toByte r w).val = (r.val).zeroExtend w := by
  simp [RISCV.Reg.toByte]

/--
  A byte of at most 64 bits is refined by its round trip through a register.
-/
@[grind .]
theorem LLVM.Byte.isRefinedBy_toByte_toReg {w : Nat} (hw : w ≤ 64) (b : Veir.Data.LLVM.Byte w) :
    b ⊒ RISCV.Reg.toByte (LLVM.Byte.toReg b) w := by
  grind [LLVM.Byte.toReg, BitVec.setWidth_setWidth_of_le _ hw]

/-- Casting a non-poison integer to a register zero-extends its value to 64 bits. -/
@[simp]
theorem LLVM.Int.toReg_val {w : Nat} {x : BitVec w} :
    LLVM.Int.toReg (.val x) = ⟨x.zeroExtend 64⟩ := by
  simp [LLVM.Int.toReg]

/-- Casting a byte to a register zero-extends its value to 64 bits and drops its poison mask. -/
theorem LLVM.Byte.toReg_eq {w : Nat} {b : Veir.Data.LLVM.Byte w} :
    LLVM.Byte.toReg b = ⟨b.val.zeroExtend 64⟩ := by
  simp [LLVM.Byte.toReg]

/--
  A byte of at most 64 bits is refined by any filling of its poison bits, even after a round trip
  through a register.
-/
theorem LLVM.Byte.isRefinedBy_toByte_fillPoison {w : Nat} (hw : w ≤ 64)
    (b : Veir.Data.LLVM.Byte w) (chosen : BitVec w) :
    b ⊒ RISCV.Reg.toByte ⟨(b.fillPoison chosen).setWidth 64⟩ w := by
  grind [RISCV.Reg.toByte, Veir.Data.LLVM.Byte.fillPoison, BitVec.setWidth_setWidth_of_le _ hw]

/--
  Cast `LLVM.Byte` to `LLVM.Int`. The result is poison only if every bit is poison, otherwise
  poison bits become zero.
-/
def LLVM.Byte.toFrozenInt (b : Veir.Data.LLVM.Byte w) : Veir.Data.LLVM.Int w :=
  if b.poison = BitVec.allOnes w then .poison else .val b.val

/--
  A poison integer casts to the wholly poison byte, which `llvm.mlir.poison` of a byte type is.
  This is the correctness of `lowerBytePoison` in `llvm-to-gmir`.
-/
@[simp]
theorem LLVM.Byte.fromInt_poison {w : Nat} :
    Veir.Data.LLVM.Byte.fromInt (Veir.Data.LLVM.Int.poison : Veir.Data.LLVM.Int w) =
      Veir.Data.LLVM.Byte.allPoison := by
  simp [Veir.Data.LLVM.Byte.fromInt, Veir.Data.LLVM.Byte.allPoison,
    Veir.Data.LLVM.Int.isPoison]

/--
  An integer cast to a byte and back is unchanged.
-/
@[simp, grind =]
theorem LLVM.Byte.toFrozenInt_fromInt {w : Nat} (h : 0 < w) (x : Veir.Data.LLVM.Int w) :
    LLVM.Byte.toFrozenInt (Veir.Data.LLVM.Byte.fromInt x) = x := by
  cases x <;> simp [LLVM.Byte.toFrozenInt, Veir.Data.LLVM.Byte.fromInt,
    Veir.Data.LLVM.Int.isPoison] <;> grind

/--
  Cast an `LLVM.Float` double to `RISCV.Reg`.
-/
def LLVM.Float.toReg (f : Veir.Data.LLVM.Float .f64) : Veir.Data.RISCV.Reg :=
  match f with
  | .poison => .mk 0#64
  | .val v => .mk v.toBits

/--
  Cast `RISCV.Reg` to an `LLVM.Float` double.
-/
def RISCV.Reg.toFloat (r : Veir.Data.RISCV.Reg) : Veir.Data.LLVM.Float .f64 :=
  .val (.ofBits r.val)

@[simp]
theorem toReg_toFloat {r : Veir.Data.RISCV.Reg} : LLVM.Float.toReg (RISCV.Reg.toFloat r) = r := by
  simp [LLVM.Float.toReg, RISCV.Reg.toFloat]

/--
  Cast an `LLVM.Float` single to `RISCV.Reg`, NaN-boxing a value.
-/
def LLVM.Float.toRegSingle (f : Veir.Data.LLVM.Float .f32) : Veir.Data.RISCV.Reg :=
  match f with
  | .poison => .mk 0#64
  | .val v => Veir.Data.RISCV.boxSingle v

/--
  Cast `RISCV.Reg` to an `LLVM.Float` single. A register that is not NaN-boxed holds no single, so
  it is cast to poison.
-/
def RISCV.Reg.toFloatSingle (r : Veir.Data.RISCV.Reg) : Veir.Data.LLVM.Float .f32 :=
  if Veir.Data.RISCV.isBoxedSingle r then .val (Veir.Data.RISCV.toSingle r) else .poison

@[simp]
theorem toFloatSingle_boxSingle {v : Veir.Data.Float.FloatValue .f32} :
    RISCV.Reg.toFloatSingle (Veir.Data.RISCV.boxSingle v) = .val v := by
  rw [RISCV.Reg.toFloatSingle, ite_eq_left (Veir.Data.RISCV.isBoxedSingle_boxSingle v),
    Veir.Data.RISCV.toSingle_boxSingle]
