module

public import Veir.Data.RISCV.Reg.Basic
public import Veir.Data.Float.IEEE

namespace Veir.Data.RISCV

public section

open Veir.Data.Float

/-!
  # RV64D Double-Precision Floating-Point

  These semantics are written from the RISC-V specification and are not proven equivalent to the
  Sail model. Exception flags are not modelled.
-/

/-- The double whose bits are in `r`. -/
def toDouble (r : Reg) : FloatValue .f64 :=
  .ofBits r.val

/--
  Moves the bits of integer register rs1 to a floating point register.
-/
def fmvdx (rs1 : Reg) : Reg :=
  rs1

/--
  Converts the signed integer in rs1 to a double, rounding to nearest, ties to even.
-/
def fcvtdl (rs1 : Reg) : Reg :=
  ⟨(FloatValue.ofInt FloatFormat.isIEEE_f64 rs1.val.toInt).toBits⟩

/--
  Place the value 1 in register rd if double rs1 is equal to double rs2, else 0 is written to rd.
  A NaN is not equal to any value, including itself.
-/
def feqd (rs2 : Reg) (rs1 : Reg) : Reg :=
  let ord := (toDouble rs1).compare FloatFormat.isIEEE_f64 (toDouble rs2)
  ⟨BitVec.setWidth 64 (BitVec.ofBool (ord == some .eq))⟩

/--
  Place the value 1 in register rd if double rs1 is less than double rs2, else 0 is written to rd.
  A NaN compares as neither less nor equal.
-/
def fltd (rs2 : Reg) (rs1 : Reg) : Reg :=
  let ord := (toDouble rs1).compare FloatFormat.isIEEE_f64 (toDouble rs2)
  ⟨BitVec.setWidth 64 (BitVec.ofBool (ord == some .lt))⟩

/--
  Place the value 1 in register rd if double rs1 is less than or equal to double rs2, else 0 is
  written to rd. A NaN compares as neither less nor equal.
-/
def fled (rs2 : Reg) (rs1 : Reg) : Reg :=
  let ord := (toDouble rs1).compare FloatFormat.isIEEE_f64 (toDouble rs2)
  ⟨BitVec.setWidth 64 (BitVec.ofBool (ord == some .lt || ord == some .eq))⟩

/-!
  # RV64F Single-Precision Floating-Point

  A single in a 64-bit floating point register is NaN-boxed: the upper 32 bits are all ones.
  Single-precision instructions read a register that is not NaN-boxed as the canonical NaN.
-/

/-- The register holding the single `v`, NaN-boxed. -/
def boxSingle (v : FloatValue .f32) : Reg :=
  ⟨-1#32 ++ v.toBits⟩

/-- Whether the upper 32 bits of `r` are all ones. -/
def isBoxedSingle (r : Reg) : Bool :=
  r.val.extractLsb' 32 32 == -1#32

/-- The single in `r`, or the canonical NaN if `r` is not NaN-boxed. -/
def toSingle (r : Reg) : FloatValue .f32 :=
  if isBoxedSingle r then .ofBits (r.val.setWidth 32) else .ofBits 0x7fc00000#32

@[simp]
theorem isBoxedSingle_boxSingle (v : FloatValue .f32) : isBoxedSingle (boxSingle v) = true := by
  have h (b : BitVec 32) : (-1#32 ++ b).extractLsb' 32 32 = -1#32 :=
    BitVec.extractLsb'_append_eq_left
  exact beq_iff_eq.mpr (h v.toBits)

@[simp]
theorem toSingle_boxSingle (v : FloatValue .f32) : toSingle (boxSingle v) = v := by
  have h (b : BitVec 32) : (-1#32 ++ b).setWidth 32 = b := BitVec.setWidth_append_eq_right
  rw [toSingle, ite_eq_left (isBoxedSingle_boxSingle v)]
  exact congrArg FloatValue.ofBits (h v.toBits)

/--
  Moves the low 32 bits of integer register rs1 to a floating point register, NaN-boxed.
-/
def fmvwx (rs1 : Reg) : Reg :=
  boxSingle (.ofBits (rs1.val.setWidth 32))

/--
  Converts the signed integer in rs1 to a single, rounding to nearest, ties to even.
-/
def fcvtsl (rs1 : Reg) : Reg :=
  boxSingle (FloatValue.ofInt FloatFormat.isIEEE_f32 rs1.val.toInt)

/--
  Place the value 1 in register rd if single rs1 is equal to single rs2, else 0 is written to rd.
  A NaN is not equal to any value, including itself.
-/
def feqs (rs2 : Reg) (rs1 : Reg) : Reg :=
  let ord := (toSingle rs1).compare FloatFormat.isIEEE_f32 (toSingle rs2)
  ⟨BitVec.setWidth 64 (BitVec.ofBool (ord == some .eq))⟩

/--
  Place the value 1 in register rd if single rs1 is less than single rs2, else 0 is written to rd.
  A NaN compares as neither less nor equal.
-/
def flts (rs2 : Reg) (rs1 : Reg) : Reg :=
  let ord := (toSingle rs1).compare FloatFormat.isIEEE_f32 (toSingle rs2)
  ⟨BitVec.setWidth 64 (BitVec.ofBool (ord == some .lt))⟩

/--
  Place the value 1 in register rd if single rs1 is less than or equal to single rs2, else 0 is
  written to rd. A NaN compares as neither less nor equal.
-/
def fles (rs2 : Reg) (rs1 : Reg) : Reg :=
  let ord := (toSingle rs1).compare FloatFormat.isIEEE_f32 (toSingle rs2)
  ⟨BitVec.setWidth 64 (BitVec.ofBool (ord == some .lt || ord == some .eq))⟩

end

end Veir.Data.RISCV
