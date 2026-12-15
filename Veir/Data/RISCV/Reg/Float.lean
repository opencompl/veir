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

end

end Veir.Data.RISCV
