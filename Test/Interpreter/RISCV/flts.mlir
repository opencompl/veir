// RUN: veir-interpret %s | filecheck %s

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg)}> ({
    %a = "riscv.li"() <{ value = 1 : i64 }> : () -> !riscv.reg
    %b = "riscv.li"() <{ value = 2 : i64 }> : () -> !riscv.reg
    %c = "riscv.li"() <{ value = 0x7fc00000 : i64 }> : () -> !riscv.reg
    %d = "riscv.li"() <{ value = 0x3f800000 : i64 }> : () -> !riscv.reg
    %one = "riscv.fcvtsl"(%a) : (!riscv.reg) -> !riscv.freg
    %two = "riscv.fcvtsl"(%b) : (!riscv.reg) -> !riscv.freg
    %nan = "riscv.fmvwx"(%c) : (!riscv.reg) -> !riscv.freg
    // The low bits are 1.0, but the register is not NaN-boxed, so it reads as NaN.
    %unboxed = "riscv.fmvdx"(%d) : (!riscv.reg) -> !riscv.freg
    %e = "riscv.flts"(%one, %two) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    %f = "riscv.flts"(%two, %one) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    %g = "riscv.flts"(%nan, %two) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    %h = "riscv.flts"(%unboxed, %two) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    "func.return"(%e, %f, %g, %h) : (!riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0000000000000001#64, 0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64]
