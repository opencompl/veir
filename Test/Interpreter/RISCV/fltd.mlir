// RUN: veir-interpret %s | filecheck %s

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!riscv.reg, !riscv.reg, !riscv.reg)}> ({
    %a = "riscv.li"() <{ value = 1 : i64 }> : () -> !riscv.reg
    %b = "riscv.li"() <{ value = 2 : i64 }> : () -> !riscv.reg
    %c = "riscv.li"() <{ value = 0x7ff8000000000000 : i64 }> : () -> !riscv.reg
    %one = "riscv.fcvtdl"(%a) : (!riscv.reg) -> !riscv.freg
    %two = "riscv.fcvtdl"(%b) : (!riscv.reg) -> !riscv.freg
    %nan = "riscv.fmvdx"(%c) : (!riscv.reg) -> !riscv.freg
    %d = "riscv.fltd"(%one, %two) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    %e = "riscv.fltd"(%two, %one) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    %f = "riscv.fltd"(%nan, %two) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    "func.return"(%d, %e, %f) : (!riscv.reg, !riscv.reg, !riscv.reg) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0000000000000001#64, 0x0000000000000000#64, 0x0000000000000000#64]
