// RUN: veir-interpret %s | filecheck %s

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!riscv.reg, !riscv.reg, !riscv.reg)}> ({
    %a = "riscv.li"() <{ value = 1 : i64 }> : () -> !riscv.reg
    %b = "riscv.li"() <{ value = 2 : i64 }> : () -> !riscv.reg
    %c = "riscv.li"() <{ value = 0x7fc00000 : i64 }> : () -> !riscv.reg
    %one = "riscv.fcvtsl"(%a) : (!riscv.reg) -> !riscv.freg
    %two = "riscv.fcvtsl"(%b) : (!riscv.reg) -> !riscv.freg
    %nan = "riscv.fmvwx"(%c) : (!riscv.reg) -> !riscv.freg
    %d = "riscv.feqs"(%one, %one) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    %e = "riscv.feqs"(%two, %one) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    %f = "riscv.feqs"(%nan, %nan) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    "func.return"(%d, %e, %f) : (!riscv.reg, !riscv.reg, !riscv.reg) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0000000000000001#64, 0x0000000000000000#64, 0x0000000000000000#64]
