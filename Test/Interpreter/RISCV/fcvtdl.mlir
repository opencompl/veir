// RUN: veir-interpret %s | filecheck %s

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!riscv.freg, !riscv.freg)}> ({
    %a = "riscv.li"() <{ value = 1 : i64 }> : () -> !riscv.reg
    %b = "riscv.li"() <{ value = -1 : i64 }> : () -> !riscv.reg
    %c = "riscv.fcvtdl"(%a) : (!riscv.reg) -> !riscv.freg
    %d = "riscv.fcvtdl"(%b) : (!riscv.reg) -> !riscv.freg
    "func.return"(%c, %d) : (!riscv.freg, !riscv.freg) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x3ff0000000000000#64, 0xbff0000000000000#64]
