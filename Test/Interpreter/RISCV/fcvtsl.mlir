// RUN: veir-interpret %s | filecheck %s

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!riscv.freg, !riscv.freg)}> ({
    %a = "riscv.li"() <{ value = 1 : i64 }> : () -> !riscv.reg
    %b = "riscv.li"() <{ value = -1 : i64 }> : () -> !riscv.reg
    %c = "riscv.fcvtsl"(%a) : (!riscv.reg) -> !riscv.freg
    %d = "riscv.fcvtsl"(%b) : (!riscv.reg) -> !riscv.freg
    "func.return"(%c, %d) : (!riscv.freg, !riscv.freg) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0xffffffff3f800000#64, 0xffffffffbf800000#64]
