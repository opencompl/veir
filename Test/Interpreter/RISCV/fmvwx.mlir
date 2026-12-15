// RUN: veir-interpret %s | filecheck %s

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> !riscv.freg}> ({
    %a = "riscv.li"() <{ value = 1 : i64 }> : () -> !riscv.reg
    // The upper 32 bits are set: the single is NaN-boxed.
    %b = "riscv.fmvwx"(%a) : (!riscv.reg) -> !riscv.freg
    "func.return"(%b) : (!riscv.freg) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0xffffffff00000001#64]
