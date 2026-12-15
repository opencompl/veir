// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!riscv.freg, f64)}> ({
    %x = "llvm.mlir.constant"() <{ "value" = 1.0 : f64 }> : () -> f64
    %r = "builtin.unrealized_conversion_cast"(%x) : (f64) -> !riscv.freg
    %y = "builtin.unrealized_conversion_cast"(%r) : (!riscv.freg) -> f64
    "func.return"(%r, %y) : (!riscv.freg, f64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x3ff0000000000000#64, 0x3ff0000000000000#64]
