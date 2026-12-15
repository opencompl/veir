// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!riscv.freg, f32, f32)}> ({
    %x = "llvm.mlir.constant"() <{ "value" = 1.0 : f32 }> : () -> f32
    %r = "builtin.unrealized_conversion_cast"(%x) : (f32) -> !riscv.freg
    %y = "builtin.unrealized_conversion_cast"(%r) : (!riscv.freg) -> f32
    // A register that is not NaN-boxed holds no single.
    %a = "riscv.li"() <{ value = 1 : i64 }> : () -> !riscv.reg
    %unboxed = "riscv.fmvdx"(%a) : (!riscv.reg) -> !riscv.freg
    %z = "builtin.unrealized_conversion_cast"(%unboxed) : (!riscv.freg) -> f32
    "func.return"(%r, %y, %z) : (!riscv.freg, f32, f32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0xffffffff3f800000#64, 0x3f800000#32, poison]
