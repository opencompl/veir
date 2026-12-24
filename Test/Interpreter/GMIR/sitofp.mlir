// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (f64, f64)}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %minus_one = "llvm.mlir.constant"() <{value = -1 : i32}> : () -> i32
    %x = "gmir.g_sitofp"(%one) : (i64) -> f64
    %y = "gmir.g_sitofp"(%minus_one) : (i32) -> f64
    "func.return"(%x, %y) : (f64, f64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x3ff0000000000000#64, 0xbff0000000000000#64]
