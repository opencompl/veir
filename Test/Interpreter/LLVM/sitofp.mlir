// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the translator does not emit floats yet.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (f64, f64, f64, f64, f32)}> ({
    %one = "llvm.mlir.constant"() <{ "value" = 1 : i64 }> : () -> i64
    %neg = "llvm.mlir.constant"() <{ "value" = -1 : i64 }> : () -> i64
    // 2^53 + 1 lies halfway between two doubles, and rounds to the even one, 2^53.
    %tie = "llvm.mlir.constant"() <{ "value" = 9007199254740993 : i64 }> : () -> i64
    %poison = "llvm.mlir.poison"() : () -> i64
    // The largest i32 rounds up to 2^31 in f32.
    %max = "llvm.mlir.constant"() <{ "value" = 2147483647 : i32 }> : () -> i32
    %0 = "llvm.sitofp"(%one) : (i64) -> f64
    %1 = "llvm.sitofp"(%neg) : (i64) -> f64
    %2 = "llvm.sitofp"(%tie) : (i64) -> f64
    %3 = "llvm.sitofp"(%poison) : (i64) -> f64
    %4 = "llvm.sitofp"(%max) : (i32) -> f32
    "func.return"(%0, %1, %2, %3, %4) : (f64, f64, f64, f64, f32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x3ff0000000000000#64, 0xbff0000000000000#64, 0x4340000000000000#64, poison, 0x4f000000#32]
