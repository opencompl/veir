// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the translator does not emit floats yet.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i1, i1, i1, i1, i1, i1, i1, i1, i1, i1)}> ({
    // -2^63 and the double just above it.
    %min = "llvm.mlir.constant"() <{ "value" = 0xc3e0000000000000 : f64 }> : () -> f64
    %bound = "llvm.mlir.constant"() <{ "value" = 0xc3dfffffffffffff : f64 }> : () -> f64
    %one = "llvm.mlir.constant"() <{ "value" = 1.0 : f64 }> : () -> f64
    %two = "llvm.mlir.constant"() <{ "value" = 2.0 : f64 }> : () -> f64
    %zero = "llvm.mlir.constant"() <{ "value" = 0.0 : f64 }> : () -> f64
    %negzero = "llvm.mlir.constant"() <{ "value" = 0x8000000000000000 : f64 }> : () -> f64
    %nan = "llvm.mlir.constant"() <{ "value" = 0x7ff8000000000000 : f64 }> : () -> f64
    %inf = "llvm.mlir.constant"() <{ "value" = 0x7ff0000000000000 : f64 }> : () -> f64
    %poison = "llvm.mlir.poison"() : () -> f64
    // olt
    %0 = "llvm.fcmp"(%min, %bound) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 4 : i64}> : (f64, f64) -> i1
    // ogt
    %1 = "llvm.fcmp"(%one, %two) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 2 : i64}> : (f64, f64) -> i1
    // oge
    %2 = "llvm.fcmp"(%two, %two) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 3 : i64}> : (f64, f64) -> i1
    // oeq: the two zeros are equal.
    %3 = "llvm.fcmp"(%negzero, %zero) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 1 : i64}> : (f64, f64) -> i1
    // olt, ult and ord with a NaN.
    %4 = "llvm.fcmp"(%nan, %one) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 4 : i64}> : (f64, f64) -> i1
    %5 = "llvm.fcmp"(%nan, %one) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 11 : i64}> : (f64, f64) -> i1
    %6 = "llvm.fcmp"(%nan, %one) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 7 : i64}> : (f64, f64) -> i1
    // A poison operand, a NaN with `nnan` and an infinity with `ninf` give poison.
    %7 = "llvm.fcmp"(%poison, %one) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 4 : i64}> : (f64, f64) -> i1
    %8 = "llvm.fcmp"(%nan, %one) <{"fastmathFlags" = #llvm.fastmath<nnan>, "predicate" = 11 : i64}> : (f64, f64) -> i1
    %9 = "llvm.fcmp"(%inf, %one) <{"fastmathFlags" = #llvm.fastmath<ninf>, "predicate" = 2 : i64}> : (f64, f64) -> i1
    "func.return"(%0, %1, %2, %3, %4, %5, %6, %7, %8, %9) : (i1, i1, i1, i1, i1, i1, i1, i1, i1, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x1#1, 0x0#1, 0x1#1, 0x1#1, 0x0#1, 0x1#1, 0x0#1, poison, poison, poison]
