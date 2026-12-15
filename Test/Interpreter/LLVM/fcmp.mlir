// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the translator does not emit floats.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i1, i1, i1, i1, i1, i1, i1, i1, i1)}> ({
    %min = "llvm.mlir.constant"() <{ "value" = -9223372036854775808 : i64 }> : () -> i64
    %fmin = "llvm.sitofp"(%min) : (i64) -> f64
    // The double just above -2^63, which SQLite compares against.
    %bound = "llvm.mlir.constant"() <{ "value" = 0xc3dfffffffffffff : f64 }> : () -> f64
    %one = "llvm.mlir.constant"() <{ "value" = 1.0 : f64 }> : () -> f64
    %two = "llvm.mlir.constant"() <{ "value" = 2.0 : f64 }> : () -> f64
    %zero = "llvm.mlir.constant"() <{ "value" = 0.0 : f64 }> : () -> f64
    %negzero = "llvm.mlir.constant"() <{ "value" = 0x8000000000000000 : f64 }> : () -> f64
    %nan = "llvm.mlir.constant"() <{ "value" = 0x7ff8000000000000 : f64 }> : () -> f64
    %poison = "llvm.mlir.poison"() : () -> f64
    // olt
    %0 = "llvm.fcmp"(%fmin, %bound) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 4 : i64}> : (f64, f64) -> i1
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
    // A poison operand, and a NaN with `nnan`, give poison.
    %7 = "llvm.fcmp"(%poison, %one) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 4 : i64}> : (f64, f64) -> i1
    %8 = "llvm.fcmp"(%nan, %one) <{"fastmathFlags" = #llvm.fastmath<nnan>, "predicate" = 11 : i64}> : (f64, f64) -> i1
    "func.return"(%0, %1, %2, %3, %4, %5, %6, %7, %8) : (i1, i1, i1, i1, i1, i1, i1, i1, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x1#1, 0x0#1, 0x1#1, 0x1#1, 0x0#1, 0x1#1, 0x0#1, poison, poison]
