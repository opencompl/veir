// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the translator does not emit floats yet.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (f64, f64, f64)}> ({
    %one = "llvm.mlir.constant"() <{ "value" = 1 : i8 }> : () -> i8
    %ones = "llvm.mlir.constant"() <{ "value" = -1 : i8 }> : () -> i8
    // The operand is unsigned: all ones is 255.
    %0 = "llvm.uitofp"(%ones) : (i8) -> f64
    // With `nneg`, an operand with the sign bit set is poison.
    %1 = "llvm.uitofp"(%ones) <{nonNeg}> : (i8) -> f64
    %2 = "llvm.uitofp"(%one) <{nonNeg}> : (i8) -> f64
    "func.return"(%0, %1, %2) : (f64, f64, f64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x406fe00000000000#64, poison, 0x3ff0000000000000#64]
