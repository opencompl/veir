// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the translator does not emit floats.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (f32, f64)}> ({
    %one = "llvm.mlir.poison"() : () -> f32
    %two = "llvm.mlir.poison"() : () -> f64
    "func.return"(%one, %two) : (f32, f64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: #[poison, poison]
