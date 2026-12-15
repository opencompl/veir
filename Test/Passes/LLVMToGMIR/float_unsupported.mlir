// RUN: veir-opt %s --print-op-generic -p=llvm-to-gmir | filecheck %s

// Float operations on types other than `f32` and `f64`, and `sitofp` from integers wider than
// `i64`, stay in the LLVM dialect.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = (i64, i128) -> (i1, f64)}> ({
  ^bb0(%x: i64, %y: i128):
    %one = "llvm.mlir.constant"() <{ "value" = 1.0 : f16 }> : () -> f16
    %a = "llvm.sitofp"(%x) : (i64) -> f16
    %lt = "llvm.fcmp"(%a, %one) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 4 : i64}> : (f16, f16) -> i1
    %b = "llvm.sitofp"(%y) : (i128) -> f64
    "func.return"(%lt, %b) : (i1, f64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:     "llvm.mlir.constant"() {{.*}} : () -> f16
// CHECK:     "llvm.sitofp"(%{{.*}}) : (i64) -> f16
// CHECK:     "llvm.fcmp"(%{{.*}}, %{{.*}}) {{.*}} : (f16, f16) -> i1
// CHECK:     "llvm.sitofp"(%{{.*}}) : (i128) -> f64
// CHECK-NOT: gmir.
