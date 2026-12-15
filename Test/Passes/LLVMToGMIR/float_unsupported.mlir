// RUN: veir-opt %s --print-op-generic -p=llvm-to-gmir | filecheck %s

// Float operations on types other than `f64`, and `sitofp` from integers wider than `i64`, stay in
// the LLVM dialect.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = (i64, i128) -> (i1, f64)}> ({
  ^bb0(%x: i64, %y: i128):
    %one = "llvm.mlir.constant"() <{ "value" = 1.0 : f32 }> : () -> f32
    %a = "llvm.sitofp"(%x) : (i64) -> f32
    %lt = "llvm.fcmp"(%a, %one) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 4 : i64}> : (f32, f32) -> i1
    %b = "llvm.sitofp"(%y) : (i128) -> f64
    "func.return"(%lt, %b) : (i1, f64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:     "llvm.mlir.constant"() {{.*}} : () -> f32
// CHECK:     "llvm.sitofp"(%{{.*}}) : (i64) -> f32
// CHECK:     "llvm.fcmp"(%{{.*}}, %{{.*}}) {{.*}} : (f32, f32) -> i1
// CHECK:     "llvm.sitofp"(%{{.*}}) : (i128) -> f64
// CHECK-NOT: gmir.
