// RUN: veir-opt %s -p=legalize-riscv64 | filecheck %s

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<void ()>}> ({
    %x = "gmir.g_fconstant"() <{value = 1.0 : f64}> : () -> f64
    %olt = "gmir.g_fcmp"(%x, %x) <{fastmathFlags = #llvm.fastmath<none>, predicate = 4 : i64}> : (f64, f64) -> i1
    // CHECK:      "gmir.g_fcmp"({{.*}}) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 4 : i64}> : (f64, f64) -> i64
    // CHECK-NEXT: "gmir.g_trunc"({{.*}}) : (i64) -> i1
    %y = "gmir.g_fconstant"() <{value = 1.0 : f32}> : () -> f32
    %single = "gmir.g_fcmp"(%y, %y) <{fastmathFlags = #llvm.fastmath<none>, predicate = 4 : i64}> : (f32, f32) -> i1
    // CHECK:      "gmir.g_fcmp"({{.*}}) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 4 : i64}> : (f32, f32) -> i64
    // CHECK-NEXT: "gmir.g_trunc"({{.*}}) : (i64) -> i1
    "test.test"(%olt, %single) : (i1, i1) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
