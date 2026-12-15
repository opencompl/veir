// RUN: veir-opt %s -p=legalize-riscv64 | filecheck %s

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<void ()>}> ({
    %x_i64 = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %wide = "gmir.g_sitofp"(%x_i64) : (i64) -> f64
    // CHECK: "gmir.g_sitofp"(%{{.*}}) : (i64) -> f64

    %x_i32 = "llvm.mlir.constant"() <{value = 1 : i32}> : () -> i32
    %narrow = "gmir.g_sitofp"(%x_i32) : (i32) -> f64
    // CHECK:      %[[EXT:.*]] = "gmir.g_sext"(%{{.*}}) : (i32) -> i64
    // CHECK-NEXT: "gmir.g_sitofp"(%[[EXT]]) : (i64) -> f64

    %single = "gmir.g_sitofp"(%x_i64) : (i64) -> f32
    // CHECK: "gmir.g_sitofp"(%{{.*}}) : (i64) -> f32

    "test.test"(%wide, %narrow, %single) : (f64, f64, f32) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
