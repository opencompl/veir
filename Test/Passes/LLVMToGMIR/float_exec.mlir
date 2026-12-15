// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: veir-opt %s --print-op-generic -p=llvm-to-gmir > %t
// RUN: filecheck %s --input-file=%t --check-prefix=GMIR
// RUN: veir-interpret %t | filecheck %s
// RUN: veir-opt %s --print-op-generic -p=riscv > %t.riscv
// RUN: filecheck %s --input-file=%t.riscv --check-prefix=RISCV
// RUN: veir-interpret %t.riscv | filecheck %s

// The `i32` source is sign-extended: -1 converts to -1.0, which is less than 2.0.

// GMIR:     "gmir.g_fconstant"() <{"value" = 0x4000000000000000 : f64}> : () -> f64
// GMIR:     "gmir.g_sitofp"(%{{.*}}) : (i64) -> f64
// GMIR:     "gmir.g_sitofp"(%{{.*}}) : (i32) -> f64
// GMIR:     "gmir.g_fcmp"(%{{.*}}, %{{.*}}) <{{{.*}}"predicate" = 4 : i64}> : (f64, f64) -> i1
// GMIR:     "gmir.g_fconstant"() <{"value" = 0x40000000 : f32}> : () -> f32
// GMIR:     "gmir.g_sitofp"(%{{.*}}) : (i64) -> f32
// GMIR:     "gmir.g_sitofp"(%{{.*}}) : (i32) -> f32
// GMIR:     "gmir.g_fcmp"(%{{.*}}, %{{.*}}) <{{{.*}}"predicate" = 4 : i64}> : (f32, f32) -> i1
// GMIR-NOT: "llvm.

// RISCV:     riscv.fmvdx
// RISCV:     riscv.fcvtdl
// RISCV:     riscv.fltd
// RISCV:     riscv.fltd
// RISCV:     riscv.fled
// RISCV:     riscv.fmvwx
// RISCV:     riscv.fcvtsl
// RISCV:     riscv.flts
// RISCV:     riscv.flts
// RISCV:     riscv.fles
// RISCV-NOT: gmir.
// RISCV-NOT: "llvm.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i1, i1, i1, i1, i1, i1)}> ({
    %one = "llvm.mlir.constant"() <{ "value" = 1 : i64 }> : () -> i64
    %m1 = "llvm.mlir.constant"() <{ "value" = -1 : i32 }> : () -> i32
    %two = "llvm.mlir.constant"() <{ "value" = 2.0 : f64 }> : () -> f64
    %a = "llvm.sitofp"(%one) : (i64) -> f64
    %b = "llvm.sitofp"(%m1) : (i32) -> f64
    %lt = "llvm.fcmp"(%a, %two) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 4 : i64}> : (f64, f64) -> i1
    %gt = "llvm.fcmp"(%a, %two) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 2 : i64}> : (f64, f64) -> i1
    %ge = "llvm.fcmp"(%b, %two) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 3 : i64}> : (f64, f64) -> i1
    %two_s = "llvm.mlir.constant"() <{ "value" = 2.0 : f32 }> : () -> f32
    %c = "llvm.sitofp"(%one) : (i64) -> f32
    %d = "llvm.sitofp"(%m1) : (i32) -> f32
    %lt_s = "llvm.fcmp"(%c, %two_s) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 4 : i64}> : (f32, f32) -> i1
    %gt_s = "llvm.fcmp"(%c, %two_s) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 2 : i64}> : (f32, f32) -> i1
    %ge_s = "llvm.fcmp"(%d, %two_s) <{"fastmathFlags" = #llvm.fastmath<none>, "predicate" = 3 : i64}> : (f32, f32) -> i1
    "func.return"(%lt, %gt, %ge, %lt_s, %gt_s, %ge_s) : (i1, i1, i1, i1, i1, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x1#1, 0x0#1, 0x0#1, 0x1#1, 0x0#1, 0x0#1]
