// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s --print-op-generic -p=legalize-riscv64,isel-riscv64,reconcile-cast > %t && veir-interpret %t | filecheck %s
// RUN: filecheck %s --check-prefix=ISEL --input-file=%t

// SQLite's range checks of an `i64` converted to a double. `ogt` and `oge` swap the operands of
// `flt.d` and `fle.d`, so their false results would be true without the swap. The bits of a single
// are sign-extended for `li`.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i1, i1, i1, i1, i1, i1)}> ({
    %x = "llvm.mlir.constant"() <{value = -9223372036854775808 : i64}> : () -> i64
    %f = "gmir.g_sitofp"(%x) : (i64) -> f64
    // -2^63 and the doubles next to -2^63 and 2^63.
    %min = "gmir.g_fconstant"() <{value = 0xc3e0000000000000 : f64}> : () -> f64
    %lo = "gmir.g_fconstant"() <{value = 0xc3dfffffffffffff : f64}> : () -> f64
    %hi = "gmir.g_fconstant"() <{value = 0x43dfffffffffffff : f64}> : () -> f64
    %olt = "gmir.g_fcmp"(%f, %lo) <{fastmathFlags = #llvm.fastmath<none>, predicate = 4 : i64}> : (f64, f64) -> i1
    %ogt = "gmir.g_fcmp"(%f, %hi) <{fastmathFlags = #llvm.fastmath<none>, predicate = 2 : i64}> : (f64, f64) -> i1
    %oge = "gmir.g_fcmp"(%f, %lo) <{fastmathFlags = #llvm.fastmath<none>, predicate = 3 : i64}> : (f64, f64) -> i1
    %oge_eq = "gmir.g_fcmp"(%f, %min) <{fastmathFlags = #llvm.fastmath<none>, predicate = 3 : i64}> : (f64, f64) -> i1
    %fs = "gmir.g_sitofp"(%x) : (i64) -> f32
    // -2^63 as a single.
    %min_s = "gmir.g_fconstant"() <{value = 0xdf000000 : f32}> : () -> f32
    %olt_s = "gmir.g_fcmp"(%fs, %min_s) <{fastmathFlags = #llvm.fastmath<none>, predicate = 4 : i64}> : (f32, f32) -> i1
    %oge_s = "gmir.g_fcmp"(%fs, %min_s) <{fastmathFlags = #llvm.fastmath<none>, predicate = 3 : i64}> : (f32, f32) -> i1
    "func.return"(%olt, %ogt, %oge, %oge_eq, %olt_s, %oge_s) : (i1, i1, i1, i1, i1, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x1#1, 0x0#1, 0x0#1, 0x1#1, 0x0#1, 0x1#1]

// ISEL:      %[[X:.*]] = "riscv.li"() <{"value" = -9223372036854775808 : i64}> : () -> !riscv.reg
// ISEL-NEXT: %[[F:.*]] = "riscv.fcvtdl"(%[[X]]) : (!riscv.reg) -> !riscv.freg
// ISEL-NEXT: %[[MIN_BITS:.*]] = "riscv.li"() <{"value" = -4332462841530417152 : i64}> : () -> !riscv.reg
// ISEL-NEXT: %[[MIN:.*]] = "riscv.fmvdx"(%[[MIN_BITS]]) : (!riscv.reg) -> !riscv.freg
// ISEL:      "riscv.fltd"(%[[F]], %[[LO:.*]]) : (!riscv.freg, !riscv.freg) -> !riscv.reg
// ISEL:      "riscv.fltd"(%{{.*}}, %[[F]]) : (!riscv.freg, !riscv.freg) -> !riscv.reg
// ISEL:      "riscv.fled"(%[[LO]], %[[F]]) : (!riscv.freg, !riscv.freg) -> !riscv.reg
// ISEL:      "riscv.fled"(%[[MIN]], %[[F]]) : (!riscv.freg, !riscv.freg) -> !riscv.reg
// ISEL:      %[[FS:.*]] = "riscv.fcvtsl"(%[[X]]) : (!riscv.reg) -> !riscv.freg
// ISEL-NEXT: %[[MIN_S_BITS:.*]] = "riscv.li"() <{"value" = -553648128 : i64}> : () -> !riscv.reg
// ISEL-NEXT: %[[MIN_S:.*]] = "riscv.fmvwx"(%[[MIN_S_BITS]]) : (!riscv.reg) -> !riscv.freg
// ISEL:      "riscv.flts"(%[[FS]], %[[MIN_S]]) : (!riscv.freg, !riscv.freg) -> !riscv.reg
// ISEL:      "riscv.fles"(%[[MIN_S]], %[[FS]]) : (!riscv.freg, !riscv.freg) -> !riscv.reg
