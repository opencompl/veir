// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s --print-op-generic -p=legalize-riscv64,isel-riscv64,reconcile-cast > %t && veir-interpret %t | filecheck %s
// RUN: filecheck %s --check-prefix=ISEL --input-file=%t

// Every predicate, in the order of its number, on operands that are less, equal, greater and
// unordered.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (
      i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1,
      i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1,
      i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1)}> ({
    %one = "gmir.g_fconstant"() <{value = 1.0 : f64}> : () -> f64
    %two = "gmir.g_fconstant"() <{value = 2.0 : f64}> : () -> f64
    %nan = "gmir.g_fconstant"() <{value = 0x7ff8000000000000 : f64}> : () -> f64
    // 1.0 and 2.0.
    %lt0 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 0 : i64}> : (f64, f64) -> i1
    %lt1 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 1 : i64}> : (f64, f64) -> i1
    %lt2 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 2 : i64}> : (f64, f64) -> i1
    %lt3 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 3 : i64}> : (f64, f64) -> i1
    %lt4 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 4 : i64}> : (f64, f64) -> i1
    %lt5 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 5 : i64}> : (f64, f64) -> i1
    %lt6 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 6 : i64}> : (f64, f64) -> i1
    %lt7 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 7 : i64}> : (f64, f64) -> i1
    %lt8 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 8 : i64}> : (f64, f64) -> i1
    %lt9 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 9 : i64}> : (f64, f64) -> i1
    %lt10 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 10 : i64}> : (f64, f64) -> i1
    %lt11 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 11 : i64}> : (f64, f64) -> i1
    %lt12 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 12 : i64}> : (f64, f64) -> i1
    %lt13 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 13 : i64}> : (f64, f64) -> i1
    %lt14 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 14 : i64}> : (f64, f64) -> i1
    %lt15 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 15 : i64}> : (f64, f64) -> i1
    // 1.0 and 1.0.
    %eq0 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 0 : i64}> : (f64, f64) -> i1
    %eq1 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 1 : i64}> : (f64, f64) -> i1
    %eq2 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 2 : i64}> : (f64, f64) -> i1
    %eq3 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 3 : i64}> : (f64, f64) -> i1
    %eq4 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 4 : i64}> : (f64, f64) -> i1
    %eq5 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 5 : i64}> : (f64, f64) -> i1
    %eq6 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 6 : i64}> : (f64, f64) -> i1
    %eq7 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 7 : i64}> : (f64, f64) -> i1
    %eq8 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 8 : i64}> : (f64, f64) -> i1
    %eq9 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 9 : i64}> : (f64, f64) -> i1
    %eq10 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 10 : i64}> : (f64, f64) -> i1
    %eq11 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 11 : i64}> : (f64, f64) -> i1
    %eq12 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 12 : i64}> : (f64, f64) -> i1
    %eq13 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 13 : i64}> : (f64, f64) -> i1
    %eq14 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 14 : i64}> : (f64, f64) -> i1
    %eq15 = "gmir.g_fcmp"(%one, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 15 : i64}> : (f64, f64) -> i1
    // 2.0 and 1.0.
    %gt0 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 0 : i64}> : (f64, f64) -> i1
    %gt1 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 1 : i64}> : (f64, f64) -> i1
    %gt2 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 2 : i64}> : (f64, f64) -> i1
    %gt3 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 3 : i64}> : (f64, f64) -> i1
    %gt4 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 4 : i64}> : (f64, f64) -> i1
    %gt5 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 5 : i64}> : (f64, f64) -> i1
    %gt6 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 6 : i64}> : (f64, f64) -> i1
    %gt7 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 7 : i64}> : (f64, f64) -> i1
    %gt8 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 8 : i64}> : (f64, f64) -> i1
    %gt9 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 9 : i64}> : (f64, f64) -> i1
    %gt10 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 10 : i64}> : (f64, f64) -> i1
    %gt11 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 11 : i64}> : (f64, f64) -> i1
    %gt12 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 12 : i64}> : (f64, f64) -> i1
    %gt13 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 13 : i64}> : (f64, f64) -> i1
    %gt14 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 14 : i64}> : (f64, f64) -> i1
    %gt15 = "gmir.g_fcmp"(%two, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 15 : i64}> : (f64, f64) -> i1
    // 1.0 and NaN.
    %un0 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 0 : i64}> : (f64, f64) -> i1
    %un1 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 1 : i64}> : (f64, f64) -> i1
    %un2 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 2 : i64}> : (f64, f64) -> i1
    %un3 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 3 : i64}> : (f64, f64) -> i1
    %un4 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 4 : i64}> : (f64, f64) -> i1
    %un5 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 5 : i64}> : (f64, f64) -> i1
    %un6 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 6 : i64}> : (f64, f64) -> i1
    %un7 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 7 : i64}> : (f64, f64) -> i1
    %un8 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 8 : i64}> : (f64, f64) -> i1
    %un9 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 9 : i64}> : (f64, f64) -> i1
    %un10 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 10 : i64}> : (f64, f64) -> i1
    %un11 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 11 : i64}> : (f64, f64) -> i1
    %un12 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 12 : i64}> : (f64, f64) -> i1
    %un13 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 13 : i64}> : (f64, f64) -> i1
    %un14 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 14 : i64}> : (f64, f64) -> i1
    %un15 = "gmir.g_fcmp"(%one, %nan) <{fastmathFlags = #llvm.fastmath<none>, predicate = 15 : i64}> : (f64, f64) -> i1
    // `ord` and `uno` of NaN and 1.0.
    %nl7 = "gmir.g_fcmp"(%nan, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 7 : i64}> : (f64, f64) -> i1
    %nl14 = "gmir.g_fcmp"(%nan, %one) <{fastmathFlags = #llvm.fastmath<none>, predicate = 14 : i64}> : (f64, f64) -> i1
    %one_s = "gmir.g_fconstant"() <{value = 1.0 : f32}> : () -> f32
    %eq_s = "gmir.g_fcmp"(%one_s, %one_s) <{fastmathFlags = #llvm.fastmath<none>, predicate = 1 : i64}> : (f32, f32) -> i1
    "func.return"(
      %lt0, %lt1, %lt2, %lt3, %lt4, %lt5, %lt6, %lt7, %lt8, %lt9, %lt10, %lt11, %lt12, %lt13, %lt14,
      %lt15, %eq0, %eq1, %eq2, %eq3, %eq4, %eq5, %eq6, %eq7, %eq8, %eq9, %eq10, %eq11, %eq12, %eq13,
      %eq14, %eq15, %gt0, %gt1, %gt2, %gt3, %gt4, %gt5, %gt6, %gt7, %gt8, %gt9, %gt10, %gt11, %gt12,
      %gt13, %gt14, %gt15, %un0, %un1, %un2, %un3, %un4, %un5, %un6, %un7, %un8, %un9, %un10, %un11,
      %un12, %un13, %un14, %un15, %nl7, %nl14, %eq_s) : (
      i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1,
      i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1,
      i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:      Program output: #[0x0#1, 0x0#1, 0x0#1, 0x0#1, 0x1#1, 0x1#1, 0x1#1, 0x1#1, 0x0#1, 0x0#1, 0x0#1, 0x1#1, 0x1#1, 0x1#1, 0x0#1, 0x1#1,
// CHECK-SAME: 0x0#1, 0x1#1, 0x0#1, 0x1#1, 0x0#1, 0x1#1, 0x0#1, 0x1#1, 0x1#1, 0x0#1, 0x1#1, 0x0#1, 0x1#1, 0x0#1, 0x0#1, 0x1#1,
// CHECK-SAME: 0x0#1, 0x0#1, 0x1#1, 0x1#1, 0x0#1, 0x0#1, 0x1#1, 0x1#1, 0x0#1, 0x1#1, 0x1#1, 0x0#1, 0x0#1, 0x1#1, 0x0#1, 0x1#1,
// CHECK-SAME: 0x0#1, 0x0#1, 0x0#1, 0x0#1, 0x0#1, 0x0#1, 0x0#1, 0x0#1, 0x1#1, 0x1#1, 0x1#1, 0x1#1, 0x1#1, 0x1#1, 0x1#1, 0x1#1,
// CHECK-SAME: 0x0#1, 0x1#1, 0x1#1]

// ISEL-NOT: gmir.
// ISEL:     "riscv.feqs"
// ISEL-NOT: gmir.
