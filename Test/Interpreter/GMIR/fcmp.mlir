// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i1, i64, i1)}> ({
    %one = "gmir.g_fconstant"() <{value = 1.0 : f64}> : () -> f64
    %two = "gmir.g_fconstant"() <{value = 2.0 : f64}> : () -> f64
    %nan = "gmir.g_fconstant"() <{value = 0x7ff8000000000000 : f64}> : () -> f64
    // olt
    %0 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 4 : i64}> : (f64, f64) -> i1
    // True is 1 in a wider result.
    %1 = "gmir.g_fcmp"(%one, %two) <{fastmathFlags = #llvm.fastmath<none>, predicate = 4 : i64}> : (f64, f64) -> i64
    // A NaN with `nnan` gives poison.
    %2 = "gmir.g_fcmp"(%nan, %one) <{fastmathFlags = #llvm.fastmath<nnan>, predicate = 4 : i64}> : (f64, f64) -> i1
    "func.return"(%0, %1, %2) : (i1, i64, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x1#1, 0x0000000000000001#64, poison]
