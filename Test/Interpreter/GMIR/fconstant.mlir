// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<f64 ()>}> ({
    %x = "gmir.g_fconstant"() <{value = 1.0 : f64}> : () -> f64
    "llvm.return"(%x) : (f64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x3ff0000000000000#64]
