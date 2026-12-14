// RUN: veir-opt %s -p=legalize-riscv64 | filecheck %s
// TODO: Add support to legalize float types less than 64 bits wide.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<void ()>}> ({
    // `f64` is legal.
    %x = "gmir.g_fconstant"() <{value = 1.0 : f64}> : () -> f64
    // CHECK: "gmir.g_fconstant"() <{"value" = 0x3ff0000000000000 : f64}> : () -> f64
    "test.test"(%x) : (f64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
