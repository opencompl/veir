// RUN: veir-opt %s -p=legalize-riscv64 | filecheck %s
// TODO: Add support to legalize float types less than 32 bits wide.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<void ()>}> ({
    // `f32` and `f64` are legal.
    %x = "gmir.g_fconstant"() <{value = 1.0 : f64}> : () -> f64
    // CHECK: "gmir.g_fconstant"() <{"value" = 0x3ff0000000000000 : f64}> : () -> f64
    %y = "gmir.g_fconstant"() <{value = 1.0 : f32}> : () -> f32
    // CHECK: "gmir.g_fconstant"() <{"value" = 0x3f800000 : f32}> : () -> f32
    "test.test"(%x, %y) : (f64, f32) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
