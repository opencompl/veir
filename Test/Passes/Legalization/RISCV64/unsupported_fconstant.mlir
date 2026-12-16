// RUN: not veir-opt %s -p=legalize-riscv64 2>&1 | filecheck %s

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<void ()>}> ({
    %x = "gmir.g_fconstant"() <{value = 1.0 : f32}> : () -> f32
    "test.test"(%x) : (f32) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// TODO: Support f32.
// CHECK: unable to legalize gmir.g_fconstant: no legalization rule matches
