// RUN: not veir-opt %s -p=legalize-riscv64 2>&1 | filecheck %s

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<void ()>}> ({
    %x = "gmir.g_fconstant"() <{value = 1.0 : f16}> : () -> f16
    "test.test"(%x) : (f16) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// TODO: Support f16.
// CHECK: unable to legalize gmir.g_fconstant: no legalization rule matches
