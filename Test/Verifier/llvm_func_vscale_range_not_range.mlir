// RUN: not veir-opt %s 2>&1 | filecheck %s

// The `vscale_range` of a function must be a `#llvm.vscale_range` attribute.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = "2,8"}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.func: expected 'vscale_range' to be a vscale range attribute
