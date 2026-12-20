// RUN: not veir-opt %s 2>&1 | filecheck %s

// LLVM requires a nonzero maximum of a `vscale_range` to be a power of two.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 2 : i32, maxRange = 6 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.func: 'vscale_range' maximum must be power-of-two value
