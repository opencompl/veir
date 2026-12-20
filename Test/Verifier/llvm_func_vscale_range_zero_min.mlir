// RUN: not veir-opt %s 2>&1 | filecheck %s

// LLVM requires the minimum of a `vscale_range` to be positive.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 0 : i32, maxRange = 8 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.func: 'vscale_range' minimum must be greater than 0
