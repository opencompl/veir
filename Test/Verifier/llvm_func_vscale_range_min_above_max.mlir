// RUN: not veir-opt %s 2>&1 | filecheck %s

// LLVM requires the minimum of a `vscale_range` not to exceed a nonzero maximum.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 8 : i32, maxRange = 2 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.func: 'vscale_range' minimum cannot be greater than maximum
