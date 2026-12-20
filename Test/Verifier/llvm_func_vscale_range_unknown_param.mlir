// RUN: not veir-opt %s 2>&1 | filecheck %s

// A `vscale_range` has no parameter but `minRange` and `maxRange`.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 2 : i32, max = 8 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: unknown 'vscale_range' parameter 'max'
