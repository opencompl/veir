// RUN: not veir-opt %s 2>&1 | filecheck %s

// A `vscale_range` gives each of its two parameters once.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 2 : i32, minRange = 8 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: 'vscale_range' gives 'minRange' twice
