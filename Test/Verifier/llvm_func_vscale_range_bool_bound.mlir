// RUN: not veir-opt %s 2>&1 | filecheck %s

// A boolean is an `i1`, not the `i32` a bound of a `vscale_range` must be.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = true, maxRange = 8 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: expected 'minRange' to be of type i32
