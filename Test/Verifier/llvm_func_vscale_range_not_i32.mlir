// RUN: not veir-opt %s 2>&1 | filecheck %s

// Both bounds of a `vscale_range` are of type `i32`, as in MLIR.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 2 : i64, maxRange = 8 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: expected 'minRange' to be of type i32
