// RUN: not veir-opt --split-input-file %s 2>&1 | filecheck %s

// A `#llvm.vscale_range` attribute gives `minRange` and `maxRange` once each, as `i32`s.

// A bound is an `i32`, as in MLIR.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 2 : i64, maxRange = 8 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: expected 'minRange' to be of type i32

// -----

// A boolean is an `i1`, not an `i32`.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 2 : i32, maxRange = true>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: expected 'maxRange' to be of type i32

// -----

// Each parameter is given once.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 2 : i32, minRange = 8 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: 'vscale_range' gives 'minRange' twice

// -----

// There is no parameter but `minRange` and `maxRange`.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 2 : i32, max = 8 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: unknown 'vscale_range' parameter 'max'
