// RUN: not veir-opt --split-input-file %s 2>&1 | filecheck %s

// The bounds of a `vscale_range` are checked as LLVM's verifier checks them.

// The minimum is positive.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 0 : i32, maxRange = 8 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.func: 'vscale_range' minimum must be greater than 0

// -----

// The minimum is a power of two.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 3 : i32, maxRange = 8 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.func: 'vscale_range' minimum must be power-of-two value

// -----

// The minimum does not exceed a nonzero maximum.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 8 : i32, maxRange = 2 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.func: 'vscale_range' minimum cannot be greater than maximum

// -----

// A nonzero maximum is a power of two.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = #llvm.vscale_range<minRange = 2 : i32, maxRange = 6 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.func: 'vscale_range' maximum must be power-of-two value

// -----

// The property is a `#llvm.vscale_range` attribute.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, sym_name = "f", vscale_range = "2,8"}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.func: expected 'vscale_range' to be a vscale range attribute
