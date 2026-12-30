// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_ROUNDTRIP
//
// `vscale_range` records the values of `vscale` a function may run with. Both
// bounds are powers of two; a maximum of 0 stands for no upper bound, and the
// parameters may come in either order. The bounds are unsigned, so 2^31 is one.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, linkage = #llvm.linkage<external>, sym_name = "bounded", vscale_range = #llvm.vscale_range<minRange = 2 : i32, maxRange = 1024 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
  "llvm.func"() <{function_type = !llvm.func<void ()>, linkage = #llvm.linkage<external>, sym_name = "fixed", vscale_range = #llvm.vscale_range<maxRange = 4 : i32, minRange = 4 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
  "llvm.func"() <{function_type = !llvm.func<void ()>, linkage = #llvm.linkage<external>, sym_name = "unbounded", vscale_range = #llvm.vscale_range<minRange = 1 : i32, maxRange = 0 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
  "llvm.func"() <{function_type = !llvm.func<void ()>, linkage = #llvm.linkage<external>, sym_name = "widest", vscale_range = #llvm.vscale_range<minRange = 2147483648 : i32, maxRange = 2147483648 : i32>}> ({
  ^bb0:
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: "sym_name" = "bounded"{{.*}}"vscale_range" = #llvm.vscale_range<minRange = 2 : i32, maxRange = 1024 : i32>
// CHECK: "sym_name" = "fixed"{{.*}}"vscale_range" = #llvm.vscale_range<minRange = 4 : i32, maxRange = 4 : i32>
// CHECK: "sym_name" = "unbounded"{{.*}}"vscale_range" = #llvm.vscale_range<minRange = 1 : i32, maxRange = 0 : i32>
// CHECK: "sym_name" = "widest"{{.*}}"vscale_range" = #llvm.vscale_range<minRange = -2147483648 : i32, maxRange = -2147483648 : i32>
