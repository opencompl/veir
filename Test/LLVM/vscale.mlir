// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_ROUNDTRIP
//
// `llvm.vscale` returns the `vscale` the program runs with, the factor by which the length of
// a scalable vector is multiplied. It takes no operand and returns any integer.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void ()>, linkage = #llvm.linkage<external>, sym_name = "vscale"}> ({
  ^bb0:
    %a = "llvm.intr.vscale"() : () -> i64
    %b = "llvm.intr.vscale"() : () -> i32
    %c = "llvm.intr.vscale"() : () -> i8
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: "llvm.intr.vscale"() : () -> i64
// CHECK: "llvm.intr.vscale"() : () -> i32
// CHECK: "llvm.intr.vscale"() : () -> i8
