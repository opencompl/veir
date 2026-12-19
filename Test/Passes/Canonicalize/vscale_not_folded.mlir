// RUN: veir-opt %s -p=canonicalize,dce | filecheck %s

// `vscale` is unknown when compiling: `llvm.vscale` has no operand to wait
// for, but it must not be evaluated to the `vscale` of one target.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "f", function_type = !llvm.func<i64 ()>}> ({
    ^bb0():
      %vscale = "llvm.intr.vscale"() : () -> i64
      %four = "llvm.mlir.constant"() <{ "value" = 4 : i64 }> : () -> i64
      %lanes = "llvm.mul"(%vscale, %four) : (i64, i64) -> i64
      "llvm.return"(%lanes) : (i64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:      %[[VSCALE:.*]] = "llvm.intr.vscale"() : () -> i64
// CHECK:      %[[LANES:.*]] = "llvm.mul"(%[[VSCALE]], %{{.*}})
// CHECK-NEXT: "llvm.return"(%[[LANES]])
