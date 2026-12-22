// RUN: not veir-interpret %s 2>&1 | filecheck %s --check-prefix=INTERP
// RUN: CTREE_CHECK
// NO_CROSS_CHECK: the result is the `vscale` the program runs with, which each tool chooses on its own.

// `llvm.vscale` returns the `vscale` the program runs with, 2 on RV64: the V
// extension guarantees `VLEN >= 128`, and `vscale` is `VLEN / 64`. Only the
// CTree interpreter knows it: the `Interp` one is also what the constant folder
// evaluates operations with, and `vscale` is not a compile-time constant.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i64 ()>}> ({
    ^bb0():
      %vscale = "llvm.intr.vscale"() : () -> i64
      "llvm.return"(%vscale) : (i64) -> ()
  }) : () -> ()
}) : () -> ()

// INTERP: error: failed to interpret operation
// INTERP-NEXT: %vscale = "llvm.intr.vscale"() : () -> i64
// CTREE: Program output: #[0x0000000000000002#64]
