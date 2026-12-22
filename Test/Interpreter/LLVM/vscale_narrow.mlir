// RUN: not veir-interpret %s 2>&1 | filecheck %s --check-prefix=INTERP
// RUN: CTREE_CHECK
// NO_CROSS_CHECK: the result is the `vscale` the program runs with, which each tool chooses on its own.

// The result is poison if `vscale` does not fit in the result type: an `i1`
// cannot hold the 2 of RV64, while an `i2` can.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i2 ()>}> ({
    ^bb0():
      %narrow = "llvm.intr.vscale"() : () -> i1
      %wide = "llvm.zext"(%narrow) : (i1) -> i2
      %fits = "llvm.intr.vscale"() : () -> i2
      %sum = "llvm.add"(%wide, %fits) : (i2, i2) -> i2
      "llvm.return"(%sum) : (i2) -> ()
  }) : () -> ()
}) : () -> ()

// INTERP: error: failed to interpret operation
// CTREE: Program output: #[poison]
