// RUN: not veir-opt %s 2>&1 | filecheck %s

// The result is a scalar, not a vector of integers.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void (i64)>, linkage = #llvm.linkage<external>, sym_name = "f"}> ({
  ^bb0(%x: i64):
    %r = "llvm.intr.vscale"() : () -> vector<4xi32>
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Expected result to have integer type
