// RUN: not veir-opt %s 2>&1 | filecheck %s

// LLVM vectors have a single dimension.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void (vector<2x2xi32>, vector<2x2xi32>, vector<2x2xi1>, i32)>, linkage = #llvm.linkage<external>, sym_name = "f"}> ({
  ^bb0(%a: vector<2x2xi32>, %b: vector<2x2xi32>, %m: vector<2x2xi1>, %evl: i32):
    %r = "llvm.intr.vp.add"(%a, %b, %m, %evl) : (vector<2x2xi32>, vector<2x2xi32>, vector<2x2xi1>, i32) -> vector<2x2xi32>
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Expected a one-dimensional vector
