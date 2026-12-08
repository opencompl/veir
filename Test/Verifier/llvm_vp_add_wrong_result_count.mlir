// RUN: not veir-opt %s 2>&1 | filecheck %s

// There is exactly one result.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void (vector<4xi32>, vector<4xi32>, vector<4xi1>, i32)>, linkage = #llvm.linkage<external>, sym_name = "f"}> ({
  ^bb0(%a: vector<4xi32>, %b: vector<4xi32>, %m: vector<4xi1>, %evl: i32):
    "llvm.intr.vp.add"(%a, %b, %m, %evl) : (vector<4xi32>, vector<4xi32>, vector<4xi1>, i32) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Expected 1 result
