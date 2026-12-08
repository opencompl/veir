// RUN: not veir-opt %s 2>&1 | filecheck %s

// Only integer vectors can be added.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void (vector<4xf32>, vector<4xf32>, vector<4xi1>, i32)>, linkage = #llvm.linkage<external>, sym_name = "f"}> ({
  ^bb0(%a: vector<4xf32>, %b: vector<4xf32>, %m: vector<4xi1>, %evl: i32):
    %r = "llvm.intr.vp.add"(%a, %b, %m, %evl) : (vector<4xf32>, vector<4xf32>, vector<4xi1>, i32) -> vector<4xf32>
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Expected vector elements to have integer type
