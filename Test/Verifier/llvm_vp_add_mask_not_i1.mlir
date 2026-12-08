// RUN: not veir-opt %s 2>&1 | filecheck %s

// The mask is a vector of `i1`.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void (vector<4xi32>, vector<4xi32>, vector<4xi8>, i32)>, linkage = #llvm.linkage<external>, sym_name = "f"}> ({
  ^bb0(%a: vector<4xi32>, %b: vector<4xi32>, %m: vector<4xi8>, %evl: i32):
    %r = "llvm.intr.vp.add"(%a, %b, %m, %evl) : (vector<4xi32>, vector<4xi32>, vector<4xi8>, i32) -> vector<4xi32>
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Expected operand 2 to be the mask, of type vector<4xi1>
