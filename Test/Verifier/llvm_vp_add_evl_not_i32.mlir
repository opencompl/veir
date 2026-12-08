// RUN: not veir-opt %s 2>&1 | filecheck %s

// The explicit vector length is always an `i32`.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void (vector<4xi32>, vector<4xi32>, vector<4xi1>, i64)>, linkage = #llvm.linkage<external>, sym_name = "f"}> ({
  ^bb0(%a: vector<4xi32>, %b: vector<4xi32>, %m: vector<4xi1>, %evl: i64):
    %r = "llvm.intr.vp.add"(%a, %b, %m, %evl) : (vector<4xi32>, vector<4xi32>, vector<4xi1>, i64) -> vector<4xi32>
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Expected operand 3 to be the explicit vector length, of type i32
