// RUN: not veir-opt %s 2>&1 | filecheck %s

// The operands must be vectors.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void (i32, i32, vector<4xi1>, i32)>, linkage = #llvm.linkage<external>, sym_name = "f"}> ({
  ^bb0(%a: i32, %b: i32, %m: vector<4xi1>, %evl: i32):
    %r = "llvm.intr.vp.add"(%a, %b, %m, %evl) : (i32, i32, vector<4xi1>, i32) -> i32
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Expected operand 0 to have vector type
