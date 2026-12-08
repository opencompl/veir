// RUN: not veir-opt %s 2>&1 | filecheck %s

// The mask and the explicit vector length are mandatory.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void (vector<4xi32>, vector<4xi32>)>, linkage = #llvm.linkage<external>, sym_name = "f"}> ({
  ^bb0(%a: vector<4xi32>, %b: vector<4xi32>):
    %r = "llvm.intr.vp.add"(%a, %b) : (vector<4xi32>, vector<4xi32>) -> vector<4xi32>
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Expected 4 operand(s)
