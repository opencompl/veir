// RUN: veir-opt %s --print-op-generic -p=arith-to-llvm | filecheck %s

// Index constants and additions need index type conversion before lowering.
"builtin.module"() ({
  "func.func"() <{sym_name = "constants", function_type = () -> (index, i32)}> ({
    %idx = "arith.constant"() <{value = 4 : index}> : () -> index
    %int = "arith.constant"() <{value = 4 : i32}> : () -> i32
    %sum = "arith.addi"(%idx, %idx) : (index, index) -> index
    "func.return"(%sum, %int) : (index, i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: %[[IDX:[^ ]+]] = "arith.constant"() <{"value" = 4 : index}> : () -> index
// CHECK: "llvm.mlir.constant"() <{"value" = 4 : i32}> : () -> i32
// CHECK: "arith.addi"(%[[IDX]], %[[IDX]]) : (index, index) -> index
