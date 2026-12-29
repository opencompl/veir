// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: MLIR_INVALID

// The LHS map has one result, but the LHS tensor has two axes.
#lhs = affine_map<(d0, d1, d2) -> (d2)>
#rhs = affine_map<(d0, d1, d2) -> (d2, d1)>
#out = affine_map<(d0, d1, d2) -> (d0, d1)>

"builtin.module"() ({
  "func.func"() <{function_type = (tensor<2x3xi32>, tensor<3x4xi32>, tensor<2x4xi32>) -> tensor<2x4xi32>, sym_name = "mismatched_rank"}> ({
  ^bb0(%lhs: tensor<2x3xi32>, %rhs: tensor<3x4xi32>, %init: tensor<2x4xi32>):
    %result = "linalg.matmul"(%lhs, %rhs, %init) <{indexing_maps = [#lhs, #rhs, #out], operandSegmentSizes = array<i32: 2, 1>}> ({
    ^bb0(%a: i32, %b: i32, %acc: i32):
      %product = "arith.muli"(%a, %b) : (i32, i32) -> i32
      %sum = "arith.addi"(%acc, %product) : (i32, i32) -> i32
      "linalg.yield"(%sum) : (i32) -> ()
    }) : (tensor<2x3xi32>, tensor<3x4xi32>, tensor<2x4xi32>) -> tensor<2x4xi32>
    "func.return"(%result) : (tensor<2x4xi32>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: linalg.matmul: indexing map result must match operand rank
