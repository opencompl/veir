// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_ROUNDTRIP

#lhs = affine_map<(d0, d1, d2) -> (d0, d2)>
#rhs = affine_map<(d0, d1, d2) -> (d2, d1)>
#out = affine_map<(d0, d1, d2) -> (d0, d1)>
#transposed_rhs = affine_map<(d0, d1, d2) -> (d1, d2)>
#broadcast_lhs = affine_map<(d0, d1, d2) -> (d2)>

"builtin.module"() ({
  "func.func"() <{function_type = (tensor<2x3xi32>, tensor<3x4xi32>, tensor<2x4xi32>) -> tensor<2x4xi32>, sym_name = "rectangular"}> ({
  ^bb0(%lhs: tensor<2x3xi32>, %rhs: tensor<3x4xi32>, %init: tensor<2x4xi32>):
    %result = "linalg.matmul"(%lhs, %rhs, %init) <{indexing_maps = [#lhs, #rhs, #out], operandSegmentSizes = array<i32: 2, 1>}> ({
    ^bb0(%a: i32, %b: i32, %acc: i32):
      %product = "arith.muli"(%a, %b) : (i32, i32) -> i32
      %sum = "arith.addi"(%acc, %product) : (i32, i32) -> i32
      "linalg.yield"(%sum) : (i32) -> ()
    }) : (tensor<2x3xi32>, tensor<3x4xi32>, tensor<2x4xi32>) -> tensor<2x4xi32>
    "func.return"(%result) : (tensor<2x4xi32>) -> ()
  }) : () -> ()
  "func.func"() <{function_type = (tensor<2x3xi32>, tensor<4x3xi32>, tensor<2x4xi32>) -> tensor<2x4xi32>, sym_name = "transposed_rhs"}> ({
  ^bb0(%lhs: tensor<2x3xi32>, %rhs: tensor<4x3xi32>, %init: tensor<2x4xi32>):
    %result = "linalg.matmul"(%lhs, %rhs, %init) <{indexing_maps = [#lhs, #transposed_rhs, #out], operandSegmentSizes = array<i32: 2, 1>}> ({
    ^bb0(%a: i32, %b: i32, %acc: i32):
      %product = "arith.muli"(%a, %b) : (i32, i32) -> i32
      %sum = "arith.addi"(%acc, %product) : (i32, i32) -> i32
      "linalg.yield"(%sum) : (i32) -> ()
    }) : (tensor<2x3xi32>, tensor<4x3xi32>, tensor<2x4xi32>) -> tensor<2x4xi32>
    "func.return"(%result) : (tensor<2x4xi32>) -> ()
  }) : () -> ()
  "func.func"() <{function_type = (tensor<3xi32>, tensor<3x4xi32>, tensor<2x4xi32>) -> tensor<2x4xi32>, sym_name = "broadcast_lhs"}> ({
  ^bb0(%lhs: tensor<3xi32>, %rhs: tensor<3x4xi32>, %init: tensor<2x4xi32>):
    %result = "linalg.matmul"(%lhs, %rhs, %init) <{indexing_maps = [#broadcast_lhs, #rhs, #out], operandSegmentSizes = array<i32: 2, 1>}> ({
    ^bb0(%a: i32, %b: i32, %acc: i32):
      %product = "arith.muli"(%a, %b) : (i32, i32) -> i32
      %sum = "arith.addi"(%acc, %product) : (i32, i32) -> i32
      "linalg.yield"(%sum) : (i32) -> ()
    }) : (tensor<3xi32>, tensor<3x4xi32>, tensor<2x4xi32>) -> tensor<2x4xi32>
    "func.return"(%result) : (tensor<2x4xi32>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK-LABEL: "sym_name" = "rectangular"
// CHECK: %[[RECT:[^ ]+]] = "linalg.matmul"
// CHECK-SAME: "indexing_maps" = [affine_map<(d0, d1, d2) -> (d0, d2)>, affine_map<(d0, d1, d2) -> (d2, d1)>, affine_map<(d0, d1, d2) -> (d0, d1)>]
// CHECK-SAME: "operandSegmentSizes" = array<i32: 2, 1>
// CHECK: %[[PRODUCT:[^ ]+]] = "arith.muli"
// CHECK-NEXT: %[[SUM:[^ ]+]] = "arith.addi"(%{{[^,]+}}, %[[PRODUCT]])
// CHECK-NEXT: "linalg.yield"(%[[SUM]]) : (i32) -> ()
// CHECK-NEXT: }) : (tensor<2x3xi32>, tensor<3x4xi32>, tensor<2x4xi32>) -> tensor<2x4xi32>
// CHECK-NEXT: "func.return"(%[[RECT]]) : (tensor<2x4xi32>) -> ()

// CHECK-LABEL: "sym_name" = "transposed_rhs"
// CHECK: %[[TRANSPOSED:[^ ]+]] = "linalg.matmul"
// CHECK-SAME: "indexing_maps" = [affine_map<(d0, d1, d2) -> (d0, d2)>, affine_map<(d0, d1, d2) -> (d1, d2)>, affine_map<(d0, d1, d2) -> (d0, d1)>]
// CHECK-SAME: "operandSegmentSizes" = array<i32: 2, 1>
// CHECK: "linalg.yield"
// CHECK-NEXT: }) : (tensor<2x3xi32>, tensor<4x3xi32>, tensor<2x4xi32>) -> tensor<2x4xi32>
// CHECK-NEXT: "func.return"(%[[TRANSPOSED]]) : (tensor<2x4xi32>) -> ()

// CHECK-LABEL: "sym_name" = "broadcast_lhs"
// CHECK: %[[BROADCAST:[^ ]+]] = "linalg.matmul"
// CHECK-SAME: "indexing_maps" = [affine_map<(d0, d1, d2) -> (d2)>, affine_map<(d0, d1, d2) -> (d2, d1)>, affine_map<(d0, d1, d2) -> (d0, d1)>]
// CHECK-SAME: "operandSegmentSizes" = array<i32: 2, 1>
// CHECK: "linalg.yield"
// CHECK-NEXT: }) : (tensor<3xi32>, tensor<3x4xi32>, tensor<2x4xi32>) -> tensor<2x4xi32>
// CHECK-NEXT: "func.return"(%[[BROADCAST]]) : (tensor<2x4xi32>) -> ()
