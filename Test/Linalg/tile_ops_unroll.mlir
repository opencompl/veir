// RUN: veir-opt %s -p='linalg-tile-ops{tile-m=0 tile-n=0 tile-k=2 unroll-k=2}' --print-op-generic | filecheck %s
// RUN: %if mlir-opt %{ veir-opt %s -p='linalg-tile-ops{tile-m=0 tile-n=0 tile-k=2 unroll-k=2}' | mlir-opt -o /dev/null %}

// K=11 gives five 2-element tiles and one 1-element tile. Group two full
// tiles per iteration, then handle the leftover full tile and the partial tile.
#lhs = affine_map<(d0, d1, d2) -> (d0, d2)>
#rhs = affine_map<(d0, d1, d2) -> (d2, d1)>
#out = affine_map<(d0, d1, d2) -> (d0, d1)>
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<2x11xi32>, tensor<11x2xi32>, tensor<2x2xi32>) -> tensor<2x2xi32>, sym_name = "matmul"}> ({
  ^bb0(%a: tensor<2x11xi32>, %b: tensor<11x2xi32>, %init: tensor<2x2xi32>):
    %r = "linalg.matmul"(%a, %b, %init) <{indexing_maps = [#lhs, #rhs, #out], operandSegmentSizes = array<i32: 2, 1>}> ({
    ^bb0(%l: i32, %r: i32, %acc: i32):
      %p = "arith.muli"(%l, %r) : (i32, i32) -> i32
      %s = "arith.addi"(%acc, %p) : (i32, i32) -> i32
      "linalg.yield"(%s) : (i32) -> ()
    }) : (tensor<2x11xi32>, tensor<11x2xi32>, tensor<2x2xi32>) -> tensor<2x2xi32>
    "func.return"(%r) : (tensor<2x2xi32>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: %[[ZERO:[^ ]+]] = "arith.constant"() <{"value" = 0 : index}>
// CHECK: %[[GROUP_END:[^ ]+]] = "arith.constant"() <{"value" = 8 : index}>
// CHECK: %[[GROUP_STEP:[^ ]+]] = "arith.constant"() <{"value" = 4 : index}>
// CHECK: %[[MAIN:[^ ]+]] = "scf.for"(%[[ZERO]], %[[GROUP_END]], %[[GROUP_STEP]],
// CHECK-NEXT: ^{{.*}}(%[[IV:[^ ]+]] : index, %[[ACC:[^ ]+]] : tensor<2x2xi32>):
// CHECK: %[[FIRST:[^ ]+]] = "linalg.matmul"({{.*}}, %[[ACC]])
// CHECK: %[[DELTA:[^ ]+]] = "arith.constant"() <{"value" = 2 : index}>
// CHECK: %[[OFFSET:[^ ]+]] = "arith.addi"(%[[IV]], %[[DELTA]])
// CHECK: "tensor.extract_slice"({{.*}}, %[[OFFSET]])
// CHECK: %[[SECOND:[^ ]+]] = "linalg.matmul"({{.*}}, %[[FIRST]])
// CHECK: "scf.yield"(%[[SECOND]])
// CHECK: %[[CLEANUP_START:[^ ]+]] = "arith.constant"() <{"value" = 8 : index}>
// CHECK: %[[FULL_END:[^ ]+]] = "arith.constant"() <{"value" = 10 : index}>
// CHECK: %[[STEP:[^ ]+]] = "arith.constant"() <{"value" = 2 : index}>
// CHECK: %[[CLEANUP:[^ ]+]] = "scf.for"(%[[CLEANUP_START]], %[[FULL_END]], %[[STEP]], %[[MAIN]])
// CHECK: %[[LEFTOVER:[^ ]+]] = "linalg.matmul"
// CHECK: "scf.yield"(%[[LEFTOVER]])
// CHECK: "tensor.extract_slice"{{.*}}"static_offsets" = array<i64: 0, 10>
// CHECK: %[[TAIL:[^ ]+]] = "linalg.matmul"({{.*}}, %[[CLEANUP]])
// CHECK: }) : (tensor<2x1xi32>, tensor<1x2xi32>, tensor<2x2xi32>) -> tensor<2x2xi32>
// CHECK: "func.return"(%[[TAIL]])
