// RUN: veir-opt %s -p='linalg-tile-ops{tile-m=2 tile-n=2 tile-k=3}' --print-op-generic | filecheck %s
// RUN: veir-opt %s -p='linalg-tile-ops{tile-m=1 tile-n=1 tile-k=1}' --print-op-generic | filecheck %s --check-prefix=LOOPS
// RUN: veir-opt %s -p='linalg-tile-ops{tile-m=1 tile-n=1 tile-k=0 unroll-m=3 unroll-n=9}' --print-op-generic | filecheck %s --check-prefix=UNROLL-MN --implicit-check-not='"scf.for"'
// RUN: %if mlir-opt %{ veir-opt %s -p='linalg-tile-ops{tile-m=2 tile-n=2 tile-k=3}' | mlir-opt -o /dev/null %}

// Complete tiles use nested M, N and K loops. The partial K tile takes the
// K loop result as its accumulator before the completed tile is inserted.
#lhs = affine_map<(d0, d1, d2) -> (d0, d2)>
#rhs = affine_map<(d0, d1, d2) -> (d2, d1)>
#out = affine_map<(d0, d1, d2) -> (d0, d1)>
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<3x5xf32>, tensor<5x3xf32>, tensor<3x3xf32>) -> tensor<3x3xf32>, sym_name = "matmul"}> ({
  ^bb0(%a: tensor<3x5xf32>, %b: tensor<5x3xf32>, %init: tensor<3x3xf32>):
    %r = "linalg.matmul"(%a, %b, %init) <{indexing_maps = [#lhs, #rhs, #out], operandSegmentSizes = array<i32: 2, 1>}> ({
    ^bb0(%l: f32, %r: f32, %acc: f32):
      %p = "arith.mulf"(%l, %r) <{fastmath = #arith.fastmath<none>}> : (f32, f32) -> f32
      %s = "arith.addf"(%acc, %p) <{fastmath = #arith.fastmath<none>}> : (f32, f32) -> f32
      "linalg.yield"(%s) : (f32) -> ()
    }) : (tensor<3x5xf32>, tensor<5x3xf32>, tensor<3x3xf32>) -> tensor<3x3xf32>
    "func.return"(%r) : (tensor<3x3xf32>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: "scf.for"
// CHECK: "scf.for"
// CHECK: %[[PARTIAL:[^ ]+]] = "scf.for"
// CHECK: "tensor.extract_slice"{{.*}}"static_offsets" = array<i64: -9223372036854775808, -9223372036854775808>
// CHECK: %[[INNER:[^ ]+]] = "linalg.matmul"
// CHECK: "arith.mulf"
// CHECK: "arith.addf"
// CHECK: "linalg.yield"
// CHECK: }) : (tensor<2x3xf32>, tensor<3x2xf32>, tensor<2x2xf32>) -> tensor<2x2xf32>
// CHECK: "scf.yield"(%[[INNER]])
// CHECK: %[[TILE:[^ ]+]] = "linalg.matmul"({{.*}}, %[[PARTIAL]])
// CHECK: }) : (tensor<2x2xf32>, tensor<2x2xf32>, tensor<2x2xf32>) -> tensor<2x2xf32>
// CHECK: "tensor.insert_slice"(%[[TILE]],
// CHECK: }) : (tensor<1x2xf32>, tensor<2x1xf32>, tensor<1x1xf32>) -> tensor<1x1xf32>
// CHECK: %[[RESULT:[^ ]+]] = "tensor.insert_slice"{{.*}}"static_offsets" = array<i64: 2, 2>
// CHECK: "func.return"(%[[RESULT]]) : (tensor<3x3xf32>) -> ()

// Fully divisible tiling needs just one matmul in the loop nest, regardless of trip count.
// LOOPS-COUNT-3: "scf.for"
// LOOPS: "linalg.matmul"
// LOOPS-NOT: "linalg.matmul"
// LOOPS-NOT: "scf.for"

// Unroll both output axes completely, including a factor larger than the trip count.
// UNROLL-MN-COUNT-9: "linalg.matmul"
// UNROLL-MN-NOT: "linalg.matmul"
