// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_UNREGISTERED_ROUNDTRIP
"builtin.module"() ({
  "func.func"() <{function_type = (!cuda_tile.ptr<i1>) -> (), sym_name = "main"}> ({
    ^bb0(%arg0: !cuda_tile.ptr<i1>):
      %0 = "test.test"() : () -> !cuda_tile.ptr<i1>
      "func.return"() : () -> ()
  }) : () -> ()

  // Pointers to integer and floating-point numbers.
  %p1 = "test.test"() : () -> !cuda_tile.ptr<i1>
  %pf = "test.test"() : () -> !cuda_tile.ptr<f32>
  %pb = "test.test"() : () -> !cuda_tile.ptr<bf16>

  // Rank-0 tiles, including the `i4` element type that pointers cannot use.
  %s = "test.test"() : () -> !cuda_tile.tile<f32>
  %i4 = "test.test"() : () -> !cuda_tile.tile<i4>

  // Ranked tiles of numbers.
  %t1 = "test.test"() : () -> !cuda_tile.tile<8xf32>
  %t2 = "test.test"() : () -> !cuda_tile.tile<8x4xi32>

  // Tiles whose elements are pointers. Tile IR also accepts the nested short
  // form `ptr<...>`, which is the spelling `cuda-tile-opt` prints.
  %tp = "test.test"() : () -> !cuda_tile.tile<!cuda_tile.ptr<f32>>
  %tps = "test.test"() : () -> !cuda_tile.tile<8x!cuda_tile.ptr<i32>>
  %tp_short = "test.test"() : () -> !cuda_tile.tile<ptr<f32>>
  %tps_short = "test.test"() : () -> !cuda_tile.tile<8xptr<i32>>
}) : () -> ()

// CHECK:      "builtin.module"() ({
// CHECK-NEXT:   ^{{.*}}():
// CHECK-NEXT:     "func.func"() <{"function_type" = (!cuda_tile.ptr<i1>) -> (), "sym_name" = "main"}> ({
// CHECK-NEXT:       ^{{.*}}(%{{.*}} : !cuda_tile.ptr<i1>):
// CHECK-NEXT:         %{{.*}} = "test.test"() : () -> !cuda_tile.ptr<i1>
// CHECK-NEXT:         "func.return"() : () -> ()
// CHECK-NEXT:     }) : () -> ()
// CHECK-NEXT:     %{{.*}} = "test.test"() : () -> !cuda_tile.ptr<i1>
// CHECK-NEXT:     %{{.*}} = "test.test"() : () -> !cuda_tile.ptr<f32>
// CHECK-NEXT:     %{{.*}} = "test.test"() : () -> !cuda_tile.ptr<bf16>
// CHECK-NEXT:     %{{.*}} = "test.test"() : () -> !cuda_tile.tile<f32>
// CHECK-NEXT:     %{{.*}} = "test.test"() : () -> !cuda_tile.tile<i4>
// CHECK-NEXT:     %{{.*}} = "test.test"() : () -> !cuda_tile.tile<8xf32>
// CHECK-NEXT:     %{{.*}} = "test.test"() : () -> !cuda_tile.tile<8x4xi32>
// CHECK-NEXT:     %{{.*}} = "test.test"() : () -> !cuda_tile.tile<!cuda_tile.ptr<f32>>
// CHECK-NEXT:     %{{.*}} = "test.test"() : () -> !cuda_tile.tile<8x!cuda_tile.ptr<i32>>
// CHECK-NEXT:     %{{.*}} = "test.test"() : () -> !cuda_tile.tile<!cuda_tile.ptr<f32>>
// CHECK-NEXT:     %{{.*}} = "test.test"() : () -> !cuda_tile.tile<8x!cuda_tile.ptr<i32>>
// CHECK-NEXT: }) : () -> ()
