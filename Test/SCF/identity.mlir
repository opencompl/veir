// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_ROUNDTRIP

"builtin.module"() ({
  "func.func"() <{function_type = (index, index, index) -> (), sym_name = "no_iter_args"}> ({
  ^bb0(%lo: index, %hi: index, %step: index):
    "scf.for"(%lo, %hi, %step) ({
    ^bb0(%iv: index):
      "scf.yield"() : () -> ()
    }) : (index, index, index) -> ()
    "func.return"() : () -> ()
  }) : () -> ()
  "func.func"() <{function_type = (i32, i32, i32, i32, tensor<2xi32>) -> (i32, tensor<2xi32>), sym_name = "two_iter_args"}> ({
  ^bb0(%lo: i32, %hi: i32, %step: i32, %init: i32, %buffer: tensor<2xi32>):
    %sum, %updated = "scf.for"(%lo, %hi, %step, %init, %buffer) ({
    ^bb0(%iv: i32, %acc: i32, %carried: tensor<2xi32>):
      %next = "arith.addi"(%acc, %iv) : (i32, i32) -> i32
      "scf.yield"(%next, %carried) : (i32, tensor<2xi32>) -> ()
    }) : (i32, i32, i32, i32, tensor<2xi32>) -> (i32, tensor<2xi32>)
    "func.return"(%sum, %updated) : (i32, tensor<2xi32>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK-LABEL: "sym_name" = "no_iter_args"
// CHECK: "scf.for"
// CHECK-NEXT: ^{{.*}}(%{{[^ ]+}} : index):
// CHECK-NEXT: "scf.yield"() : () -> ()
// CHECK-NEXT: }) : (index, index, index) -> ()
// CHECK-NEXT: "func.return"() : () -> ()

// CHECK-LABEL: "sym_name" = "two_iter_args"
// CHECK: %[[LOOP:[^ :]+]]:2 = "scf.for"
// CHECK-NEXT: ^{{.*}}(%[[IV:[^ ]+]] : i32, %[[ACC:[^ ]+]] : i32, %[[CARRIED:[^ ]+]] : tensor<2xi32>):
// CHECK-NEXT: %[[NEXT:[^ ]+]] = "arith.addi"(%[[ACC]], %[[IV]]) : (i32, i32) -> i32
// CHECK-NEXT: "scf.yield"(%[[NEXT]], %[[CARRIED]]) : (i32, tensor<2xi32>) -> ()
// CHECK-NEXT: }) : (i32, i32, i32, i32, tensor<2xi32>) -> (i32, tensor<2xi32>)
// CHECK-NEXT: "func.return"(%[[LOOP]]#0, %[[LOOP]]#1) : (i32, tensor<2xi32>) -> ()
