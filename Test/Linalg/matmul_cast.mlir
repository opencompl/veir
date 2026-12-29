// RUN: VEIR_ROUNDTRIP
// RUN: sed -e 's/cast_unsigned/cast_signed/g' -e 's/arith.extui/arith.extsi/g' %s | veir-opt --print-op-generic | filecheck %s --check-prefix=SIGNED
// RUN: sed -e 's/cast = #linalg.type_fn<cast_unsigned>, //g' -e 's/arith.extui/arith.extsi/g' %s | veir-opt --print-op-generic | filecheck %s --check-prefix=DEFAULT
// RUN: sed 's/type_fn<cast_unsigned>/type_fn<invalid>/g' %s | not veir-opt 2>&1 | filecheck %s --check-prefix=INVALID
// RUN: sed 's/#linalg.type_fn<cast_unsigned>/1 : i32/g' %s | not veir-opt 2>&1 | filecheck %s --check-prefix=WRONG-TYPE
// RUN: %if mlir-opt %{ veir-opt %s --print-op-generic | mlir-opt -o /dev/null %}

#lhs = affine_map<(d0, d1, d2) -> (d0, d2)>
#rhs = affine_map<(d0, d1, d2) -> (d2, d1)>
#out = affine_map<(d0, d1, d2) -> (d0, d1)>
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<2x2xi8>, tensor<2x2xi8>, tensor<2x2xi32>) -> tensor<2x2xi32>, sym_name = "matmul"}> ({
  ^bb0(%a: tensor<2x2xi8>, %b: tensor<2x2xi8>, %init: tensor<2x2xi32>):
    %r = "linalg.matmul"(%a, %b, %init) <{cast = #linalg.type_fn<cast_unsigned>, indexing_maps = [#lhs, #rhs, #out], operandSegmentSizes = array<i32: 2, 1>}> ({
    ^bb0(%left: i8, %right: i8, %acc: i32):
      %l = "arith.extui"(%left) : (i8) -> i32
      %h = "arith.extui"(%right) : (i8) -> i32
      %p = "arith.muli"(%l, %h) : (i32, i32) -> i32
      %s = "arith.addi"(%acc, %p) : (i32, i32) -> i32
      "linalg.yield"(%s) : (i32) -> ()
    }) : (tensor<2x2xi8>, tensor<2x2xi8>, tensor<2x2xi32>) -> tensor<2x2xi32>
    "func.return"(%r) : (tensor<2x2xi32>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: "linalg.matmul"
// CHECK-SAME: "cast" = #linalg.type_fn<cast_unsigned>
// CHECK: "arith.extui"
// SIGNED: "linalg.matmul"
// SIGNED-SAME: "cast" = #linalg.type_fn<cast_signed>
// SIGNED: "arith.extsi"
// DEFAULT-NOT: "cast" =
// DEFAULT: "linalg.matmul"
// DEFAULT-NOT: "cast" =
// INVALID: expected 'cast_signed' or 'cast_unsigned' in #linalg.type_fn
// WRONG-TYPE: expected a #linalg.type_fn attribute for 'cast'
