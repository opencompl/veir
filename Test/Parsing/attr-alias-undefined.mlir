// RUN: not veir-opt %s --allow-unregistered-dialect 2>&1 | filecheck %s --strict-whitespace
// RUN: MLIR_INVALID

"builtin.module"() ({
    "test.op"() {attribute_name = #map} : () -> ()
}) : () -> ()

// CHECK:attr-alias-undefined.mlir:5:35: error: undefined attribute alias id 'map'
// CHECK-NEXT:    "test.op"() {attribute_name = #map} : () -> ()
// CHECK-NEXT:                                  ^
