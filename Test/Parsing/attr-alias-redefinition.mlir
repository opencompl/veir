// RUN: not veir-opt %s 2>&1 | filecheck %s --strict-whitespace
// RUN: MLIR_INVALID

#x = 1 : i32
#x = 2 : i32
"builtin.module"() ({
^bb0:
}) : () -> ()

// CHECK:attr-alias-redefinition.mlir:5:1: error: redefinition of attribute alias id 'x'
// CHECK-NEXT:#x = 2 : i32
// CHECK-NEXT:^
