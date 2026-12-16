// RUN: not veir-opt %s 2>&1 | filecheck %s --strict-whitespace
// RUN: MLIR_INVALID

#my.attr = 1 : i32
"builtin.module"() ({
^bb0:
}) : () -> ()

// CHECK:attr-alias-reserved-name.mlir:4:1: error: attribute names with a '.' are reserved for dialect-defined names
// CHECK-NEXT:#my.attr = 1 : i32
// CHECK-NEXT:^
