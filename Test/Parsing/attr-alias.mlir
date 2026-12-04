// RUN: VEIR_UNREGISTERED_ROUNDTRIP
// RUN: MLIR_UNREGISTERED_ROUNDTRIP

// Attribute aliases precede the top-level operation, may build on earlier ones, and resolve
// wherever an attribute appears. The printer expands them.
#kind = #vector.kind<add>
#one = 1 : i32
"builtin.module"() ({
  "test.op"() {attribute_name = #kind, other = #one} : () -> ()
}) : () -> ()

// CHECK:      "test.op"() {"attribute_name" = #vector.kind<add>, "other" = 1 : i32} : () -> ()
