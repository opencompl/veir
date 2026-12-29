// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: MLIR_INVALID

"builtin.module"() ({
  "func.func"() <{function_type = () -> (), sym_name = "yield_outside_loop"}> ({
    "scf.yield"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: scf.yield must be inside scf.for
