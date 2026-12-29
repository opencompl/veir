// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: MLIR_INVALID

"builtin.module"() ({
  "func.func"() <{function_type = (index, index, i32) -> (), sym_name = "bad_step_type"}> ({
  ^bb0(%lo: index, %hi: index, %step: i32):
    "scf.for"(%lo, %hi, %step) ({
    ^bb0(%iv: index):
      "scf.yield"() : () -> ()
    }) : (index, index, i32) -> ()
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: scf.for bounds and step must have the same type
