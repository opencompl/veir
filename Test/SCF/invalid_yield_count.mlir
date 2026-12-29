// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: MLIR_INVALID

"builtin.module"() ({
  "func.func"() <{function_type = (index, index, index, i32) -> i32, sym_name = "missing_yield_value"}> ({
  ^bb0(%lo: index, %hi: index, %step: index, %init: i32):
    %result = "scf.for"(%lo, %hi, %step, %init) ({
    ^bb0(%iv: index, %acc: i32):
      "scf.yield"() : () -> ()
    }) : (index, index, index, i32) -> i32
    "func.return"(%result) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: scf.yield must yield one value per scf.for iter operand
