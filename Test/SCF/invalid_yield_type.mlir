// RUN: not veir-opt %s 2>&1 | filecheck %s

"builtin.module"() ({
  "func.func"() <{function_type = (index, index, index, i32, i64) -> i32, sym_name = "bad_yield"}> ({
  ^bb0(%lo: index, %hi: index, %step: index, %init: i32, %wrong: i64):
    %r = "scf.for"(%lo, %hi, %step, %init) ({
    ^bb0(%iv: index, %acc: i32):
      "scf.yield"(%wrong) : (i64) -> ()
    }) : (index, index, index, i32) -> i32
    "func.return"(%r) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: scf.for iter operand, block argument, yielded value and result types must match
