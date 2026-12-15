// RUN: not veir-opt %s 2>&1 | filecheck %s

"builtin.module"() ({
  %lhs = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
  %rhs = "llvm.mlir.constant"() <{value = 2 : i64}> : () -> i64
  %result = "gmir.g_fcmp"(%lhs, %rhs) <{predicate = 4 : i64}> : (i64, i64) -> i1
}) : () -> ()

// CHECK: Error verifying input program: gmir.g_fcmp: Expected operands to have floating point type
