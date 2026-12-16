// RUN: not veir-opt %s 2>&1 | filecheck %s

"builtin.module"() ({
  %result = "gmir.g_fconstant"() <{value = 1.0 : f32}> : () -> f64
}) : () -> ()

// CHECK: Error verifying input program: gmir.g_fconstant: Expected result type to be equal to the constant's type
