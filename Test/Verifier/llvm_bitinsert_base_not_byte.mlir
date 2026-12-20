// RUN: not veir-opt --allow-unregistered-dialect %s 2>&1 | filecheck %s

// `llvm.bitinsert` writes into a byte, so an integer base needs a bitcast first.
"builtin.module"() ({
  %base = "test.value"() : () -> i32
  %val = "test.value"() : () -> i8
  %off = "test.value"() : () -> i32
  %r = "llvm.bitinsert"(%base, %val, %off) : (i32, i8, i32) -> i32
}) : () -> ()

// CHECK: llvm.bitinsert: Expected operand 0 to have byte type
