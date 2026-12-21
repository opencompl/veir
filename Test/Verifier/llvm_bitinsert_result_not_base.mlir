// RUN: not veir-opt --allow-unregistered-dialect %s 2>&1 | filecheck %s

// The result has the same type as the base.
"builtin.module"() ({
  %base = "test.value"() : () -> !llvm.byte<32>
  %val = "test.value"() : () -> i8
  %off = "test.value"() : () -> i32
  %r = "llvm.bitinsert"(%base, %val, %off) : (!llvm.byte<32>, i8, i32) -> !llvm.byte<64>
}) : () -> ()

// CHECK: llvm.bitinsert: Expected result type to match operand 0 type
