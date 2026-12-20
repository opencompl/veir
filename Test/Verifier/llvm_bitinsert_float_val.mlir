// RUN: not veir-opt --allow-unregistered-dialect %s 2>&1 | filecheck %s

// LLVM also allows float, pointer and vector values, but only integer and byte values are supported
// here so far.
"builtin.module"() ({
  %base = "test.value"() : () -> !llvm.byte<32>
  %val = "test.value"() : () -> f32
  %off = "test.value"() : () -> i32
  %r = "llvm.bitinsert"(%base, %val, %off) : (!llvm.byte<32>, f32, i32) -> !llvm.byte<32>
}) : () -> ()

// CHECK: llvm.bitinsert: Expected operand 1 to have integer or byte type
