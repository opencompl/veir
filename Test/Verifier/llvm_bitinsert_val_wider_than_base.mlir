// RUN: not veir-opt --allow-unregistered-dialect %s 2>&1 | filecheck %s

// An i64 does not fit in a b32, and LLVM's verifier rejects this too.
"builtin.module"() ({
  %base = "test.value"() : () -> !llvm.byte<32>
  %val = "test.value"() : () -> i64
  %off = "test.value"() : () -> i32
  %r = "llvm.bitinsert"(%base, %val, %off) : (!llvm.byte<32>, i64, i32) -> !llvm.byte<32>
}) : () -> ()

// CHECK: llvm.bitinsert: Expected operand 1 type to be no wider than operand 0 type
