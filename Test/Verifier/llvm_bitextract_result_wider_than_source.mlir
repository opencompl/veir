// RUN: not veir-opt --allow-unregistered-dialect %s 2>&1 | filecheck %s

// An i64 does not fit in a b32, and LLVM's verifier rejects this too.
"builtin.module"() ({
  %src = "test.value"() : () -> !llvm.byte<32>
  %off = "test.value"() : () -> i32
  %r = "llvm.bitextract"(%src, %off) : (!llvm.byte<32>, i32) -> i64
}) : () -> ()

// CHECK: llvm.bitextract: Expected result type to be no wider than operand 0 type
