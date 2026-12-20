// RUN: not veir-opt --allow-unregistered-dialect %s 2>&1 | filecheck %s

// LLVM also allows float, pointer and vector results, but only integer and byte results are
// supported here so far.
"builtin.module"() ({
  %src = "test.value"() : () -> !llvm.byte<32>
  %off = "test.value"() : () -> i32
  %r = "llvm.bitextract"(%src, %off) : (!llvm.byte<32>, i32) -> f32
}) : () -> ()

// CHECK: llvm.bitextract: Expected integer or byte result type
