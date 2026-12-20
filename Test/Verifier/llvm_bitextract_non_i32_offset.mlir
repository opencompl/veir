// RUN: not veir-opt --allow-unregistered-dialect %s 2>&1 | filecheck %s

// The offset is always i32, however wide the source is.
"builtin.module"() ({
  %src = "test.value"() : () -> !llvm.byte<64>
  %off = "test.value"() : () -> i64
  %r = "llvm.bitextract"(%src, %off) : (!llvm.byte<64>, i64) -> i8
}) : () -> ()

// CHECK: llvm.bitextract: Expected operand 1 to have type i32, but got i64
