// RUN: not veir-opt --allow-unregistered-dialect %s 2>&1 | filecheck %s

// `llvm.bitextract` reads from a byte, so an integer source needs a bitcast first.
"builtin.module"() ({
  %src = "test.value"() : () -> i32
  %off = "test.value"() : () -> i32
  %r = "llvm.bitextract"(%src, %off) : (i32, i32) -> i8
}) : () -> ()

// CHECK: llvm.bitextract: Expected operand 0 to have byte type
