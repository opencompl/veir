// RUN: CTREE
// NO_CROSS_CHECK: the translator only accepts bare function names.

// Direct and indirect calls use the same decoded symbol bytes.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "id\FF", function_type = !llvm.func<i32 (i32)>}> ({
  ^entry(%x : i32):
    "llvm.return"(%x) : (i32) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i32 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i32}> : () -> i32
    %x = "llvm.call"(%one) <{callee = @"id\FF"}> : (i32) -> i32
    %p = "llvm.mlir.addressof"() <{global_name = @"id\FF"}> : () -> !llvm.ptr
    %r = "llvm.call"(%p, %x) : (!llvm.ptr, i32) -> i32
    "llvm.return"(%r) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x00000001#32]
