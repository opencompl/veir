// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s --print-op-generic -p=riscv > %t && veir-interpret %t | filecheck %s

// Defined `i1` loads require zero padding: the bytes 0 and 1 give false and
// true. An `i1` store zero-extends to a byte, so it masks the truncated value
// 7 before `riscv.sb`. Read that stored byte as `i8` to catch writing 7
// instead of 1, including incorrect padding bits.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i64 ()>}> ({
    ^bb0():
      %one = "llvm.mlir.constant"() <{ "value" = 1 : i64 }> : () -> i64
      %two = "llvm.mlir.constant"() <{ "value" = 2 : i64 }> : () -> i64
      %buf = "llvm.alloca"(%one) <{ "elem_type" = i64 }> : (i64) -> !llvm.ptr
      %init = "llvm.mlir.constant"() <{ "value" = 7 : i64 }> : () -> i64
      "llvm.store"(%init, %buf) : (i64, !llvm.ptr) -> ()
      %seven = "llvm.load"(%buf) : (!llvm.ptr) -> i64
      %false_byte = "llvm.mlir.constant"() <{ "value" = 0 : i8 }> : () -> i8
      "llvm.store"(%false_byte, %buf) : (i8, !llvm.ptr) -> ()
      %p1 = "llvm.getelementptr"(%buf, %one) <{elem_type = i8, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i64) -> !llvm.ptr
      %true_byte = "llvm.mlir.constant"() <{ "value" = 1 : i8 }> : () -> i8
      "llvm.store"(%true_byte, %p1) : (i8, !llvm.ptr) -> ()
      %p2 = "llvm.getelementptr"(%buf, %two) <{elem_type = i8, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i64) -> !llvm.ptr
      %t = "llvm.trunc"(%seven) : (i64) -> i1
      "llvm.store"(%t, %p2) : (i1, !llvm.ptr) -> ()
      %b0 = "llvm.load"(%buf) : (!llvm.ptr) -> i1
      %b1 = "llvm.load"(%p1) : (!llvm.ptr) -> i1
      %b2 = "llvm.load"(%p2) : (!llvm.ptr) -> i8
      %z0 = "llvm.zext"(%b0) : (i1) -> i64
      %z1 = "llvm.zext"(%b1) : (i1) -> i64
      %z2 = "llvm.zext"(%b2) : (i8) -> i64
      %s1 = "llvm.shl"(%z1, %one) : (i64, i64) -> i64
      %s2 = "llvm.shl"(%z2, %two) : (i64, i64) -> i64
      %o1 = "llvm.or"(%z0, %s1) : (i64, i64) -> i64
      %out = "llvm.or"(%o1, %s2) : (i64, i64) -> i64
      "llvm.return"(%out) : (i64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0000000000000006#64]
