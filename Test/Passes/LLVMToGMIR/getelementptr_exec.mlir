// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s --print-op-generic -p=llvm-to-gmir > %t
// RUN: filecheck %s --input-file=%t --check-prefix=NO-GEP
// RUN: veir-interpret %t | filecheck %s

// The translated GEPs compute the same addresses. With the `i32` index `j` = 2 and `n` = -1,
// `p[j][n]` is `p[1]`, which holds 1, and `p[0][j]` is `p[2]`, which holds 2.

// CHECK: Program output: #[0x0001#16, 0x0002#16]

// NO-GEP-NOT: llvm.getelementptr

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i16, i16)}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = !llvm.array<4 x i16>}> : (i64) -> !llvm.ptr
    %j = "llvm.mlir.constant"() <{value = 2 : i32}> : () -> i32
    %n = "llvm.mlir.constant"() <{value = -1 : i64}> : () -> i64
    %v1 = "llvm.mlir.constant"() <{value = 1 : i16}> : () -> i16
    %v2 = "llvm.mlir.constant"() <{value = 2 : i16}> : () -> i16
    %p1 = "llvm.getelementptr"(%p, %one) <{elem_type = i16, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i64) -> !llvm.ptr
    "llvm.store"(%v1, %p1) : (i16, !llvm.ptr) -> ()
    %p2 = "llvm.getelementptr"(%p, %j) <{elem_type = i16, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i32) -> !llvm.ptr
    "llvm.store"(%v2, %p2) : (i16, !llvm.ptr) -> ()
    %back = "llvm.getelementptr"(%p2, %n) <{elem_type = i16, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i64) -> !llvm.ptr
    %x = "llvm.load"(%back) : (!llvm.ptr) -> i16
    %row = "llvm.getelementptr"(%p, %j) <{elem_type = !llvm.array<4 x i16>, rawConstantIndices = array<i32: 0, -2147483648>}> : (!llvm.ptr, i32) -> !llvm.ptr
    %y = "llvm.load"(%row) : (!llvm.ptr) -> i16
    "func.return"(%x, %y) : (i16, i16) -> ()
  }) : () -> ()
}) : () -> ()
