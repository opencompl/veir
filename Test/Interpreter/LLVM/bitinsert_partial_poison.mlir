// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the `llvm.byte` type: alive-exec rejects it and llubi crashes on it.

// A base whose bits 32..39 are poison, built like byte.mlir does it.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i64, !llvm.byte<64>)}> ({
    %1 = "llvm.mlir.constant"() <{ "value" = 1 : i64 }> : () -> i64
    // 0x0123456789abcdef
    %v = "llvm.mlir.constant"() <{ "value" = 81985529216486895 : i64 }> : () -> i64
    %p = "llvm.mlir.poison"() : () -> i8
    %mem = "llvm.alloca"(%1) <{ "elem_type" = i64 }> : (i64) -> !llvm.ptr
    %4 = "llvm.mlir.constant"() <{ "value" = 4 : i64 }> : () -> i64
    %byte4 = "llvm.getelementptr"(%mem, %4) <{elem_type = i8, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i64) -> !llvm.ptr
    "llvm.store"(%v, %mem) : (i64, !llvm.ptr) -> ()
    "llvm.store"(%p, %byte4) : (i8, !llvm.ptr) -> ()
    %base = "llvm.load"(%mem) : (!llvm.ptr) -> !llvm.byte<64>
    %ab = "llvm.mlir.constant"() <{ "value" = -85 : i8 }> : () -> i8
    %o0 = "llvm.mlir.constant"() <{ "value" = 0 : i32 }> : () -> i32
    %o32 = "llvm.mlir.constant"() <{ "value" = 32 : i32 }> : () -> i32
    // Writing over the poison bits makes them real again.
    %fixed = "llvm.bitinsert"(%base, %ab, %o32) : (!llvm.byte<64>, i8, i32) -> !llvm.byte<64>
    %fixedint = "llvm.bitcast"(%fixed) : (!llvm.byte<64>) -> i64
    // Writing elsewhere leaves them poison.
    %kept = "llvm.bitinsert"(%base, %ab, %o0) : (!llvm.byte<64>, i8, i32) -> !llvm.byte<64>
    "func.return"(%fixedint, %kept) : (i64, !llvm.byte<64>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x012345ab89abcdef#64, 0b000000010010001101000101????????10001001101010111100110110101011#64]
