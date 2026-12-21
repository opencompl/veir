// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the `llvm.byte` type: alive-exec rejects it and llubi crashes on it.

// A source whose bits 32..39 are poison, built like byte.mlir does it.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i32, i8, i8, !llvm.byte<8>)}> ({
    %1 = "llvm.mlir.constant"() <{ "value" = 1 : i64 }> : () -> i64
    // 0x0123456789abcdef
    %v = "llvm.mlir.constant"() <{ "value" = 81985529216486895 : i64 }> : () -> i64
    %p = "llvm.mlir.poison"() : () -> i8
    %mem = "llvm.alloca"(%1) <{ "elem_type" = i64 }> : (i64) -> !llvm.ptr
    %4 = "llvm.mlir.constant"() <{ "value" = 4 : i64 }> : () -> i64
    %byte4 = "llvm.getelementptr"(%mem, %4) <{elem_type = i8, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i64) -> !llvm.ptr
    "llvm.store"(%v, %mem) : (i64, !llvm.ptr) -> ()
    "llvm.store"(%p, %byte4) : (i8, !llvm.ptr) -> ()
    %src = "llvm.load"(%mem) : (!llvm.ptr) -> !llvm.byte<64>
    %o0 = "llvm.mlir.constant"() <{ "value" = 0 : i32 }> : () -> i32
    %o36 = "llvm.mlir.constant"() <{ "value" = 36 : i32 }> : () -> i32
    %o40 = "llvm.mlir.constant"() <{ "value" = 40 : i32 }> : () -> i32
    // Poison elsewhere in the source does not matter.
    %below = "llvm.bitextract"(%src, %o0) : (!llvm.byte<64>, i32) -> i32
    %above = "llvm.bitextract"(%src, %o40) : (!llvm.byte<64>, i32) -> i8
    // Bits 36..43 are half poison: as an integer the whole result is poison...
    %int = "llvm.bitextract"(%src, %o36) : (!llvm.byte<64>, i32) -> i8
    // ...but as a byte only the poison bits are lost.
    %byte = "llvm.bitextract"(%src, %o36) : (!llvm.byte<64>, i32) -> !llvm.byte<8>
    "func.return"(%below, %above, %int, %byte) : (i32, i8, i8, !llvm.byte<8>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x89abcdef#32, 0x45#8, poison, 0b0101????#8]
