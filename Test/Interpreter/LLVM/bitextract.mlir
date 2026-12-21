// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the `llvm.byte` type: alive-exec rejects it and llubi crashes on it.

// Bit 0 is the least significant bit. Reading past the end of the source gives poison.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i8, i8, i8, i32, i1, i8, i8, i3, i3, i8)}> ({
    %c = "llvm.mlir.constant"() <{ "value" = 305419896 : i32 }> : () -> i32
    %src = "llvm.bitcast"(%c) : (i32) -> !llvm.byte<32>
    %o0 = "llvm.mlir.constant"() <{ "value" = 0 : i32 }> : () -> i32
    %o24 = "llvm.mlir.constant"() <{ "value" = 24 : i32 }> : () -> i32
    %o25 = "llvm.mlir.constant"() <{ "value" = 25 : i32 }> : () -> i32
    %o31 = "llvm.mlir.constant"() <{ "value" = 31 : i32 }> : () -> i32
    %big = "llvm.mlir.constant"() <{ "value" = -1 : i32 }> : () -> i32
    %opoison = "llvm.mlir.poison"() : () -> i32
    // The low byte of 0x12345678.
    %low = "llvm.bitextract"(%src, %o0) : (!llvm.byte<32>, i32) -> i8
    // 24 + 8 = 32: the top byte, still in range.
    %top = "llvm.bitextract"(%src, %o24) : (!llvm.byte<32>, i32) -> i8
    // 25 + 8 = 33: one bit past the end.
    %past = "llvm.bitextract"(%src, %o25) : (!llvm.byte<32>, i32) -> i8
    // The whole value.
    %all = "llvm.bitextract"(%src, %o0) : (!llvm.byte<32>, i32) -> i32
    // The single top bit.
    %bit = "llvm.bitextract"(%src, %o31) : (!llvm.byte<32>, i32) -> i1
    // -1 is 0xffffffff, far out of range; offset + 8 must not wrap around.
    %huge = "llvm.bitextract"(%src, %big) : (!llvm.byte<32>, i32) -> i8
    // A poison offset gives poison.
    %poff = "llvm.bitextract"(%src, %opoison) : (!llvm.byte<32>, i32) -> i8
    // A poison source gives poison.
    %psrc = "llvm.mlir.poison"() : () -> !llvm.byte<32>
    %psrcx = "llvm.bitextract"(%psrc, %o0) : (!llvm.byte<32>, i32) -> i8
    // An odd width: -2192 as an i13 is 0x1770, whose top 3 bits are 0b101.
    %c13 = "llvm.mlir.constant"() <{ "value" = -2192 : i13 }> : () -> i13
    %src13 = "llvm.bitcast"(%c13) : (i13) -> !llvm.byte<13>
    %o10 = "llvm.mlir.constant"() <{ "value" = 10 : i32 }> : () -> i32
    %o11 = "llvm.mlir.constant"() <{ "value" = 11 : i32 }> : () -> i32
    %odd = "llvm.bitextract"(%src13, %o10) : (!llvm.byte<13>, i32) -> i3
    %oddpast = "llvm.bitextract"(%src13, %o11) : (!llvm.byte<13>, i32) -> i3
    "func.return"(%low, %top, %past, %all, %bit, %huge, %poff, %odd, %oddpast, %psrcx) : (i8, i8, i8, i32, i1, i8, i8, i3, i3, i8) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x78#8, 0x12#8, poison, 0x12345678#32, 0x0#1, poison, poison, 0x5#3, poison, poison]
