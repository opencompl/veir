// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the `llvm.byte` type: alive-exec rejects it and llubi crashes on it.

// Clean results are bitcast back to integers so they print in hex.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i32, i32, i32, !llvm.byte<32>, i32, i32, i32, !llvm.byte<32>, i32)}> ({
    %c = "llvm.mlir.constant"() <{ "value" = 305419896 : i32 }> : () -> i32
    %base = "llvm.bitcast"(%c) : (i32) -> !llvm.byte<32>
    %ab = "llvm.mlir.constant"() <{ "value" = -85 : i8 }> : () -> i8
    %vpoison = "llvm.mlir.poison"() : () -> i8
    %dead = "llvm.mlir.constant"() <{ "value" = -559038737 : i32 }> : () -> i32
    %one = "llvm.mlir.constant"() <{ "value" = 1 : i1 }> : () -> i1
    %o0 = "llvm.mlir.constant"() <{ "value" = 0 : i32 }> : () -> i32
    %o8 = "llvm.mlir.constant"() <{ "value" = 8 : i32 }> : () -> i32
    %o24 = "llvm.mlir.constant"() <{ "value" = 24 : i32 }> : () -> i32
    %o25 = "llvm.mlir.constant"() <{ "value" = 25 : i32 }> : () -> i32
    %o31 = "llvm.mlir.constant"() <{ "value" = 31 : i32 }> : () -> i32
    %opoison = "llvm.mlir.poison"() : () -> i32
    %pbase = "llvm.mlir.poison"() : () -> !llvm.byte<32>
    %abbyte = "llvm.bitcast"(%ab) : (i8) -> !llvm.byte<8>
    // 0xab replaces the second byte.
    %r1 = "llvm.bitinsert"(%base, %ab, %o8) : (!llvm.byte<32>, i8, i32) -> !llvm.byte<32>
    // 24 + 8 = 32: the top byte, still in range.
    %r2 = "llvm.bitinsert"(%base, %ab, %o24) : (!llvm.byte<32>, i8, i32) -> !llvm.byte<32>
    // 25 + 8 = 33: one bit past the end.
    %r3 = "llvm.bitinsert"(%base, %ab, %o25) : (!llvm.byte<32>, i8, i32) -> !llvm.byte<32>
    // A poison value poisons only the bits it is written to.
    %r4 = "llvm.bitinsert"(%base, %vpoison, %o8) : (!llvm.byte<32>, i8, i32) -> !llvm.byte<32>
    // The whole value is replaced.
    %r5 = "llvm.bitinsert"(%base, %dead, %o0) : (!llvm.byte<32>, i32, i32) -> !llvm.byte<32>
    // A single bit into the top position.
    %r6 = "llvm.bitinsert"(%base, %one, %o31) : (!llvm.byte<32>, i1, i32) -> !llvm.byte<32>
    // A poison offset gives poison.
    %r7 = "llvm.bitinsert"(%base, %ab, %opoison) : (!llvm.byte<32>, i8, i32) -> !llvm.byte<32>
    // Writing into an all-poison base makes only the window real.
    %r8 = "llvm.bitinsert"(%pbase, %ab, %o8) : (!llvm.byte<32>, i8, i32) -> !llvm.byte<32>
    // The value can also be a byte.
    %r9 = "llvm.bitinsert"(%base, %abbyte, %o8) : (!llvm.byte<32>, !llvm.byte<8>, i32) -> !llvm.byte<32>
    %i1 = "llvm.bitcast"(%r1) : (!llvm.byte<32>) -> i32
    %i2 = "llvm.bitcast"(%r2) : (!llvm.byte<32>) -> i32
    %i3 = "llvm.bitcast"(%r3) : (!llvm.byte<32>) -> i32
    %i5 = "llvm.bitcast"(%r5) : (!llvm.byte<32>) -> i32
    %i6 = "llvm.bitcast"(%r6) : (!llvm.byte<32>) -> i32
    %i7 = "llvm.bitcast"(%r7) : (!llvm.byte<32>) -> i32
    %i9 = "llvm.bitcast"(%r9) : (!llvm.byte<32>) -> i32
    "func.return"(%i1, %i2, %i3, %r4, %i5, %i6, %i7, %r8, %i9) : (i32, i32, i32, !llvm.byte<32>, i32, i32, i32, !llvm.byte<32>, i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x1234ab78#32, 0xab345678#32, poison, 0b0001001000110100????????01111000#32, 0xdeadbeef#32, 0x92345678#32, poison, 0b????????????????10101011????????#32, 0x1234ab78#32]
