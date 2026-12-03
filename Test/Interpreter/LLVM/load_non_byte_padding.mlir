// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI

// Non-byte-sized integer loads behave like a byte-sized load followed by
// `trunc nuw`. Valid zero padding preserves the value; nonzero padding
// makes the result poison, including when all value bits are zero.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i1, i1, i1, i1, i12, i12)}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i16}> : (i64) -> !llvm.ptr

    %zero = "llvm.mlir.constant"() <{value = 0 : i8}> : () -> i8
    "llvm.store"(%zero, %p) : (i8, !llvm.ptr) -> ()
    %f = "llvm.load"(%p) : (!llvm.ptr) -> i1
    %one_byte = "llvm.mlir.constant"() <{value = 1 : i8}> : () -> i8
    "llvm.store"(%one_byte, %p) : (i8, !llvm.ptr) -> ()
    %t = "llvm.load"(%p) : (!llvm.ptr) -> i1

    %two = "llvm.mlir.constant"() <{value = 2 : i8}> : () -> i8
    "llvm.store"(%two, %p) : (i8, !llvm.ptr) -> ()
    %bad_zero = "llvm.load"(%p) : (!llvm.ptr) -> i1
    %ff = "llvm.mlir.constant"() <{value = -1 : i8}> : () -> i8
    "llvm.store"(%ff, %p) : (i8, !llvm.ptr) -> ()
    %bad_one = "llvm.load"(%p) : (!llvm.ptr) -> i1

    %fff = "llvm.mlir.constant"() <{value = 4095 : i16}> : () -> i16
    "llvm.store"(%fff, %p) : (i16, !llvm.ptr) -> ()
    %good_i12 = "llvm.load"(%p) : (!llvm.ptr) -> i12
    %padding_bit = "llvm.mlir.constant"() <{value = 4096 : i16}> : () -> i16
    "llvm.store"(%padding_bit, %p) : (i16, !llvm.ptr) -> ()
    %bad_i12 = "llvm.load"(%p) : (!llvm.ptr) -> i12

    "func.return"(%f, %t, %bad_zero, %bad_one, %good_i12, %bad_i12) : (i1, i1, i1, i1, i12, i12) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0#1, 0x1#1, poison, poison, 0xfff#12, poison]
