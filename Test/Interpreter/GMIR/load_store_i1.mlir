// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

// A 1-bit `g_load` requires zero padding, as an `i1` `llvm.load`: loading
// the byte 0xff gives poison. A defined 1-bit `g_store` zeroes the padding,
// while storing poison poisons the whole byte.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i1, i1, i8, i1, i8, i1, i8)}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i16}> : (i64) -> !llvm.ptr
    %q = "llvm.getelementptr"(%p, %one) <{elem_type = i8, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i64) -> !llvm.ptr
    %ff = "llvm.mlir.constant"() <{value = -1 : i8}> : () -> i8
    "gmir.g_store"(%ff, %p) <{alignment = 1 : i64, size = 8 : i64}> : (i8, !llvm.ptr) -> ()
    %a = "gmir.g_load"(%p) <{alignment = 1 : i64, size = 1 : i64}> : (!llvm.ptr) -> i1

    // Overwrite nonzero padding with a defined false, then a defined true.
    "gmir.g_store"(%ff, %q) <{alignment = 1 : i64, size = 8 : i64}> : (i8, !llvm.ptr) -> ()
    %false = "llvm.mlir.constant"() <{value = 0 : i1}> : () -> i1
    "gmir.g_store"(%false, %q) <{alignment = 1 : i64, size = 1 : i64}> : (i1, !llvm.ptr) -> ()
    %f = "gmir.g_load"(%q) <{alignment = 1 : i64, size = 1 : i64}> : (!llvm.ptr) -> i1
    %f_byte = "gmir.g_load"(%q) <{alignment = 1 : i64, size = 8 : i64}> : (!llvm.ptr) -> i8
    %true = "llvm.mlir.constant"() <{value = 1 : i1}> : () -> i1
    "gmir.g_store"(%true, %q) <{alignment = 1 : i64, size = 1 : i64}> : (i1, !llvm.ptr) -> ()
    %t = "gmir.g_load"(%q) <{alignment = 1 : i64, size = 1 : i64}> : (!llvm.ptr) -> i1
    %t_byte = "gmir.g_load"(%q) <{alignment = 1 : i64, size = 8 : i64}> : (!llvm.ptr) -> i8

    "gmir.g_store"(%a, %q) <{alignment = 1 : i64, size = 1 : i64}> : (i1, !llvm.ptr) -> ()
    %b = "gmir.g_load"(%q) <{alignment = 1 : i64, size = 1 : i64}> : (!llvm.ptr) -> i1
    %b_byte = "gmir.g_load"(%q) <{alignment = 1 : i64, size = 8 : i64}> : (!llvm.ptr) -> i8
    "func.return"(%a, %f, %f_byte, %t, %t_byte, %b, %b_byte) : (i1, i1, i8, i1, i8, i1, i8) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[poison, 0x0#1, 0x00#8, 0x1#1, 0x01#8, poison, poison]
