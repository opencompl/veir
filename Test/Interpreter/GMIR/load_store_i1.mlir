// RUN: veir-interpret %s | filecheck %s

// A 1-bit `g_load` reads bit 0 of its byte and ignores the bits above it, as
// an `i1` `llvm.load`: loading the byte 0xff gives true. A 1-bit `g_store`
// leaves the bits above bit 0 poison, but a 1-bit load of them is not poison.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i1 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i16}> : (i64) -> !llvm.ptr
    %q = "llvm.getelementptr"(%p, %one) <{elem_type = i8, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i64) -> !llvm.ptr
    %ff = "llvm.mlir.constant"() <{value = -1 : i8}> : () -> i8
    "gmir.g_store"(%ff, %p) <{alignment = 1 : i64, size = 8 : i64}> : (i8, !llvm.ptr) -> ()
    %a = "gmir.g_load"(%p) <{alignment = 1 : i64, size = 1 : i64}> : (!llvm.ptr) -> i1
    "gmir.g_store"(%a, %q) <{alignment = 1 : i64, size = 1 : i64}> : (i1, !llvm.ptr) -> ()
    %b = "gmir.g_load"(%q) <{alignment = 1 : i64, size = 1 : i64}> : (!llvm.ptr) -> i1
    "llvm.return"(%b) : (i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x1#1]
