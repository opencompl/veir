// RUN: veir-interpret %s | filecheck %s --check-prefix=SRC
// RUN: veir-opt %s --print-op-generic -p=legalize-riscv64 > %t && veir-interpret %t | filecheck %s
// RUN: filecheck %s --check-prefix=IR --input-file=%t

// A 1-bit store truncates to its memory size even when the operand is wider.
// Legalization then zeroes the padding bits, refining the source's poison
// padding. Check both the stored bit and the complete byte, including an
// operand whose width is itself not a whole byte.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i1, i1, i1, i8, i8, i8)}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i16}> : (i64) -> !llvm.ptr

    %fe = "llvm.mlir.constant"() <{value = -2 : i8}> : () -> i8
    "gmir.g_store"(%fe, %p) <{alignment = 1 : i64, nontemporal, size = 1 : i64, volatile_}> : (i8, !llvm.ptr) -> ()
    %a = "llvm.load"(%p) : (!llvm.ptr) -> i1
    %a_byte = "llvm.load"(%p) : (!llvm.ptr) -> i8

    %seven = "llvm.mlir.constant"() <{value = 7 : i64}> : () -> i64
    "gmir.g_store"(%seven, %p) <{alignment = 1 : i64, size = 1 : i64}> : (i64, !llvm.ptr) -> ()
    %b = "llvm.load"(%p) : (!llvm.ptr) -> i1
    %b_byte = "llvm.load"(%p) : (!llvm.ptr) -> i8

    %thirteen = "llvm.mlir.constant"() <{value = 13 : i7}> : () -> i7
    "gmir.g_store"(%thirteen, %p) <{alignment = 1 : i64, size = 1 : i64}> : (i7, !llvm.ptr) -> ()
    %c = "llvm.load"(%p) : (!llvm.ptr) -> i1
    %c_byte = "llvm.load"(%p) : (!llvm.ptr) -> i8

    "func.return"(%a, %b, %c, %a_byte, %b_byte, %c_byte) : (i1, i1, i1, i8, i8, i8) -> ()
  }) : () -> ()
}) : () -> ()

// SRC: Program output: #[0x0#1, 0x1#1, 0x1#1, poison, poison, poison]
// CHECK: Program output: #[0x0#1, 0x1#1, 0x1#1, 0x00#8, 0x01#8, 0x01#8]

// IR: "gmir.g_store"({{.*}}) <{"alignment" = 1 : i64, nontemporal, "size" = 8 : i64, volatile_}> : (i64, !llvm.ptr) -> ()
// IR: "gmir.g_store"({{.*}}) <{"alignment" = 1 : i64, "size" = 8 : i64}> : (i64, !llvm.ptr) -> ()
// IR: "gmir.g_store"({{.*}}) <{"alignment" = 1 : i64, "size" = 8 : i64}> : (i64, !llvm.ptr) -> ()
