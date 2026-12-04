// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s --print-op-generic -p=legalize-riscv64 > %t && veir-interpret %t | filecheck %s
// RUN: filecheck %s --check-prefix=IR --input-file=%t

// A 1-bit store truncates to its memory size even when the operand is wider,
// and zeroes the padding: storing the low bit of 0xfe writes the byte 0x00.
// Legalization must preserve this and the volatile and nontemporal flags.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> i8}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i16}> : (i64) -> !llvm.ptr

    %fe = "llvm.mlir.constant"() <{value = -2 : i8}> : () -> i8
    "gmir.g_store"(%fe, %p) <{alignment = 1 : i64, nontemporal, size = 1 : i64, volatile_}> : (i8, !llvm.ptr) -> ()
    %byte = "llvm.load"(%p) : (!llvm.ptr) -> i8
    "func.return"(%byte) : (i8) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x00#8]

// IR: "gmir.g_store"({{.*}}) <{"alignment" = 1 : i64, nontemporal, "size" = 8 : i64, volatile_}> : (i64, !llvm.ptr) -> ()
