// RUN: veir-opt %s -p=llvm-to-gmir | filecheck %s

// A RISC-V `va_list` is a pointer to the next variadic argument: `va_start`
// stores the address of the first one, `va_copy` copies the pointer, and
// `va_end` does nothing. `va_arg` is left alone: clang lowers it for RISC-V.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "f", function_type = !llvm.func<i32 (i32, ptr, ptr, ...)>}> ({
  ^bb0(%n: i32, %ap: !llvm.ptr, %aq: !llvm.ptr):
    "llvm.intr.vastart"(%ap) : (!llvm.ptr) -> ()
    "llvm.intr.vacopy"(%aq, %ap) : (!llvm.ptr, !llvm.ptr) -> ()
    %v = "llvm.va_arg"(%aq) : (!llvm.ptr) -> i32
    "llvm.intr.vaend"(%aq) : (!llvm.ptr) -> ()
    "llvm.intr.vaend"(%ap) : (!llvm.ptr) -> ()
    "llvm.return"(%v) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:      ^{{.*}}(%[[N:[a-z0-9_]+]] : i32, %[[AP:[a-z0-9_]+]] : !llvm.ptr, %[[AQ:[a-z0-9_]+]] : !llvm.ptr):
// CHECK-NEXT:   %[[AREA:[a-z0-9_]+]] = "riscv_stack.vararg_area"() : () -> !riscv.reg
// CHECK-NEXT:   %[[ADDR:[a-z0-9_]+]] = "builtin.unrealized_conversion_cast"(%[[AREA]]) : (!riscv.reg) -> !llvm.ptr
// CHECK-NEXT:   "gmir.g_store"(%[[ADDR]], %[[AP]]) <{"alignment" = 8 : i64, "size" = 64 : i64}> : (!llvm.ptr, !llvm.ptr) -> ()
// CHECK-NEXT:   %[[CUR:[a-z0-9_]+]] = "gmir.g_load"(%[[AP]]) <{"alignment" = 8 : i64, "size" = 64 : i64}> : (!llvm.ptr) -> !llvm.ptr
// CHECK-NEXT:   "gmir.g_store"(%[[CUR]], %[[AQ]]) <{"alignment" = 8 : i64, "size" = 64 : i64}> : (!llvm.ptr, !llvm.ptr) -> ()
// CHECK-NEXT:   %[[V:[a-z0-9_]+]] = "llvm.va_arg"(%[[AQ]]) : (!llvm.ptr) -> i32
// CHECK-NEXT:   "llvm.return"(%[[V]]) : (i32) -> ()
