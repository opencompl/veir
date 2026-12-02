// RUN: veir-opt %s -p=legalize-riscv64 | filecheck %s

"builtin.module"() ({
  "func.func"() <{function_type = (!llvm.ptr, i1) -> (), sym_name = "i1"}> ({
  ^bb0(%p: !llvm.ptr, %v: i1):
    // A 1-bit load is widened and keeps its size: it ignores the 7 bits above
    // it in its byte, so it is selected as `lbu`.
    // CHECK:      %[[L:.*]] = "gmir.g_load"(%{{.*}}) <{"alignment" = 1 : i64, "size" = 1 : i64}> : (!llvm.ptr) -> i64
    // CHECK-NEXT: %[[T:.*]] = "gmir.g_trunc"(%[[L]]) : (i64) -> i1
    %x = "gmir.g_load"(%p) <{alignment = 1 : i64, size = 1 : i64}> : (!llvm.ptr) -> i1
    // A 1-bit store zero-extends the value to a byte, so that memory holds 0 or 1.
    // CHECK:      %[[ONE:.*]] = "gmir.g_constant"() <{"value" = 1 : i64}> : () -> i64
    // CHECK-NEXT: %[[E:.*]] = "gmir.g_anyext"(%{{.*}}) : (i1) -> i64
    // CHECK-NEXT: %[[Z:.*]] = "gmir.g_and"(%[[E]], %[[ONE]]) : (i64, i64) -> i64
    // CHECK-NEXT: "gmir.g_store"(%[[Z]], %{{.*}}) <{"alignment" = 1 : i64, "size" = 8 : i64}> : (i64, !llvm.ptr) -> ()
    "gmir.g_store"(%v, %p) <{alignment = 1 : i64, size = 1 : i64}> : (i1, !llvm.ptr) -> ()
    // CHECK-NEXT: "test.test"(%[[T]]) : (i1) -> ()
    "test.test"(%x) : (i1) -> ()
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
