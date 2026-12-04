// RUN: veir-opt %s -p=isel-riscv64 | filecheck %s

// A `g_ptr_add` is selected as `add`, as `addi` for a constant offset, and as `sh{1,2,3}add` for
// an index shifted by 1, 2 or 3.

"builtin.module"() ({
  "func.func"() <{function_type = (!llvm.ptr, i64) -> (), sym_name = "ptr_add"}> ({
  ^bb0(%p: !llvm.ptr, %i: i64):
    // CHECK-LABEL: func.func @ptr_add(
    // CHECK-SAME:  %[[P:.*]]: !llvm.ptr, %[[I:.*]]: i64)
    // CHECK:       "riscv.add"
    %a = "gmir.g_ptr_add"(%p, %i) : (!llvm.ptr, i64) -> !llvm.ptr
    // CHECK:       "riscv.addi"(%{{.*}}) <{"value" = 1 : i64}>
    %c1 = "gmir.g_constant"() <{value = 1 : i64}> : () -> i64
    %b = "gmir.g_ptr_add"(%p, %c1) : (!llvm.ptr, i64) -> !llvm.ptr
    // CHECK:       %[[IR:.*]] = "builtin.unrealized_conversion_cast"(%[[I]])
    // CHECK-NEXT:  %[[PR:.*]] = "builtin.unrealized_conversion_cast"(%[[P]])
    // CHECK-NEXT:  "riscv.sh1add"(%[[IR]], %[[PR]])
    %s1 = "gmir.g_shl"(%i, %c1) : (i64, i64) -> i64
    %c = "gmir.g_ptr_add"(%p, %s1) : (!llvm.ptr, i64) -> !llvm.ptr
    // CHECK:       "riscv.sh2add"
    %c2 = "gmir.g_constant"() <{value = 2 : i64}> : () -> i64
    %s2 = "gmir.g_shl"(%i, %c2) : (i64, i64) -> i64
    %d = "gmir.g_ptr_add"(%p, %s2) : (!llvm.ptr, i64) -> !llvm.ptr
    // CHECK:       "riscv.sh3add"
    %c3 = "gmir.g_constant"() <{value = 3 : i64}> : () -> i64
    %s3 = "gmir.g_shl"(%i, %c3) : (i64, i64) -> i64
    %e = "gmir.g_ptr_add"(%p, %s3) : (!llvm.ptr, i64) -> !llvm.ptr
    "test.test"(%a, %b, %c, %d, %e) : (!llvm.ptr, !llvm.ptr, !llvm.ptr, !llvm.ptr, !llvm.ptr) -> ()
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
