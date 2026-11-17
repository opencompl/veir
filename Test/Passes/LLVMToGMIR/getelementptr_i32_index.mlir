// RUN: veir-opt %s -p=llvm-to-gmir | filecheck %s

// LLVM-to-GMIR sign-extends an i32 GEP index to i64 before scaling it.

"builtin.module"() ({
    "func.func"()  <{function_type = (!llvm.ptr, i32) -> (), sym_name = "foo"}> ({
    ^bb0(%p: !llvm.ptr, %i: i32):
        // CHECK:      %[[S:.*]] = "gmir.g_sext"(%{{.*}}) : (i32) -> i64
        // CHECK-NEXT: %[[C:.*]] = "gmir.g_constant"() <{"value" = 8 : i64}> : () -> i64
        // CHECK-NEXT: %[[M:.*]] = "gmir.g_mul"(%[[S]], %[[C]])
        // CHECK-NEXT: "gmir.g_ptr_add"(%{{.*}}, %[[M]])
        %a = "llvm.getelementptr"(%p, %i) <{elem_type = i64, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i32) -> !llvm.ptr
        "test.test"(%a) : (!llvm.ptr) -> ()
        "func.return"() : () -> ()
    }) : () -> ()
}) : () -> ()
