// RUN: veir-opt %s -p=llvm-to-gmir | filecheck %s

// Each index is sign-extended or truncated to `i64`, multiplied by its stride and added after
// the constant offset before it. The remaining constant offset comes last.

"builtin.module"() ({
  // Narrower indices are sign-extended to `i64`.
  "llvm.func"() <{function_type = !llvm.func<void (ptr, i32)>, sym_name = "sext"}> ({
  ^bb0(%p: !llvm.ptr, %i: i32):
    // CHECK-LABEL: "sym_name" = "sext"
    // CHECK:      %[[S:.*]] = "gmir.g_sext"(%{{.*}}) : (i32) -> i64
    // CHECK-NEXT: %[[C:.*]] = "gmir.g_constant"() <{"value" = 8 : i64}> : () -> i64
    // CHECK-NEXT: %[[M:.*]] = "gmir.g_mul"(%[[S]], %[[C]])
    // CHECK-NEXT: "gmir.g_ptr_add"(%{{.*}}, %[[M]])
    %a = "llvm.getelementptr"(%p, %i) <{elem_type = i64, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i32) -> !llvm.ptr
    "test.test"(%a) : (!llvm.ptr) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()

  // Wider indices are truncated to `i64`.
  "llvm.func"() <{function_type = !llvm.func<void (ptr, i128)>, sym_name = "trunc"}> ({
  ^bb0(%p: !llvm.ptr, %j: i128):
    // CHECK-LABEL: "sym_name" = "trunc"
    // CHECK-NEXT: ^{{.*}}(%[[P:[^ ]*]] : !llvm.ptr, %[[J:[^ ]*]] : i128):
    // CHECK-NEXT: %[[TJ:.*]] = "gmir.g_trunc"(%[[J]]) : (i128) -> i64
    // CHECK-NEXT: %[[GJ:.*]] = "gmir.g_ptr_add"(%[[P]], %[[TJ]])
    // CHECK-NEXT: "test.test"(%[[GJ]])
    %gj = "llvm.getelementptr"(%p, %j) <{elem_type = i8, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i128) -> !llvm.ptr
    "test.test"(%gj) : (!llvm.ptr) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()

  // {i8, [2 x i16]} has size 6 and the array at offset 2, so `p[1].1[i]` is `(p + 8) + i * 2`.
  "llvm.func"() <{function_type = !llvm.func<void (ptr, i64)>, sym_name = "offset_before_index"}> ({
  ^bb0(%p: !llvm.ptr, %i: i64):
    // CHECK-LABEL: "sym_name" = "offset_before_index"
    // CHECK-NEXT: ^{{.*}}(%[[P:[^ ]*]] : !llvm.ptr, %[[I:[^ ]*]] : i64):
    // CHECK-NEXT: %[[C:.*]] = "gmir.g_constant"() <{"value" = 8 : i64}> : () -> i64
    // CHECK-NEXT: %[[B:.*]] = "gmir.g_ptr_add"(%[[P]], %[[C]])
    // CHECK-NEXT: %[[S:.*]] = "gmir.g_constant"() <{"value" = 2 : i64}> : () -> i64
    // CHECK-NEXT: %[[M:.*]] = "gmir.g_mul"(%[[I]], %[[S]])
    // CHECK-NEXT: %[[G:.*]] = "gmir.g_ptr_add"(%[[B]], %[[M]])
    // CHECK-NEXT: "test.test"(%[[G]])
    %g = "llvm.getelementptr"(%p, %i) <{elem_type = !llvm.struct<(i8, !llvm.array<2 x i16>)>, rawConstantIndices = array<i32: 1, 1, -2147483648>}> : (!llvm.ptr, i64) -> !llvm.ptr
    "test.test"(%g) : (!llvm.ptr) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()

  // Constant indices are folded into the offset, as in LLVM: `p[1][2]` over `[4 x i16]` is `p + 12`.
  "llvm.func"() <{function_type = !llvm.func<void (ptr)>, sym_name = "constant_indices"}> ({
  ^bb0(%p: !llvm.ptr):
    // CHECK-LABEL: "sym_name" = "constant_indices"
    // CHECK-NEXT: ^{{.*}}(%[[P:[^ ]*]] : !llvm.ptr):
    // CHECK-NEXT: %[[C:.*]] = "gmir.g_constant"() <{"value" = 12 : i64}> : () -> i64
    // CHECK-NEXT: %[[G:.*]] = "gmir.g_ptr_add"(%[[P]], %[[C]])
    // CHECK-NEXT: "test.test"(%[[G]])
    %c1 = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %c2 = "gmir.g_constant"() <{value = 2 : i32}> : () -> i32
    %g = "llvm.getelementptr"(%p, %c1, %c2) <{elem_type = !llvm.array<4 x i16>, rawConstantIndices = array<i32: -2147483648, -2147483648>}> : (!llvm.ptr, i64, i32) -> !llvm.ptr
    "test.test"(%g) : (!llvm.ptr) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
