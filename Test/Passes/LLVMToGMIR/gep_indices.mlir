// RUN: veir-opt %s -p=llvm-to-gmir | filecheck %s

// The handwritten GEP normalization and indexed integer lowerings share a worklist.
"builtin.module"() ({
  "func.func"() <{sym_name = "index", function_type = (!llvm.ptr, i32, i128) -> !llvm.ptr}> ({
  ^bb0(%ptr: !llvm.ptr, %i: i32, %j: i128):
    %sum = "llvm.add"(%i, %i) : (i32, i32) -> i32
    %p = "llvm.getelementptr"(%ptr, %sum) <{elem_type = i64, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i32) -> !llvm.ptr
    %q = "llvm.getelementptr"(%p, %j) <{elem_type = i8, rawConstantIndices = array<i32: -2147483648>}> : (!llvm.ptr, i128) -> !llvm.ptr
    "func.return"(%q) : (!llvm.ptr) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:      %[[SUM:.*]] = "gmir.g_add"
// CHECK-NEXT: %[[NARROW:.*]] = "gmir.g_sext"(%[[SUM]]) : (i32) -> i64
// CHECK-NEXT: %[[P:.*]] = "llvm.getelementptr"(%{{.*}}, %[[NARROW]])
// CHECK-NEXT: %[[WIDE:.*]] = "gmir.g_trunc"(%{{.*}}) : (i128) -> i64
// CHECK-NEXT: %[[Q:.*]] = "llvm.getelementptr"(%[[P]], %[[WIDE]])
// CHECK-NEXT: "func.return"(%[[Q]])
