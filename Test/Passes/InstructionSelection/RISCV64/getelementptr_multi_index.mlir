// RUN: veir-opt %s -p=riscv | filecheck %s

// XFAIL: *
// Needs `normalizeGEPIndices` (the `i32` index), commented out of `llvm-to-gmir` as unproven.

// {i8, [3 x [5 x i64]], i64}: array at offset 8, final field at 128.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "mixed_indices", function_type = !llvm.func<void (!llvm.ptr, i64, i32)>}> ({
  ^bb0(%p: !llvm.ptr, %i: i64, %j: i32):
    // Address = p + i * 40 + sext(j) * 8 + 8.
    // The second dynamic index uses the unsigned spelling of the sentinel.
    %indexed = "llvm.getelementptr"(%p, %i, %j) <{elem_type = !llvm.struct<(i8, !llvm.array<3 x !llvm.array<5 x i64>>, i64)>, rawConstantIndices = array<i32: 0, 1, -2147483648, 2147483648>}> : (!llvm.ptr, i64, i32) -> !llvm.ptr
    // CHECK-LABEL: "sym_name" = "mixed_indices"
    // CHECK-NEXT: ^{{.*}}(%[[P:.*]] : !riscv.reg, %[[I:.*]] : !riscv.reg, %[[J:.*]] : !riscv.reg):
    // CHECK-NEXT: %[[SIGNED:.*]] = "riscv.sextw"(%[[J]])
    // CHECK-NEXT: %[[STRIDE:.*]] = "riscv.li"() <{"value" = 40 : i64}>
    // CHECK-NEXT: %[[SCALED:.*]] = "riscv.mul"(%[[I]], %[[STRIDE]])
    // CHECK-NEXT: %[[ROW:.*]] = "riscv.add"(%[[P]], %[[SCALED]])
    // CHECK-NEXT: %[[ELEMENT:.*]] = "riscv.sh3add"(%[[SIGNED]], %[[ROW]])
    // CHECK-NEXT: %[[ADDR:.*]] = "riscv.addi"(%[[ELEMENT]]) <{"value" = 8 : i64}>
    // CHECK-NEXT: %[[RESULT:.*]] = "builtin.unrealized_conversion_cast"(%[[ADDR]]) : (!riscv.reg) -> !llvm.ptr
    // CHECK-NEXT: "test.test"(%[[RESULT]])
    "test.test"(%indexed) : (!llvm.ptr) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()

  "llvm.func"() <{sym_name = "constant_field", function_type = !llvm.func<void (!llvm.ptr, i64)>}> ({
  ^bb0(%p: !llvm.ptr, %value: i64):
    // Field 2's byte offset folds into both the store and the load.
    %field = "llvm.getelementptr"(%p) <{elem_type = !llvm.struct<(i8, !llvm.array<3 x !llvm.array<5 x i64>>, i64)>, rawConstantIndices = array<i32: 0, 2>}> : (!llvm.ptr) -> !llvm.ptr
    "llvm.store"(%value, %field) : (i64, !llvm.ptr) -> ()
    %loaded = "llvm.load"(%field) : (!llvm.ptr) -> i64
    // CHECK-LABEL: "sym_name" = "constant_field"
    // CHECK-NEXT: ^{{.*}}(%[[CP:.*]] : !riscv.reg, %[[V:.*]] : !riscv.reg):
    // CHECK-NEXT: "riscv.sd"(%[[V]], %[[CP]]) <{"value" = 128 : i64}>
    // CHECK-NEXT: %[[LOADED:.*]] = "riscv.ld"(%[[CP]]) <{"value" = 128 : i64}>
    // CHECK-NEXT: %[[VALUE:.*]] = "builtin.unrealized_conversion_cast"(%[[LOADED]]) : (!riscv.reg) -> i64
    // CHECK-NEXT: "test.test"(%[[VALUE]])
    "test.test"(%loaded) : (i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
