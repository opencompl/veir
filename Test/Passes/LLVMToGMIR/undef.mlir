// RUN: veir-opt %s -p=llvm-to-gmir | filecheck %s
// RUN: veir-opt %s -p=llvm-to-gmir,legalize-riscv64,isel-riscv64 | filecheck %s --check-prefix=ISEL

// An integer `llvm.mlir.undef` becomes `g_freeze` of `g_poison`: a frozen poison is one arbitrary
// value at all uses, which refines undef.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "undef", function_type = !llvm.func<i64 ()>}> ({
    // CHECK:      %[[P:.*]] = "gmir.g_poison"() : () -> i64
    // CHECK-NEXT: %[[F:.*]] = "gmir.g_freeze"(%[[P]]) : (i64) -> i64
    // CHECK-NEXT: %[[P8:.*]] = "gmir.g_poison"() : () -> i8
    // CHECK-NEXT: "gmir.g_freeze"(%[[P8]]) : (i8) -> i8
    // CHECK-NOT:  llvm.mlir.undef
    // ISEL-NOT:   llvm.mlir.undef
    // ISEL-NOT:   gmir.
    %x = "llvm.mlir.undef"() : () -> i64
    %y = "llvm.mlir.undef"() : () -> i8
    "test.test"(%y) : (i8) -> ()
    "llvm.return"(%x) : (i64) -> ()
  }) : () -> ()
}) : () -> ()
