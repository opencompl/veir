// RUN: veir-opt %s -p=riscv | filecheck %s

"builtin.module"() ({
    "llvm.func"()  <{function_type = !llvm.func<void (i64, i64)>, sym_name = "foo"}> ({
    ^bb0(%a: i64, %b: i64):
        %shl = "llvm.shl"(%a, %b) : (i64, i64) -> i64
        // CHECK:      %{{.*}} = "riscv.sll"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64
        %shl_nsw = "llvm.shl"(%a, %b) <{"overflowFlags" = 1 : i32}> : (i64, i64) -> i64
        // CHECK-NEXT: %{{.*}} = "riscv.sll"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64
        %shl_nuw = "llvm.shl"(%a, %b) <{"overflowFlags" = 2 : i32}> : (i64, i64) -> i64
        // CHECK-NEXT: %{{.*}} = "riscv.sll"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64
        %shl_nuw_nsw = "llvm.shl"(%a, %b) <{"overflowFlags" = 3 : i32}> : (i64, i64) -> i64
        // CHECK-NEXT: %{{.*}} = "riscv.sll"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64
    
        "test.test"(%shl) : (i64) -> ()
        "test.test"(%shl_nsw) : (i64) -> ()
        "test.test"(%shl_nuw) : (i64) -> ()
        "test.test"(%shl_nuw_nsw) : (i64) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()

    "llvm.func"()  <{function_type = !llvm.func<void (i32, i32)>, sym_name = "bar"}> ({
    ^bb(%a: i32, %b: i32):
        %shl = "llvm.shl"(%a, %b) : (i32, i32) -> i32
        // CHECK:      %{{.*}} = "riscv.sllw"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i32
        "test.test"(%shl) : (i32) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()
}) : () -> ()
