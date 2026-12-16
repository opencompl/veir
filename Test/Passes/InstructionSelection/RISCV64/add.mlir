// RUN: veir-opt %s -p=riscv | filecheck %s

"builtin.module"() ({
    "llvm.func"()  <{function_type = !llvm.func<void (i64, i64)>, sym_name = "foo"}> ({
    ^bb(%a: i64, %b: i64):
        %add = "llvm.add"(%a, %b) : (i64, i64) -> i64
        // CHECK:      %{{.*}} = "riscv.add"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64
        %add_nsw = "llvm.add"(%a, %b) <{"overflowFlags" = 1 : i32}> : (i64, i64) -> i64
        // CHECK-NEXT: %{{.*}} = "riscv.add"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64
        %add_nuw = "llvm.add"(%a, %b) <{"overflowFlags" = 2 : i32}>: (i64, i64) -> i64
        // CHECK-NEXT: %{{.*}} = "riscv.add"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64
        %add_nuw_nsw = "llvm.add"(%a, %b) <{"overflowFlags" = 3 : i32}>: (i64, i64) -> i64
        // CHECK-NEXT: %{{.*}} = "riscv.add"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64
        "test.test"(%add) : (i64) -> ()
        "test.test"(%add_nsw) : (i64) -> ()
        "test.test"(%add_nuw) : (i64) -> ()
        "test.test"(%add_nuw_nsw) : (i64) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()

    "llvm.func"()  <{function_type = !llvm.func<void (i32, i32)>, sym_name = "bar"}> ({
    ^bb(%a: i32, %b: i32):
        %add = "llvm.add"(%a, %b) : (i32, i32) -> i32
        // CHECK:      %{{.*}} = "riscv.addw"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i32
        "test.test"(%add) : (i32) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()
}) : () -> ()
