// RUN: veir-opt %s -p=riscv | filecheck %s

"builtin.module"() ({
    "llvm.func"()  <{function_type = !llvm.func<void (i64, i64)>, sym_name = "foo"}> ({
    ^bb0(%a: i64, %b: i64):
        %sdiv = "llvm.sdiv"(%a, %b) : (i64, i64) -> i64
        // CHECK:      %{{.*}} = "riscv.div"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64
        %sdiv_exact = "llvm.sdiv"(%a, %b) <{isExact}> : (i64, i64) -> i64
        // CHECK-NEXT: %{{.*}} = "riscv.div"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64

        "test.test"(%sdiv) : (i64) -> ()
        "test.test"(%sdiv_exact) : (i64) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()
    "llvm.func"()  <{function_type = !llvm.func<void (i32, i32)>, sym_name = "bar"}> ({
    ^bb0(%a: i32, %b: i32):
        %sdiv32 = "llvm.sdiv"(%a, %b) : (i32, i32) -> i32
        // CHECK:      %{{.*}} = "riscv.divw"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i32
        "test.test"(%sdiv32) : (i32) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()
}) : () -> ()
