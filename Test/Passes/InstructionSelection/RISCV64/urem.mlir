// RUN: veir-opt %s -p=riscv | filecheck %s

"builtin.module"() ({
    "llvm.func"()  <{function_type = !llvm.func<void (i64, i64)>, sym_name = "foo"}> ({
    ^bb0(%a: i64, %b: i64):
        %urem = "llvm.urem"(%a, %b) : (i64, i64) -> i64
        // CHECK:      %{{.*}} = "riscv.remu"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64

        "test.test"(%urem) : (i64) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()
    "llvm.func"()  <{function_type = !llvm.func<void (i32, i32)>, sym_name = "bar"}> ({
    ^bb0(%a: i32, %b: i32):
        %urem32 = "llvm.urem"(%a, %b) : (i32, i32) -> i32
        // CHECK:      %{{.*}} = "riscv.remuw"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i32
        "test.test"(%urem32) : (i32) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()
}) : () -> ()
