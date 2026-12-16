// RUN: veir-opt %s -p=riscv | filecheck %s

"builtin.module"() ({
    "llvm.func"()  <{function_type = !llvm.func<void (i64, i64)>, sym_name = "foo"}> ({
    ^bb0(%a: i64, %b: i64):
        %srem = "llvm.srem"(%a, %b) : (i64, i64) -> i64
        // CHECK:      %{{.*}} = "riscv.rem"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64

        "test.test"(%srem) : (i64) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()
    "llvm.func"()  <{function_type = !llvm.func<void (i32, i32)>, sym_name = "bar"}> ({
    ^bb0(%a: i32, %b: i32):
        %srem32 = "llvm.srem"(%a, %b) : (i32, i32) -> i32
        // CHECK-LABEL: "sym_name" = "bar"
        // CHECK-NEXT: ^{{.*}}([[A:%.*]] : !riscv.reg, [[B:%.*]] : !riscv.reg):
        // CHECK-NEXT: [[SA:%.*]] = "riscv.sextw"([[A]]) : (!riscv.reg) -> !riscv.reg
        // CHECK-NEXT: [[SB:%.*]] = "riscv.sextw"([[B]]) : (!riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "riscv.rem"([[SA]], [[SB]]) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i32
        "test.test"(%srem32) : (i32) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()
}) : () -> ()
