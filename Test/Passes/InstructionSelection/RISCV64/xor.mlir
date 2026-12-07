// RUN: veir-opt %s -p=riscv | filecheck %s

"builtin.module"() ({
    "llvm.func"()  <{function_type = !llvm.func<void (i64, i64)>, sym_name = "foo"}> ({
    ^bb0(%a: i64, %b: i64):
        %add = "llvm.xor"(%a, %b) : (i64, i64) -> i64
        // CHECK:      %{{.*}} = "riscv.xor"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64
    
        "test.test"(%add) : (i64) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()

    "llvm.func"()  <{function_type = !llvm.func<void (i32, i32)>, sym_name = "bar"}> ({
    ^bb(%a: i32, %b: i32):
        %xor = "llvm.xor"(%a, %b) : (i32, i32) -> i32
        // i32 xor uses the plain `xor` (no `W` variant)
        // CHECK:      %{{.*}} = "riscv.xor"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i32
        "test.test"(%xor) : (i32) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()
}) : () -> ()
