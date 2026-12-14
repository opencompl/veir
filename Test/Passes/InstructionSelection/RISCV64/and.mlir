// RUN: veir-opt %s -p=riscv | filecheck %s

"builtin.module"() ({
    "llvm.func"()  <{function_type = !llvm.func<void (i64, i64)>, sym_name = "f0"}> ({
    ^bb(%a: i64, %b: i64):
        %add = "llvm.and"(%a, %b) : (i64, i64) -> i64
        // CHECK:      %{{.*}} = "riscv.and"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i64
        "test.test"(%add) : (i64) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()
    "llvm.func"()  <{function_type = !llvm.func<void (i32, i32)>, sym_name = "f1"}> ({
    ^bb(%a: i32, %b: i32):
        %and32 = "llvm.and"(%a, %b) : (i32, i32) -> i32
        // CHECK:      %{{.*}} = "riscv.and"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i32
        "test.test"(%and32) : (i32) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()
    "llvm.func"()  <{function_type = !llvm.func<void (i8, i8)>, sym_name = "f2"}> ({
    ^bb(%a: i8, %b: i8):
        %and8 = "llvm.and"(%a, %b) : (i8, i8) -> i8
        // CHECK:      %{{.*}} = "riscv.and"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i8
        "test.test"(%and8) : (i8) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()
    "llvm.func"()  <{function_type = !llvm.func<void (i1, i1)>, sym_name = "f3"}> ({
    ^bb(%a: i1, %b: i1):
        %and1 = "llvm.and"(%a, %b) : (i1, i1) -> i1
        // CHECK:      %{{.*}} = "riscv.and"(%{{.*}}, %{{.*}}) : (!riscv.reg, !riscv.reg) -> !riscv.reg
        // CHECK-NEXT: %{{.*}} = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!riscv.reg) -> i1
        "test.test"(%and1) : (i1) -> ()
        "llvm.return"() : () -> ()
    }) : () -> ()
}) : () -> ()
