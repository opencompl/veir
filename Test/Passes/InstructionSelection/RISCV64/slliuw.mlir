// RUN: veir-opt %s -p=riscv | filecheck %s
// RUN: RISCVTV

// Zba: `shl (zext i32->i64 x) (const in [0,31])` selects to slli.uw
// (LLVM: `(i64 (shl (and GPR, 0xFFFFFFFF), uimm5)) -> SLLI_UW`; our `zext` is the
// 32-bit zero-extend that LLVM expresses as `and ..., 0xffffffff`).

"builtin.module"() ({
    // shl (zext x) 3 -> riscv.slliuw x 3
    "llvm.func"() <{function_type = !llvm.func<i64 (i32)>, sym_name = "foo"}> ({
    ^bb(%a: i32):
        %z = "llvm.zext"(%a) : (i32) -> i64
        %c = "llvm.mlir.constant"() <{value = 3 : i64}> : () -> i64
        %r = "llvm.shl"(%z, %c) : (i64, i64) -> i64
        // CHECK:      %{{.*}} = "riscv.slliuw"(%{{.*}}) <{"value" = 3 : i64}> : (!riscv.reg) -> !riscv.reg
        "llvm.return"(%r) : (i64) -> ()
    }) : () -> ()

    // shl (and x, 0xFFFFFFFF) 1 -> riscv.slliuw x 1
    "llvm.func"() <{function_type = !llvm.func<i64 (i64)>, sym_name = "bar"}> ({
    ^bb(%a: i64):
        %m = "llvm.mlir.constant"() <{value = 4294967295 : i64}> : () -> i64
        %z = "llvm.and"(%a, %m) : (i64, i64) -> i64
        %c = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
        %r = "llvm.shl"(%z, %c) : (i64, i64) -> i64
        // CHECK:      %{{.*}} = "riscv.slliuw"(%{{.*}}) <{"value" = 1 : i64}> : (!riscv.reg) -> !riscv.reg
        "llvm.return"(%r) : (i64) -> ()
    }) : () -> ()
}) : () -> ()
