// RUN: veir-opt %s --print-op-generic -p=riscv > %t && veir-interpret %t | filecheck %s

// `i64` is lowered to a multiplication and a multiply-high. The overflow intrinsics have no
// semantics in the `llvm` dialect yet, so the expected values are written out.
// TODO: once the interpreter supports the overflow intrinsics, also run `veir-interpret %s`
// and check that the output is the same before and after the lowering.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i64, i1, i64, i1, i64, i1, i64, i1, i64, i1, i64, i1, i64, i1, i64, i1)}> ({
    %c0 = "llvm.mlir.constant"() <{value = 4294967296 : i64}> : () -> i64
    %c1 = "llvm.mlir.constant"() <{value = 2147483648 : i64}> : () -> i64
    %c2 = "llvm.mlir.constant"() <{value = -4294967296 : i64}> : () -> i64
    %c3 = "llvm.mlir.constant"() <{value = -9223372036854775808 : i64}> : () -> i64
    %c4 = "llvm.mlir.constant"() <{value = -1 : i64}> : () -> i64
    %c5 = "llvm.mlir.constant"() <{value = 4294967295 : i64}> : () -> i64
    %c6 = "llvm.mlir.constant"() <{value = 4294967297 : i64}> : () -> i64
    %c7 = "llvm.mlir.constant"() <{value = 4611686018427387904 : i64}> : () -> i64
    %c8 = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %p0 = "llvm.intr.smul.with.overflow"(%c0, %c1) : (i64, i64) -> !llvm.struct<(i64, i1)>
    %v0 = "llvm.extractvalue"(%p0) <{position = array<i64: 0>}> : (!llvm.struct<(i64, i1)>) -> i64
    %o0 = "llvm.extractvalue"(%p0) <{position = array<i64: 1>}> : (!llvm.struct<(i64, i1)>) -> i1
    %p1 = "llvm.intr.smul.with.overflow"(%c2, %c1) : (i64, i64) -> !llvm.struct<(i64, i1)>
    %v1 = "llvm.extractvalue"(%p1) <{position = array<i64: 0>}> : (!llvm.struct<(i64, i1)>) -> i64
    %o1 = "llvm.extractvalue"(%p1) <{position = array<i64: 1>}> : (!llvm.struct<(i64, i1)>) -> i1
    %p2 = "llvm.intr.smul.with.overflow"(%c3, %c4) : (i64, i64) -> !llvm.struct<(i64, i1)>
    %v2 = "llvm.extractvalue"(%p2) <{position = array<i64: 0>}> : (!llvm.struct<(i64, i1)>) -> i64
    %o2 = "llvm.extractvalue"(%p2) <{position = array<i64: 1>}> : (!llvm.struct<(i64, i1)>) -> i1
    %p3 = "llvm.intr.smul.with.overflow"(%c4, %c4) : (i64, i64) -> !llvm.struct<(i64, i1)>
    %v3 = "llvm.extractvalue"(%p3) <{position = array<i64: 0>}> : (!llvm.struct<(i64, i1)>) -> i64
    %o3 = "llvm.extractvalue"(%p3) <{position = array<i64: 1>}> : (!llvm.struct<(i64, i1)>) -> i1
    %p4 = "llvm.intr.umul.with.overflow"(%c0, %c0) : (i64, i64) -> !llvm.struct<(i64, i1)>
    %v4 = "llvm.extractvalue"(%p4) <{position = array<i64: 0>}> : (!llvm.struct<(i64, i1)>) -> i64
    %o4 = "llvm.extractvalue"(%p4) <{position = array<i64: 1>}> : (!llvm.struct<(i64, i1)>) -> i1
    %p5 = "llvm.intr.umul.with.overflow"(%c5, %c6) : (i64, i64) -> !llvm.struct<(i64, i1)>
    %v5 = "llvm.extractvalue"(%p5) <{position = array<i64: 0>}> : (!llvm.struct<(i64, i1)>) -> i64
    %o5 = "llvm.extractvalue"(%p5) <{position = array<i64: 1>}> : (!llvm.struct<(i64, i1)>) -> i1
    %p6 = "llvm.intr.umul.with.overflow"(%c7, %c7) : (i64, i64) -> !llvm.struct<(i64, i1)>
    %v6 = "llvm.extractvalue"(%p6) <{position = array<i64: 0>}> : (!llvm.struct<(i64, i1)>) -> i64
    %o6 = "llvm.extractvalue"(%p6) <{position = array<i64: 1>}> : (!llvm.struct<(i64, i1)>) -> i1
    %p7 = "llvm.intr.umul.with.overflow"(%c4, %c8) : (i64, i64) -> !llvm.struct<(i64, i1)>
    %v7 = "llvm.extractvalue"(%p7) <{position = array<i64: 0>}> : (!llvm.struct<(i64, i1)>) -> i64
    %o7 = "llvm.extractvalue"(%p7) <{position = array<i64: 1>}> : (!llvm.struct<(i64, i1)>) -> i1
    "func.return"(%v0, %o0, %v1, %o1, %v2, %o2, %v3, %o3, %v4, %o4, %v5, %o5, %v6, %o6, %v7, %o7) : (i64, i1, i64, i1, i64, i1, i64, i1, i64, i1, i64, i1, i64, i1, i64, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x8000000000000000#64, 0x1#1, 0x8000000000000000#64, 0x0#1, 0x8000000000000000#64, 0x1#1, 0x0000000000000001#64, 0x0#1, 0x0000000000000000#64, 0x1#1, 0xffffffffffffffff#64, 0x0#1, 0x0000000000000000#64, 0x1#1, 0xffffffffffffffff#64, 0x0#1]
