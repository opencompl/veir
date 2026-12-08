// RUN: veir-opt %s --print-op-generic -p=riscv > %t && veir-interpret %t | filecheck %s

// `i48` is widened to `i64`, where the product can overflow as well, so the wide multiplication is
// overflowing too. The overflow intrinsics have no
// semantics in the `llvm` dialect yet, so the expected values are written out.
// TODO: once the interpreter supports the overflow intrinsics, also run `veir-interpret %s`
// and check that the output is the same before and after the lowering.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i48, i1, i48, i1, i48, i1, i48, i1, i48, i1, i48, i1, i48, i1, i48, i1)}> ({
    %c0 = "llvm.mlir.constant"() <{value = 16777216 : i48}> : () -> i48
    %c1 = "llvm.mlir.constant"() <{value = 8388608 : i48}> : () -> i48
    %c2 = "llvm.mlir.constant"() <{value = -16777216 : i48}> : () -> i48
    %c3 = "llvm.mlir.constant"() <{value = -140737488355328 : i48}> : () -> i48
    %c4 = "llvm.mlir.constant"() <{value = -1 : i48}> : () -> i48
    %c5 = "llvm.mlir.constant"() <{value = 16777215 : i48}> : () -> i48
    %c6 = "llvm.mlir.constant"() <{value = 16777217 : i48}> : () -> i48
    %c7 = "llvm.mlir.constant"() <{value = 70368744177664 : i48}> : () -> i48
    %c8 = "llvm.mlir.constant"() <{value = 1 : i48}> : () -> i48
    %p0 = "llvm.intr.smul.with.overflow"(%c0, %c1) : (i48, i48) -> !llvm.struct<(i48, i1)>
    %v0 = "llvm.extractvalue"(%p0) <{position = array<i64: 0>}> : (!llvm.struct<(i48, i1)>) -> i48
    %o0 = "llvm.extractvalue"(%p0) <{position = array<i64: 1>}> : (!llvm.struct<(i48, i1)>) -> i1
    %p1 = "llvm.intr.smul.with.overflow"(%c2, %c1) : (i48, i48) -> !llvm.struct<(i48, i1)>
    %v1 = "llvm.extractvalue"(%p1) <{position = array<i64: 0>}> : (!llvm.struct<(i48, i1)>) -> i48
    %o1 = "llvm.extractvalue"(%p1) <{position = array<i64: 1>}> : (!llvm.struct<(i48, i1)>) -> i1
    %p2 = "llvm.intr.smul.with.overflow"(%c3, %c4) : (i48, i48) -> !llvm.struct<(i48, i1)>
    %v2 = "llvm.extractvalue"(%p2) <{position = array<i64: 0>}> : (!llvm.struct<(i48, i1)>) -> i48
    %o2 = "llvm.extractvalue"(%p2) <{position = array<i64: 1>}> : (!llvm.struct<(i48, i1)>) -> i1
    %p3 = "llvm.intr.smul.with.overflow"(%c4, %c4) : (i48, i48) -> !llvm.struct<(i48, i1)>
    %v3 = "llvm.extractvalue"(%p3) <{position = array<i64: 0>}> : (!llvm.struct<(i48, i1)>) -> i48
    %o3 = "llvm.extractvalue"(%p3) <{position = array<i64: 1>}> : (!llvm.struct<(i48, i1)>) -> i1
    %p4 = "llvm.intr.umul.with.overflow"(%c0, %c0) : (i48, i48) -> !llvm.struct<(i48, i1)>
    %v4 = "llvm.extractvalue"(%p4) <{position = array<i64: 0>}> : (!llvm.struct<(i48, i1)>) -> i48
    %o4 = "llvm.extractvalue"(%p4) <{position = array<i64: 1>}> : (!llvm.struct<(i48, i1)>) -> i1
    %p5 = "llvm.intr.umul.with.overflow"(%c5, %c6) : (i48, i48) -> !llvm.struct<(i48, i1)>
    %v5 = "llvm.extractvalue"(%p5) <{position = array<i64: 0>}> : (!llvm.struct<(i48, i1)>) -> i48
    %o5 = "llvm.extractvalue"(%p5) <{position = array<i64: 1>}> : (!llvm.struct<(i48, i1)>) -> i1
    %p6 = "llvm.intr.umul.with.overflow"(%c7, %c7) : (i48, i48) -> !llvm.struct<(i48, i1)>
    %v6 = "llvm.extractvalue"(%p6) <{position = array<i64: 0>}> : (!llvm.struct<(i48, i1)>) -> i48
    %o6 = "llvm.extractvalue"(%p6) <{position = array<i64: 1>}> : (!llvm.struct<(i48, i1)>) -> i1
    %p7 = "llvm.intr.umul.with.overflow"(%c4, %c8) : (i48, i48) -> !llvm.struct<(i48, i1)>
    %v7 = "llvm.extractvalue"(%p7) <{position = array<i64: 0>}> : (!llvm.struct<(i48, i1)>) -> i48
    %o7 = "llvm.extractvalue"(%p7) <{position = array<i64: 1>}> : (!llvm.struct<(i48, i1)>) -> i1
    "func.return"(%v0, %o0, %v1, %o1, %v2, %o2, %v3, %o3, %v4, %o4, %v5, %o5, %v6, %o6, %v7, %o7) : (i48, i1, i48, i1, i48, i1, i48, i1, i48, i1, i48, i1, i48, i1, i48, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x800000000000#48, 0x1#1, 0x800000000000#48, 0x0#1, 0x800000000000#48, 0x1#1, 0x000000000001#48, 0x0#1, 0x000000000000#48, 0x1#1, 0xffffffffffff#48, 0x0#1, 0x000000000000#48, 0x1#1, 0xffffffffffff#48, 0x0#1]
