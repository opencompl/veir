// RUN: veir-opt %s --print-op-generic -p=riscv > %t && veir-interpret %t | filecheck %s

// `i32` is widened to `i64`, where the product is exact. The overflow intrinsics have no
// semantics in the `llvm` dialect yet, so the expected values are written out.
// TODO: once the interpreter supports the overflow intrinsics, also run `veir-interpret %s`
// and check that the output is the same before and after the lowering.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i32, i1, i32, i1, i32, i1, i32, i1, i32, i1, i32, i1, i32, i1, i32, i1)}> ({
    %c0 = "llvm.mlir.constant"() <{value = 65536 : i32}> : () -> i32
    %c1 = "llvm.mlir.constant"() <{value = 32768 : i32}> : () -> i32
    %c2 = "llvm.mlir.constant"() <{value = -65536 : i32}> : () -> i32
    %c3 = "llvm.mlir.constant"() <{value = -2147483648 : i32}> : () -> i32
    %c4 = "llvm.mlir.constant"() <{value = -1 : i32}> : () -> i32
    %c5 = "llvm.mlir.constant"() <{value = 65535 : i32}> : () -> i32
    %c6 = "llvm.mlir.constant"() <{value = 65537 : i32}> : () -> i32
    %c7 = "llvm.mlir.constant"() <{value = 1073741824 : i32}> : () -> i32
    %c8 = "llvm.mlir.constant"() <{value = 1 : i32}> : () -> i32
    %p0 = "llvm.intr.smul.with.overflow"(%c0, %c1) : (i32, i32) -> !llvm.struct<(i32, i1)>
    %v0 = "llvm.extractvalue"(%p0) <{position = array<i64: 0>}> : (!llvm.struct<(i32, i1)>) -> i32
    %o0 = "llvm.extractvalue"(%p0) <{position = array<i64: 1>}> : (!llvm.struct<(i32, i1)>) -> i1
    %p1 = "llvm.intr.smul.with.overflow"(%c2, %c1) : (i32, i32) -> !llvm.struct<(i32, i1)>
    %v1 = "llvm.extractvalue"(%p1) <{position = array<i64: 0>}> : (!llvm.struct<(i32, i1)>) -> i32
    %o1 = "llvm.extractvalue"(%p1) <{position = array<i64: 1>}> : (!llvm.struct<(i32, i1)>) -> i1
    %p2 = "llvm.intr.smul.with.overflow"(%c3, %c4) : (i32, i32) -> !llvm.struct<(i32, i1)>
    %v2 = "llvm.extractvalue"(%p2) <{position = array<i64: 0>}> : (!llvm.struct<(i32, i1)>) -> i32
    %o2 = "llvm.extractvalue"(%p2) <{position = array<i64: 1>}> : (!llvm.struct<(i32, i1)>) -> i1
    %p3 = "llvm.intr.smul.with.overflow"(%c4, %c4) : (i32, i32) -> !llvm.struct<(i32, i1)>
    %v3 = "llvm.extractvalue"(%p3) <{position = array<i64: 0>}> : (!llvm.struct<(i32, i1)>) -> i32
    %o3 = "llvm.extractvalue"(%p3) <{position = array<i64: 1>}> : (!llvm.struct<(i32, i1)>) -> i1
    %p4 = "llvm.intr.umul.with.overflow"(%c0, %c0) : (i32, i32) -> !llvm.struct<(i32, i1)>
    %v4 = "llvm.extractvalue"(%p4) <{position = array<i64: 0>}> : (!llvm.struct<(i32, i1)>) -> i32
    %o4 = "llvm.extractvalue"(%p4) <{position = array<i64: 1>}> : (!llvm.struct<(i32, i1)>) -> i1
    %p5 = "llvm.intr.umul.with.overflow"(%c5, %c6) : (i32, i32) -> !llvm.struct<(i32, i1)>
    %v5 = "llvm.extractvalue"(%p5) <{position = array<i64: 0>}> : (!llvm.struct<(i32, i1)>) -> i32
    %o5 = "llvm.extractvalue"(%p5) <{position = array<i64: 1>}> : (!llvm.struct<(i32, i1)>) -> i1
    %p6 = "llvm.intr.umul.with.overflow"(%c7, %c7) : (i32, i32) -> !llvm.struct<(i32, i1)>
    %v6 = "llvm.extractvalue"(%p6) <{position = array<i64: 0>}> : (!llvm.struct<(i32, i1)>) -> i32
    %o6 = "llvm.extractvalue"(%p6) <{position = array<i64: 1>}> : (!llvm.struct<(i32, i1)>) -> i1
    %p7 = "llvm.intr.umul.with.overflow"(%c4, %c8) : (i32, i32) -> !llvm.struct<(i32, i1)>
    %v7 = "llvm.extractvalue"(%p7) <{position = array<i64: 0>}> : (!llvm.struct<(i32, i1)>) -> i32
    %o7 = "llvm.extractvalue"(%p7) <{position = array<i64: 1>}> : (!llvm.struct<(i32, i1)>) -> i1
    "func.return"(%v0, %o0, %v1, %o1, %v2, %o2, %v3, %o3, %v4, %o4, %v5, %o5, %v6, %o6, %v7, %o7) : (i32, i1, i32, i1, i32, i1, i32, i1, i32, i1, i32, i1, i32, i1, i32, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x80000000#32, 0x1#1, 0x80000000#32, 0x0#1, 0x80000000#32, 0x1#1, 0x00000001#32, 0x0#1, 0x00000000#32, 0x1#1, 0xffffffff#32, 0x0#1, 0x00000000#32, 0x1#1, 0xffffffff#32, 0x0#1]
