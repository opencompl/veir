// RUN: veir-opt %s --print-op-generic -p=llvm-to-gmir > %t
// RUN: filecheck %s --input-file=%t --check-prefix=GMIR
// RUN: veir-interpret %t | filecheck %s
// RUN: %if ctree %{ veir-interpret --ctree %t | filecheck %s %}

// Each overflow intrinsic becomes the generic opcode with two results, and the `extractvalue`s
// of its struct become these results, without any operation. The intrinsics have no semantics
// in the `llvm` dialect yet, so the expected values are written out: each one is run on operands
// whose result just overflows `i8`, and on operands whose result just fits.

// GMIR:     "gmir.g_saddo"(%{{.*}}, %{{.*}}) : (i8, i8) -> (i8, i1)
// GMIR:     "gmir.g_uaddo"(%{{.*}}, %{{.*}}) : (i8, i8) -> (i8, i1)
// GMIR:     "gmir.g_ssubo"(%{{.*}}, %{{.*}}) : (i8, i8) -> (i8, i1)
// GMIR:     "gmir.g_usubo"(%{{.*}}, %{{.*}}) : (i8, i8) -> (i8, i1)
// GMIR:     "gmir.g_smulo"(%{{.*}}, %{{.*}}) : (i8, i8) -> (i8, i1)
// GMIR:     "gmir.g_umulo"(%{{.*}}, %{{.*}}) : (i8, i8) -> (i8, i1)
// GMIR-NOT: with.overflow
// GMIR-NOT: llvm.extractvalue
// GMIR-NOT: llvm.struct

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1)}> ({
    %c0 = "llvm.mlir.constant"() <{value = 100 : i8}> : () -> i8
    %c1 = "llvm.mlir.constant"() <{value = 27 : i8}> : () -> i8
    %c2 = "llvm.mlir.constant"() <{value = 200 : i8}> : () -> i8
    %c3 = "llvm.mlir.constant"() <{value = 55 : i8}> : () -> i8
    %c4 = "llvm.mlir.constant"() <{value = -100 : i8}> : () -> i8
    %c5 = "llvm.mlir.constant"() <{value = 28 : i8}> : () -> i8
    %c6 = "llvm.mlir.constant"() <{value = 1 : i8}> : () -> i8
    %c7 = "llvm.mlir.constant"() <{value = 2 : i8}> : () -> i8
    %c8 = "llvm.mlir.constant"() <{value = 16 : i8}> : () -> i8
    %c9 = "llvm.mlir.constant"() <{value = 8 : i8}> : () -> i8
    %c10 = "llvm.mlir.constant"() <{value = -16 : i8}> : () -> i8
    %c11 = "llvm.mlir.constant"() <{value = 15 : i8}> : () -> i8
    %c12 = "llvm.mlir.constant"() <{value = 17 : i8}> : () -> i8
    %p0 = "llvm.intr.sadd.with.overflow"(%c0, %c0) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v0 = "llvm.extractvalue"(%p0) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o0 = "llvm.extractvalue"(%p0) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p1 = "llvm.intr.sadd.with.overflow"(%c0, %c1) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v1 = "llvm.extractvalue"(%p1) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o1 = "llvm.extractvalue"(%p1) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p2 = "llvm.intr.uadd.with.overflow"(%c2, %c0) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v2 = "llvm.extractvalue"(%p2) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o2 = "llvm.extractvalue"(%p2) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p3 = "llvm.intr.uadd.with.overflow"(%c2, %c3) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v3 = "llvm.extractvalue"(%p3) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o3 = "llvm.extractvalue"(%p3) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p4 = "llvm.intr.ssub.with.overflow"(%c4, %c0) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v4 = "llvm.extractvalue"(%p4) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o4 = "llvm.extractvalue"(%p4) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p5 = "llvm.intr.ssub.with.overflow"(%c4, %c5) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v5 = "llvm.extractvalue"(%p5) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o5 = "llvm.extractvalue"(%p5) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p6 = "llvm.intr.usub.with.overflow"(%c6, %c7) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v6 = "llvm.extractvalue"(%p6) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o6 = "llvm.extractvalue"(%p6) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p7 = "llvm.intr.usub.with.overflow"(%c7, %c7) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v7 = "llvm.extractvalue"(%p7) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o7 = "llvm.extractvalue"(%p7) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p8 = "llvm.intr.smul.with.overflow"(%c8, %c9) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v8 = "llvm.extractvalue"(%p8) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o8 = "llvm.extractvalue"(%p8) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p9 = "llvm.intr.smul.with.overflow"(%c10, %c9) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v9 = "llvm.extractvalue"(%p9) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o9 = "llvm.extractvalue"(%p9) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p10 = "llvm.intr.umul.with.overflow"(%c8, %c8) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v10 = "llvm.extractvalue"(%p10) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o10 = "llvm.extractvalue"(%p10) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p11 = "llvm.intr.umul.with.overflow"(%c11, %c12) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v11 = "llvm.extractvalue"(%p11) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o11 = "llvm.extractvalue"(%p11) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    "func.return"(%v0, %o0, %v1, %o1, %v2, %o2, %v3, %o3, %v4, %o4, %v5, %o5, %v6, %o6, %v7, %o7, %v8, %o8, %v9, %o9, %v10, %o10, %v11, %o11) : (i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0xc8#8, 0x1#1, 0x7f#8, 0x0#1, 0x2c#8, 0x1#1, 0xff#8, 0x0#1, 0x38#8, 0x1#1, 0x80#8, 0x0#1, 0xff#8, 0x1#1, 0x00#8, 0x0#1, 0x80#8, 0x1#1, 0x80#8, 0x0#1, 0x00#8, 0x1#1, 0xff#8, 0x0#1]
