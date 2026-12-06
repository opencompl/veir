// RUN: veir-opt %s -p=legalize-riscv64 | filecheck %s

// As in LLVM, `g_smulo` and `g_umulo` are lowered at `i64` to a `g_mul` and a multiply-high: the
// product overflows when its high half is not the extension of its low half. Narrower ones are
// widened first: the `i32` product is exact in `i64`, and overflows when it is not the extension
// of its low 32 bits, while the `i48` product can overflow `i64` as well, so it is an overflowing
// multiplication again.

"builtin.module"() ({
  "func.func"() <{function_type = (i64, i64, i32, i32, i48, i48) -> (), sym_name = "main"}> ({
  ^bb0(%a: i64, %b: i64, %c: i32, %d: i32, %e: i48, %f: i48):
    %smulo, %smulo_ov = "gmir.g_smulo"(%a, %b) : (i64, i64) -> (i64, i1)
    "test.test"(%smulo, %smulo_ov) : (i64, i1) -> ()
    %umulo, %umulo_ov = "gmir.g_umulo"(%a, %b) : (i64, i64) -> (i64, i1)
    "test.test"(%umulo, %umulo_ov) : (i64, i1) -> ()
    %smulo32, %smulo32_ov = "gmir.g_smulo"(%c, %d) : (i32, i32) -> (i32, i1)
    "test.test"(%smulo32, %smulo32_ov) : (i32, i1) -> ()
    %umulo32, %umulo32_ov = "gmir.g_umulo"(%c, %d) : (i32, i32) -> (i32, i1)
    "test.test"(%umulo32, %umulo32_ov) : (i32, i1) -> ()
    %umulo48, %umulo48_ov = "gmir.g_umulo"(%e, %f) : (i48, i48) -> (i48, i1)
    "test.test"(%umulo48, %umulo48_ov) : (i48, i1) -> ()
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:      func.func @main(%[[A:.*]]: i64, %[[B:.*]]: i64, %[[C:.*]]: i32, %[[D:.*]]: i32, %[[E:.*]]: i48, %[[F:.*]]: i48) {
// CHECK-NEXT: %[[V20:.*]] = "gmir.g_mul"(%[[A]], %[[B]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V21:.*]] = "gmir.g_smulh"(%[[A]], %[[B]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V23:.*]] = "gmir.g_constant"() <{"value" = 63 : i64}> : () -> i64
// CHECK-NEXT: %[[V24:.*]] = "gmir.g_ashr"(%[[V20]], %[[V23]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V26:.*]] = "gmir.g_icmp"(%[[V21]], %[[V24]]) <{"predicate" = 1 : i64}> : (i64, i64) -> i64
// CHECK-NEXT: %[[V27:.*]] = "gmir.g_trunc"(%[[V26]]) : (i64) -> i1
// CHECK-NEXT: "test.test"(%[[V20]], %[[V27]]) : (i64, i1) -> ()
// CHECK-NEXT: %[[V28:.*]] = "gmir.g_mul"(%[[A]], %[[B]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V29:.*]] = "gmir.g_umulh"(%[[A]], %[[B]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V30:.*]] = "gmir.g_constant"() <{"value" = 0 : i64}> : () -> i64
// CHECK-NEXT: %[[V32:.*]] = "gmir.g_icmp"(%[[V29]], %[[V30]]) <{"predicate" = 1 : i64}> : (i64, i64) -> i64
// CHECK-NEXT: %[[V33:.*]] = "gmir.g_trunc"(%[[V32]]) : (i64) -> i1
// CHECK-NEXT: "test.test"(%[[V28]], %[[V33]]) : (i64, i1) -> ()
// CHECK-NEXT: %[[V34:.*]] = "gmir.g_sext"(%[[C]]) : (i32) -> i64
// CHECK-NEXT: %[[V35:.*]] = "gmir.g_sext"(%[[D]]) : (i32) -> i64
// CHECK-NEXT: %[[V36:.*]] = "gmir.g_mul"(%[[V34]], %[[V35]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V37:.*]] = "gmir.g_trunc"(%[[V36]]) : (i64) -> i32
// CHECK-NEXT: %[[V38:.*]] = "gmir.g_sext_inreg"(%[[V36]]) <{"sz" = 32 : i64}> : (i64) -> i64
// CHECK-NEXT: %[[V40:.*]] = "gmir.g_icmp"(%[[V36]], %[[V38]]) <{"predicate" = 1 : i64}> : (i64, i64) -> i64
// CHECK-NEXT: %[[V41:.*]] = "gmir.g_trunc"(%[[V40]]) : (i64) -> i1
// CHECK-NEXT: "test.test"(%[[V37]], %[[V41]]) : (i32, i1) -> ()
// CHECK-NEXT: %[[V42:.*]] = "gmir.g_zext"(%[[C]]) : (i32) -> i64
// CHECK-NEXT: %[[V43:.*]] = "gmir.g_zext"(%[[D]]) : (i32) -> i64
// CHECK-NEXT: %[[V44:.*]] = "gmir.g_mul"(%[[V42]], %[[V43]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V45:.*]] = "gmir.g_trunc"(%[[V44]]) : (i64) -> i32
// CHECK-NEXT: %[[V46:.*]] = "gmir.g_constant"() <{"value" = 4294967295 : i64}> : () -> i64
// CHECK-NEXT: %[[V47:.*]] = "gmir.g_and"(%[[V44]], %[[V46]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V49:.*]] = "gmir.g_icmp"(%[[V44]], %[[V47]]) <{"predicate" = 1 : i64}> : (i64, i64) -> i64
// CHECK-NEXT: %[[V50:.*]] = "gmir.g_trunc"(%[[V49]]) : (i64) -> i1
// CHECK-NEXT: "test.test"(%[[V45]], %[[V50]]) : (i32, i1) -> ()
// CHECK-NEXT: %[[V74:.*]] = "gmir.g_anyext"(%[[E]]) : (i48) -> i64
// CHECK-NEXT: %[[V75:.*]] = "gmir.g_constant"() <{"value" = 281474976710655 : i64}> : () -> i64
// CHECK-NEXT: %[[V76:.*]] = "gmir.g_and"(%[[V74]], %[[V75]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V71:.*]] = "gmir.g_anyext"(%[[F]]) : (i48) -> i64
// CHECK-NEXT: %[[V72:.*]] = "gmir.g_constant"() <{"value" = 281474976710655 : i64}> : () -> i64
// CHECK-NEXT: %[[V73:.*]] = "gmir.g_and"(%[[V71]], %[[V72]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V65:.*]] = "gmir.g_mul"(%[[V76]], %[[V73]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V66:.*]] = "gmir.g_umulh"(%[[V76]], %[[V73]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V67:.*]] = "gmir.g_constant"() <{"value" = 0 : i64}> : () -> i64
// CHECK-NEXT: %[[V69:.*]] = "gmir.g_icmp"(%[[V66]], %[[V67]]) <{"predicate" = 1 : i64}> : (i64, i64) -> i64
// CHECK-NEXT: %[[V54:.*]] = "gmir.g_trunc"(%[[V65]]) : (i64) -> i48
// CHECK-NEXT: %[[V55:.*]] = "gmir.g_constant"() <{"value" = 281474976710655 : i64}> : () -> i64
// CHECK-NEXT: %[[V56:.*]] = "gmir.g_and"(%[[V65]], %[[V55]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V63:.*]] = "gmir.g_icmp"(%[[V65]], %[[V56]]) <{"predicate" = 1 : i64}> : (i64, i64) -> i64
// CHECK-NEXT: %[[V61:.*]] = "gmir.g_or"(%[[V69]], %[[V63]]) : (i64, i64) -> i64
// CHECK-NEXT: %[[V62:.*]] = "gmir.g_trunc"(%[[V61]]) : (i64) -> i1
// CHECK-NEXT: "test.test"(%[[V54]], %[[V62]]) : (i48, i1) -> ()
