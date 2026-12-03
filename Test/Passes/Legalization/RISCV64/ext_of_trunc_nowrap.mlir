// RUN: veir-opt %s -p=legalize-riscv64 | filecheck %s

// The matching no-wrap flag guarantees that extending back to the original
// width recovers the input. Cover booleans and the other narrow ABI widths.
"builtin.module"() ({
  "func.func"() <{function_type = (i64) -> (i64, i64, i64, i64), sym_name = "unsigned"}> ({
  ^bb0(%x: i64):
    %t1 = "gmir.g_trunc"(%x) <{overflowFlags = 2 : i32}> : (i64) -> i1
    %t8 = "gmir.g_trunc"(%x) <{overflowFlags = 2 : i32}> : (i64) -> i8
    %t16 = "gmir.g_trunc"(%x) <{overflowFlags = 2 : i32}> : (i64) -> i16
    %t32 = "gmir.g_trunc"(%x) <{overflowFlags = 2 : i32}> : (i64) -> i32
    %z1 = "gmir.g_zext"(%t1) : (i1) -> i64
    %z8 = "gmir.g_zext"(%t8) : (i8) -> i64
    %z16 = "gmir.g_zext"(%t16) : (i16) -> i64
    %z32 = "gmir.g_zext"(%t32) : (i32) -> i64
    "func.return"(%z1, %z8, %z16, %z32) : (i64, i64, i64, i64) -> ()
  }) : () -> ()
  // CHECK-LABEL: func.func @unsigned(
  // CHECK-SAME: %[[U:.*]]: i64)
  // CHECK-NEXT: "func.return"(%[[U]], %[[U]], %[[U]], %[[U]])

  "func.func"() <{function_type = (i64) -> (i64, i64, i64, i64), sym_name = "signed"}> ({
  ^bb0(%x: i64):
    %t1 = "gmir.g_trunc"(%x) <{overflowFlags = 1 : i32}> : (i64) -> i1
    %t8 = "gmir.g_trunc"(%x) <{overflowFlags = 1 : i32}> : (i64) -> i8
    %t16 = "gmir.g_trunc"(%x) <{overflowFlags = 1 : i32}> : (i64) -> i16
    %t32 = "gmir.g_trunc"(%x) <{overflowFlags = 1 : i32}> : (i64) -> i32
    %s1 = "gmir.g_sext"(%t1) : (i1) -> i64
    %s8 = "gmir.g_sext"(%t8) : (i8) -> i64
    %s16 = "gmir.g_sext"(%t16) : (i16) -> i64
    %s32 = "gmir.g_sext"(%t32) : (i32) -> i64
    "func.return"(%s1, %s8, %s16, %s32) : (i64, i64, i64, i64) -> ()
  }) : () -> ()
  // CHECK-LABEL: func.func @signed(
  // CHECK-SAME: %[[S:.*]]: i64)
  // CHECK-NEXT: "func.return"(%[[S]], %[[S]], %[[S]], %[[S]])

  // Extra poison-generating flags do not prevent the refinement.
  "func.func"() <{function_type = (i64) -> (i64, i64), sym_name = "both_flags"}> ({
  ^bb0(%x: i64):
    %t = "gmir.g_trunc"(%x) <{overflowFlags = 3 : i32}> : (i64) -> i8
    %z = "gmir.g_zext"(%t) <{nneg}> : (i8) -> i64
    %s = "gmir.g_sext"(%t) : (i8) -> i64
    "func.return"(%z, %s) : (i64, i64) -> ()
  }) : () -> ()
  // CHECK-LABEL: func.func @both_flags(
  // CHECK-SAME: %[[B:.*]]: i64)
  // CHECK-NEXT: "func.return"(%[[B]], %[[B]])

  // A signed guarantee does not justify zero extension, or vice versa:
  // -1 -> i1 -> zext is 1, and 1 -> i1 -> sext is -1.
  "func.func"() <{function_type = (i64, i64) -> (i64, i64), sym_name = "wrong_flags"}> ({
  ^bb0(%x: i64, %y: i64):
    %ts = "gmir.g_trunc"(%x) <{overflowFlags = 1 : i32}> : (i64) -> i1
    %tu = "gmir.g_trunc"(%y) <{overflowFlags = 2 : i32}> : (i64) -> i1
    %z = "gmir.g_zext"(%ts) : (i1) -> i64
    %s = "gmir.g_sext"(%tu) : (i1) -> i64
    "func.return"(%z, %s) : (i64, i64) -> ()
  }) : () -> ()
  // CHECK-LABEL: func.func @wrong_flags(
  // CHECK-SAME: %[[X:.*]]: i64, %[[Y:.*]]: i64)
  // CHECK: %[[MASK:.*]] = "gmir.g_constant"() <{"value" = 1 : i64}>
  // CHECK-NEXT: %[[Z:.*]] = "gmir.g_and"(%[[X]], %[[MASK]])
  // CHECK-NEXT: %[[SE:.*]] = "gmir.g_sext_inreg"(%[[Y]]) <{"sz" = 1 : i64}>
  // CHECK-NEXT: "func.return"(%[[Z]], %[[SE]])

  // The round-trip fold requires matching types, even with the right flag.
  "func.func"() <{function_type = (i64) -> i32, sym_name = "different_width"}> ({
  ^bb0(%x: i64):
    %t = "gmir.g_trunc"(%x) <{overflowFlags = 2 : i32}> : (i64) -> i1
    %z = "gmir.g_zext"(%t) : (i1) -> i32
    "func.return"(%z) : (i32) -> ()
  }) : () -> ()
  // CHECK-LABEL: func.func @different_width
  // CHECK: %[[R:.*]] = "gmir.g_trunc"(%{{.*}}) : (i64) -> i32
  // CHECK-NEXT: "func.return"(%[[R]]) : (i32) -> ()
}) : () -> ()
