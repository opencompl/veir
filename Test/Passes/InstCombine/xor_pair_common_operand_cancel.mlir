// REQUIRES: instcombine-rules
// RUN: veir-opt %s --print-op-generic -p=instcombine | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='apply-patterns{xor_pair_common_operand_cancel}' | filecheck %s

// (a ^ c) ^ (b ^ c) --> a ^ b, for any operand orientation of the three xors,
// provided both inner xors have no other uses.

"builtin.module"() ({
  "func.func"() <{sym_name = "authored_order", function_type = (i8, i8, i8) -> i8}> ({
  ^bb0(%a: i8, %b: i8, %c: i8):
    %l = "llvm.xor"(%a, %c) : (i8, i8) -> i8
    %r = "llvm.xor"(%b, %c) : (i8, i8) -> i8
    %v = "llvm.xor"(%l, %r) : (i8, i8) -> i8
    "func.return"(%v) : (i8) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "authored_order"
  // CHECK: ^{{.*}}(%[[A:[^ ]+]] : i8, %[[B:[^ ]+]] : i8, %{{[^ ]+}} : i8):
  // CHECK-NEXT: %[[V:.*]] = "llvm.xor"(%[[A]], %[[B]]) : (i8, i8) -> i8
  // CHECK-NEXT: "func.return"(%[[V]])

  // All three nodes commuted; the result keeps the outer xor's operand order.
  "func.func"() <{sym_name = "all_commuted", function_type = (i32, i32, i32) -> i32}> ({
  ^bb0(%a: i32, %b: i32, %c: i32):
    %l = "llvm.xor"(%c, %a) : (i32, i32) -> i32
    %r = "llvm.xor"(%c, %b) : (i32, i32) -> i32
    %v = "llvm.xor"(%r, %l) : (i32, i32) -> i32
    "func.return"(%v) : (i32) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "all_commuted"
  // CHECK: ^{{.*}}(%[[A:[^ ]+]] : i32, %[[B:[^ ]+]] : i32, %{{[^ ]+}} : i32):
  // CHECK-NEXT: %[[V:.*]] = "llvm.xor"(%[[B]], %[[A]]) : (i32, i32) -> i32
  // CHECK-NEXT: "func.return"(%[[V]])

  // Odd width.
  "func.func"() <{sym_name = "odd_width", function_type = (i3, i3, i3) -> i3}> ({
  ^bb0(%a: i3, %b: i3, %c: i3):
    %l = "llvm.xor"(%c, %a) : (i3, i3) -> i3
    %r = "llvm.xor"(%b, %c) : (i3, i3) -> i3
    %v = "llvm.xor"(%l, %r) : (i3, i3) -> i3
    "func.return"(%v) : (i3) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "odd_width"
  // CHECK: "llvm.xor"
  // CHECK-NOT: "llvm.xor"
  // CHECK: "func.return"

  // Negative: no common operand.
  "func.func"() <{sym_name = "no_common_operand", function_type = (i8, i8, i8, i8) -> i8}> ({
  ^bb0(%a: i8, %b: i8, %c: i8, %d: i8):
    %l = "llvm.xor"(%a, %c) : (i8, i8) -> i8
    %r = "llvm.xor"(%b, %d) : (i8, i8) -> i8
    %v = "llvm.xor"(%l, %r) : (i8, i8) -> i8
    "func.return"(%v) : (i8) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "no_common_operand"
  // CHECK: "llvm.xor"
  // CHECK: "llvm.xor"
  // CHECK: "llvm.xor"
  // CHECK: "func.return"

  // Negative: an inner xor has a second use, so the rewrite is not profitable.
  "func.func"() <{sym_name = "inner_multi_use", function_type = (i8, i8, i8) -> (i8, i8)}> ({
  ^bb0(%a: i8, %b: i8, %c: i8):
    %l = "llvm.xor"(%a, %c) : (i8, i8) -> i8
    %r = "llvm.xor"(%b, %c) : (i8, i8) -> i8
    %v = "llvm.xor"(%l, %r) : (i8, i8) -> i8
    "func.return"(%v, %l) : (i8, i8) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "inner_multi_use"
  // CHECK: "llvm.xor"
  // CHECK: "llvm.xor"
  // CHECK: "llvm.xor"
  // CHECK: "func.return"
}) : () -> ()
