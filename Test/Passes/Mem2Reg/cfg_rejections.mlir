// RUN: veir-opt %s --print-op-generic -p=mem2reg | filecheck %s

"builtin.module"() ({
  // This version requires an initialising store in the entry block.
  "func.func"() <{sym_name = "branch_initialisation", function_type = (i1, i32, i32) -> i32}> ({
  ^entry(%c : i1, %a : i32, %b : i32):
    %one = "arith.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i32}> : (i64) -> !llvm.ptr
    "cf.cond_br"(%c) [^left, ^right] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^left:
    "llvm.store"(%a, %p) : (i32, !llvm.ptr) -> ()
    "cf.br"() [^join] : () -> ()
  ^right:
    "llvm.store"(%b, %p) : (i32, !llvm.ptr) -> ()
    "cf.br"() [^join] : () -> ()
  ^join:
    %r = "llvm.load"(%p) : (!llvm.ptr) -> i32
    "func.return"(%r) : (i32) -> ()
  }) : () -> ()

  // Cleanup must not discover an unprocessed load or store after forwarding.
  "func.func"() <{sym_name = "unreachable_use", function_type = (i32) -> i32}> ({
  ^entry(%a : i32):
    %one = "arith.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i32}> : (i64) -> !llvm.ptr
    "llvm.store"(%a, %p) : (i32, !llvm.ptr) -> ()
    "cf.br"() [^exit] : () -> ()
  ^dead:
    "llvm.store"(%a, %p) : (i32, !llvm.ptr) -> ()
    "cf.br"() [^exit] : () -> ()
  ^exit:
    %r = "llvm.load"(%p) : (!llvm.ptr) -> i32
    "func.return"(%r) : (i32) -> ()
  }) : () -> ()

  // An unreachable incoming edge still needs an operand when a block argument is added.
  "func.func"() <{sym_name = "unreachable_predecessor", function_type = (i1, i32, i32) -> i32}> ({
  ^entry(%c : i1, %a : i32, %b : i32):
    %one = "arith.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i32}> : (i64) -> !llvm.ptr
    "llvm.store"(%a, %p) : (i32, !llvm.ptr) -> ()
    "cf.cond_br"(%c) [^left, ^join] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^left:
    "llvm.store"(%b, %p) : (i32, !llvm.ptr) -> ()
    "cf.br"() [^join] : () -> ()
  ^dead:
    "cf.br"() [^join] : () -> ()
  ^join:
    %r = "llvm.load"(%p) : (!llvm.ptr) -> i32
    "func.return"(%r) : (i32) -> ()
  }) : () -> ()

  "llvm.func"() <{sym_name = "switch", function_type = !llvm.func<i32 (i32)>}> ({
  ^entry(%key : i32):
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i32}> : (i64) -> !llvm.ptr
    "llvm.store"(%key, %p) : (i32, !llvm.ptr) -> ()
    "llvm.switch"(%key) [^exit]
      <{case_operand_segments = array<i32>, operandSegmentSizes = array<i32: 1, 0, 0>}> : (i32) -> ()
  ^exit:
    %r = "llvm.load"(%p) : (!llvm.ptr) -> i32
    "llvm.return"(%r) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK-LABEL: "sym_name" = "branch_initialisation"
// CHECK: [[P:%[^ ]+]] = "llvm.alloca"
// CHECK: "llvm.store"(%{{[^ ]+}}, [[P]])
// CHECK: "llvm.store"(%{{[^ ]+}}, [[P]])
// CHECK: ^{{[0-9]+}}():
// CHECK-NEXT: [[R:%[^ ]+]] = "llvm.load"([[P]])
// CHECK-NEXT: "func.return"([[R]]) : (i32) -> ()

// CHECK-LABEL: "sym_name" = "unreachable_use"
// CHECK: [[P:%[^ ]+]] = "llvm.alloca"
// CHECK: "llvm.store"(%{{[^ ]+}}, [[P]])
// CHECK: "llvm.store"(%{{[^ ]+}}, [[P]])
// CHECK: [[R:%[^ ]+]] = "llvm.load"([[P]])
// CHECK-NEXT: "func.return"([[R]]) : (i32) -> ()

// CHECK-LABEL: "sym_name" = "unreachable_predecessor"
// CHECK: [[P:%[^ ]+]] = "llvm.alloca"
// CHECK: "llvm.store"(%{{[^ ]+}}, [[P]])
// CHECK: "llvm.store"(%{{[^ ]+}}, [[P]])
// CHECK: ^{{[0-9]+}}():
// CHECK: [[R:%[^ ]+]] = "llvm.load"([[P]])
// CHECK-NEXT: "func.return"([[R]]) : (i32) -> ()

// CHECK-LABEL: "sym_name" = "switch"
// CHECK: [[P:%[^ ]+]] = "llvm.alloca"
// CHECK-NEXT: "llvm.store"(%{{[^ ]+}}, [[P]])
// CHECK-NEXT: "llvm.switch"
// CHECK-NEXT: ^{{[0-9]+}}():
// CHECK-NEXT: [[R:%[^ ]+]] = "llvm.load"([[P]])
// CHECK-NEXT: "llvm.return"([[R]]) : (i32) -> ()
