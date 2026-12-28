// RUN: veir-opt %s --print-op-generic -p=mem2reg | filecheck %s
// RUN: veir-opt %s --print-op-generic -p=mem2reg,mem2reg | filecheck %s

"builtin.module"() ({
  "func.func"() <{sym_name = "loop", function_type = (i1, i64) -> i64}> ({
  ^entry(%condition : i1, %initial : i64):
    %one = "arith.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i64}> : (i64) -> !llvm.ptr
    "llvm.store"(%initial, %p) : (i64, !llvm.ptr) -> ()
    "cf.br"() [^loop] : () -> ()
  ^loop:
    %old = "llvm.load"(%p) : (!llvm.ptr) -> i64
    %next = "arith.addi"(%old, %one) : (i64, i64) -> i64
    "llvm.store"(%next, %p) : (i64, !llvm.ptr) -> ()
    "cf.cond_br"(%condition) [^loop, ^exit]
      <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^exit:
    %result = "llvm.load"(%p) : (!llvm.ptr) -> i64
    "func.return"(%result) : (i64) -> ()
  }) : () -> ()

  "func.func"() <{sym_name = "irreducible", function_type = (i1, i8, i8) -> i8}> ({
  ^entry(%condition : i1, %a : i8, %b : i8):
    %one = "arith.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i8}> : (i64) -> !llvm.ptr
    "llvm.store"(%a, %p) : (i8, !llvm.ptr) -> ()
    "cf.cond_br"(%condition) [^left, ^right]
      <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^left:
    "llvm.store"(%b, %p) : (i8, !llvm.ptr) -> ()
    "cf.br"() [^right] : () -> ()
  ^right:
    %value = "llvm.load"(%p) : (!llvm.ptr) -> i8
    "cf.cond_br"(%condition) [^left, ^exit]
      <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^exit:
    "func.return"(%value) : (i8) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK-LABEL: "sym_name" = "loop"
// CHECK-NEXT: ^{{[^ ]+}}([[COND:%[^ ]+]] : i1, [[INITIAL:%[^ ]+]] : i64):
// CHECK-NEXT: [[ONE:%[^ ]+]] = "arith.constant"() <{"value" = 1 : i64}> : () -> i64
// CHECK-NEXT: "cf.br"([[INITIAL]]) [^[[LOOP:[0-9]+]]] : (i64) -> ()
// CHECK-NEXT: ^[[LOOP]]([[OLD:%[^ ]+]] : i64):
// CHECK-NEXT: [[NEXT:%[^ ]+]] = "arith.addi"([[OLD]], [[ONE]]) : (i64, i64) -> i64
// CHECK-NEXT: "cf.cond_br"([[COND]], [[NEXT]]) [^[[LOOP]], ^[[EXIT:[0-9]+]]]
// CHECK-SAME: "operandSegmentSizes" = array<i32: 1, 1, 0>
// CHECK-NEXT: ^[[EXIT]]():
// CHECK-NEXT: "func.return"([[NEXT]]) : (i64) -> ()

// CHECK-LABEL: "sym_name" = "irreducible"
// CHECK-NEXT: ^{{[^ ]+}}([[COND:%[^ ]+]] : i1, [[A:%[^ ]+]] : i8, [[B:%[^ ]+]] : i8):
// CHECK-NEXT: %{{[^ ]+}} = "arith.constant"() <{"value" = 1 : i64}> : () -> i64
// CHECK-NEXT: "cf.cond_br"([[COND]], [[A]], [[A]]) [^[[LEFT:[0-9]+]], ^[[RIGHT:[0-9]+]]]
// CHECK-NEXT: ^[[LEFT]](%{{[^ ]+}} : i8):
// CHECK-NEXT: "cf.br"([[B]]) [^[[RIGHT]]] : (i8) -> ()
// CHECK-NEXT: ^[[RIGHT]]([[VALUE:%[^ ]+]] : i8):
// CHECK-NEXT: "cf.cond_br"([[COND]], [[VALUE]]) [^[[LEFT]], ^[[EXIT:[0-9]+]]]
// CHECK-NEXT: ^[[EXIT]]():
// CHECK-NEXT: "func.return"([[VALUE]]) : (i8) -> ()
