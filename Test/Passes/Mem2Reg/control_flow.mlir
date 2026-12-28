// RUN: veir-opt %s --print-op-generic -p=mem2reg | filecheck %s
// RUN: veir-opt %s --print-op-generic -p=mem2reg,mem2reg | filecheck %s

"builtin.module"() ({
"func.func"() <{sym_name = "diamond", function_type = (i1, i32, i32, i32) -> i32}> ({
^entry(%condition : i1, %initial : i32, %a : i32, %b : i32):
  %one = "arith.constant"() <{value = 1 : i64}> : () -> i64
  %p = "llvm.alloca"(%one) <{elem_type = i32}> : (i64) -> !llvm.ptr
  "llvm.store"(%initial, %p) : (i32, !llvm.ptr) -> ()
  "cf.cond_br"(%condition) [^left, ^right]
    <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^left:
  "llvm.store"(%a, %p) : (i32, !llvm.ptr) -> ()
  "cf.br"() [^join] : () -> ()
^right:
  "llvm.store"(%b, %p) : (i32, !llvm.ptr) -> ()
  "cf.br"() [^join] : () -> ()
^join:
  %result = "llvm.load"(%p) : (!llvm.ptr) -> i32
  "func.return"(%result) : (i32) -> ()
}) : () -> ()

"func.func"() <{sym_name = "cfg", function_type = (i32) -> i32}> ({
  ^entry(%a: i32):
    %one = "arith.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i32}> : (i64) -> !llvm.ptr
    "llvm.store"(%a, %p) : (i32, !llvm.ptr) -> ()
    "cf.br"() [^exit] : () -> ()
  ^exit:
    %r = "llvm.load"(%p) : (!llvm.ptr) -> i32
    "func.return"(%r) : (i32) -> ()
  }) : () -> ()

"llvm.func"() <{sym_name = "duplicate_edges", function_type = !llvm.func<i16 (i1, i1, i16, i16, i16)>}> ({
^entry(%c : i1, %d : i1, %initial : i16, %a : i16, %b : i16):
  %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
  %p = "llvm.alloca"(%one) <{elem_type = i16, alignment = 1 : i64}> : (i64) -> !llvm.ptr
  "llvm.store"(%initial, %p) <{alignment = 1 : i64}> : (i16, !llvm.ptr) -> ()
  "llvm.cond_br"(%c) [^left, ^right] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^left:
  "llvm.store"(%a, %p) <{alignment = 1 : i64}> : (i16, !llvm.ptr) -> ()
  "llvm.cond_br"(%d, %a, %b) [^join, ^join]
    <{operandSegmentSizes = array<i32: 1, 1, 1>, branch_weights = array<i32: 3, 7>}> : (i1, i16, i16) -> ()
^right:
  "llvm.store"(%b, %p) <{alignment = 1 : i64}> : (i16, !llvm.ptr) -> ()
  "llvm.br"(%initial) [^join] : (i16) -> ()
^join(%existing : i16):
  %value = "llvm.load"(%p) <{alignment = 1 : i64}> : (!llvm.ptr) -> i16
  %result = "llvm.add"(%existing, %value) : (i16, i16) -> i16
  "llvm.return"(%result) : (i16) -> ()
}) : () -> ()

}) : () -> ()

// CHECK-LABEL: "sym_name" = "diamond"
// CHECK-NEXT: ^{{[^ ]+}}([[COND:%[^ ]+]] : i1, %{{[^ ]+}} : i32, [[A:%[^ ]+]] : i32, [[B:%[^ ]+]] : i32):
// CHECK-NEXT: %{{[^ ]+}} = "arith.constant"() <{"value" = 1 : i64}> : () -> i64
// CHECK-NEXT: "cf.cond_br"([[COND]]) [^[[LEFT:[0-9]+]], ^[[RIGHT:[0-9]+]]]
// CHECK-NEXT: ^[[LEFT]]():
// CHECK-NEXT: "cf.br"([[A]]) [^[[JOIN:[0-9]+]]] : (i32) -> ()
// CHECK-NEXT: ^[[RIGHT]]():
// CHECK-NEXT: "cf.br"([[B]]) [^[[JOIN]]] : (i32) -> ()
// CHECK-NEXT: ^[[JOIN]]([[VALUE:%[^ ]+]] : i32):
// CHECK-NEXT: "func.return"([[VALUE]]) : (i32) -> ()
// CHECK-NEXT: }) : () -> ()

// CHECK-LABEL: "sym_name" = "cfg"
// CHECK-NEXT: ^{{[^ ]+}}([[A:%[^ ]+]] : i32):
// CHECK-NEXT: %{{[^ ]+}} = "arith.constant"() <{"value" = 1 : i64}> : () -> i64
// CHECK-NEXT: "cf.br"() [^[[EXIT:[0-9]+]]] : () -> ()
// CHECK-NEXT: ^[[EXIT]]():
// CHECK-NEXT: "func.return"([[A]]) : (i32) -> ()
// CHECK-NEXT: }) : () -> ()

// CHECK-LABEL: "sym_name" = "duplicate_edges"
// CHECK-NEXT: ^{{[^ ]+}}([[C:%[^ ]+]] : i1, [[D:%[^ ]+]] : i1, [[INITIAL:%[^ ]+]] : i16, [[A:%[^ ]+]] : i16, [[B:%[^ ]+]] : i16):
// CHECK-NEXT: %{{[^ ]+}} = "llvm.mlir.constant"() <{"value" = 1 : i64}> : () -> i64
// CHECK-NEXT: "llvm.cond_br"([[C]]) [^[[LEFT:[0-9]+]], ^[[RIGHT:[0-9]+]]]
// CHECK-NEXT: ^[[LEFT]]():
// CHECK-NEXT: "llvm.cond_br"([[D]], [[A]], [[A]], [[B]], [[A]]) [^[[JOIN:[0-9]+]], ^[[JOIN]]]
// CHECK-SAME: "branch_weights" = array<i32: 3, 7>
// CHECK-SAME: "operandSegmentSizes" = array<i32: 1, 2, 2>
// CHECK-NEXT: ^[[RIGHT]]():
// CHECK-NEXT: "llvm.br"([[INITIAL]], [[B]]) [^[[JOIN]]] : (i16, i16) -> ()
// CHECK-NEXT: ^[[JOIN]]([[OLD:%[^ ]+]] : i16, [[VALUE:%[^ ]+]] : i16):
// CHECK-NEXT: [[RESULT:%[^ ]+]] = "llvm.add"([[OLD]], [[VALUE]]) : (i16, i16) -> i16
// CHECK-NEXT: "llvm.return"([[RESULT]]) : (i16) -> ()
// CHECK-NEXT: }) : () -> ()
