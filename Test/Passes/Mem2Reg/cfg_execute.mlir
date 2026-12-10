// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s --print-op-generic -p=mem2reg > %t
// RUN: filecheck %s --input-file=%t --check-prefix=IR
// RUN: veir-interpret %t | filecheck %s

// Sum 0, 1 and 5 iterations, reinitialising the slot before each inner loop.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> i32}> ({
  ^entry:
    %count = "arith.constant"() <{value = 1 : i64}> : () -> i64
    %zero = "arith.constant"() <{value = 0 : i32}> : () -> i32
    %one = "arith.constant"() <{value = 1 : i32}> : () -> i32
    %three = "arith.constant"() <{value = 3 : i32}> : () -> i32
    %five = "arith.constant"() <{value = 5 : i32}> : () -> i32
    %p = "llvm.alloca"(%count) <{elem_type = i32}> : (i64) -> !llvm.ptr
    "llvm.store"(%zero, %p) : (i32, !llvm.ptr) -> ()
    "cf.br"(%zero, %zero) [^outer] : (i32, i32) -> ()
  ^outer(%test : i32, %total : i32):
    %again = "arith.cmpi"(%test, %three) <{predicate = 2 : i64}> : (i32, i32) -> i1
    "cf.cond_br"(%again) [^setup, ^exit]
      <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^setup:
    "llvm.store"(%zero, %p) : (i32, !llvm.ptr) -> ()
    %first = "arith.cmpi"(%test, %zero) <{predicate = 0 : i64}> : (i32, i32) -> i1
    %second = "arith.cmpi"(%test, %one) <{predicate = 0 : i64}> : (i32, i32) -> i1
    %later = "arith.select"(%second, %one, %five) : (i1, i32, i32) -> i32
    %n = "arith.select"(%first, %zero, %later) : (i1, i32, i32) -> i32
    "cf.br"(%zero) [^header] : (i32) -> ()
  ^header(%i : i32):
    %more = "arith.cmpi"(%i, %n) <{predicate = 2 : i64}> : (i32, i32) -> i1
    "cf.cond_br"(%more) [^body, ^complete]
      <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^body:
    %old = "llvm.load"(%p) : (!llvm.ptr) -> i32
    %next = "arith.addi"(%old, %i) : (i32, i32) -> i32
    "llvm.store"(%next, %p) : (i32, !llvm.ptr) -> ()
    %j = "arith.addi"(%i, %one) : (i32, i32) -> i32
    "cf.br"(%j) [^header] : (i32) -> ()
  ^complete:
    %sum = "llvm.load"(%p) : (!llvm.ptr) -> i32
    %newTotal = "arith.addi"(%total, %sum) : (i32, i32) -> i32
    %newTest = "arith.addi"(%test, %one) : (i32, i32) -> i32
    "cf.br"(%newTest, %newTotal) [^outer] : (i32, i32) -> ()
  ^exit:
    "func.return"(%total) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0000000a#32]
// IR-LABEL: "sym_name" = "main"
// IR-NOT: "llvm.alloca"
// IR-NOT: "llvm.load"
// IR-NOT: "llvm.store"
// IR: "func.return"
