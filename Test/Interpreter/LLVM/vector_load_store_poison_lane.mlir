// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// Poison is per lane: only the low half of the source is initialized, so lane 1
// of the loaded vector is poison while lane 0 is defined. Storing the vector
// keeps that: the low `i32` reads back as the stored value.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i32 ()>}> ({
    ^bb0():
      %one = "llvm.mlir.constant"() <{ "value" = 1 : i64 }> : () -> i64
      %src = "llvm.alloca"(%one) <{ "elem_type" = i64 }> : (i64) -> !llvm.ptr
      %dst = "llvm.alloca"(%one) <{ "elem_type" = i64 }> : (i64) -> !llvm.ptr
      %val = "llvm.mlir.constant"() <{ "value" = 7 : i32 }> : () -> i32
      "llvm.store"(%val, %src) : (i32, !llvm.ptr) -> ()
      %vec = "llvm.load"(%src) : (!llvm.ptr) -> vector<2xi32>
      "llvm.store"(%vec, %dst) : (vector<2xi32>, !llvm.ptr) -> ()
      %lane0 = "llvm.load"(%dst) : (!llvm.ptr) -> i32
      "llvm.return"(%lane0) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x00000007#32]
