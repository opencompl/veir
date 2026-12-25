// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// A vector is stored lane by lane, lowest lane first: loading the bytes of an
// `i64` as `vector<2xi32>` and storing them back leaves them unchanged, and
// lane 0 is the low half.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i64 ()>}> ({
    ^bb0():
      %one = "llvm.mlir.constant"() <{ "value" = 1 : i64 }> : () -> i64
      %src = "llvm.alloca"(%one) <{ "elem_type" = i64 }> : (i64) -> !llvm.ptr
      %dst = "llvm.alloca"(%one) <{ "elem_type" = i64 }> : (i64) -> !llvm.ptr
      %val = "llvm.mlir.constant"() <{ "value" = 8589934593 : i64 }> : () -> i64
      "llvm.store"(%val, %src) : (i64, !llvm.ptr) -> ()
      %vec = "llvm.load"(%src) : (!llvm.ptr) -> vector<2xi32>
      "llvm.store"(%vec, %dst) : (vector<2xi32>, !llvm.ptr) -> ()
      %lane0 = "llvm.load"(%dst) : (!llvm.ptr) -> i32
      %wide0 = "llvm.zext"(%lane0) : (i32) -> i64
      %whole = "llvm.load"(%dst) : (!llvm.ptr) -> i64
      %sum = "llvm.add"(%whole, %wide0) : (i64, i64) -> i64
      "llvm.return"(%sum) : (i64) -> ()
  }) : () -> ()
}) : () -> ()

// 0x0000000200000001 + 1
// CHECK: Program output: #[0x0000000200000002#64]
