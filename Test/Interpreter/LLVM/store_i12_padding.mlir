// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC_CHECK

// Storing a defined `i12` zeroes the four padding bits in its second byte,
// overwriting the previous contents, so an `i16` load gives the zero-extended value.
//
// llubi agrees. alive-exec still implements the older rule that a non-byte-sized
// value can only be loaded with the type that stored it: the bytes are tagged as
// part of an `i12` store, so the `i16` load is poison whatever the padding holds.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i16 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %ones = "llvm.mlir.constant"() <{value = -1 : i16}> : () -> i16
    %v = "llvm.mlir.constant"() <{value = -1 : i12}> : () -> i12
    %p = "llvm.alloca"(%one) <{elem_type = i16}> : (i64) -> !llvm.ptr
    "llvm.store"(%ones, %p) : (i16, !llvm.ptr) -> ()
    "llvm.store"(%v, %p) : (i12, !llvm.ptr) -> ()
    %r = "llvm.load"(%p) : (!llvm.ptr) -> i16
    "llvm.return"(%r) : (i16) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0fff#16]
// ALIVE_EXEC: Program output: #[poison]
