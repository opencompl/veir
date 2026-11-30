// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE_CHECK
// NO_CROSS_CHECK: volatile loads are nondeterministic, so a reference interpreter need not read back 42.

// The CTree interpreter lets a volatile load return any value, poison included,
// since something outside the program may change a volatile location. Its
// runner chooses zero bits, so the volatile reload reads 0 there, while the plain
// load and the `Interp` interpreter read the 42 that was stored.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i32, i32)}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %v = "llvm.mlir.constant"() <{value = 42 : i32}> : () -> i32
    %p = "llvm.alloca"(%one) <{elem_type = i32}> : (i64) -> !llvm.ptr
    "llvm.store"(%v, %p) : (i32, !llvm.ptr) -> ()
    %plain = "llvm.load"(%p) : (!llvm.ptr) -> i32
    %vol = "llvm.load"(%p) <{volatile_}> : (!llvm.ptr) -> i32
    "func.return"(%plain, %vol) : (i32, i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0000002a#32, 0x0000002a#32]
// CTREE: Program output: #[0x0000002a#32, 0x00000000#32]
