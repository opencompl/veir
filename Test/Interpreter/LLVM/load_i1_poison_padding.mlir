// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the `llvm.byte` type: alive-exec rejects it and llubi crashes on it.

// Only the padding bits are poison; bit 0 is a defined zero. An `i1` load
// must still be poison. Inspect the byte too to verify the poison mask.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!llvm.byte<8>, i1)}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i8}> : (i64) -> !llvm.ptr
    %poison = "llvm.mlir.poison"() : () -> i8
    %byte = "llvm.bitcast"(%poison) : (i8) -> !llvm.byte<8>
    %shift = "llvm.mlir.constant"() <{value = 1 : i8}> : () -> i8
    %padding = "llvm.shl"(%byte, %shift) : (!llvm.byte<8>, i8) -> !llvm.byte<8>
    "llvm.store"(%padding, %p) : (!llvm.byte<8>, !llvm.ptr) -> ()
    %raw = "llvm.load"(%p) : (!llvm.ptr) -> !llvm.byte<8>
    %b = "llvm.load"(%p) : (!llvm.ptr) -> i1
    "func.return"(%raw, %b) : (!llvm.byte<8>, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0b???????0#8, poison]
