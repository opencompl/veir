// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s --print-op-generic -p=llvm-to-gmir | veir-interpret | filecheck %s
// RUN: veir-opt %s --print-op-generic -p=llvm-to-gmir,isel-riscv64 | veir-interpret | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the translator only accepts bare names in `llvm.mlir.addressof`.

// The quotes in `@"g"` delimit the name. Looking up the raw reference
// would instead load from the second global, whose name includes quotes.
"builtin.module"() ({
  "llvm.mlir.global"() <{addr_space = 0 : i32, constant, global_type = i32, linkage = #llvm.linkage<internal>, sym_name = "g", value = 41 : i32}> ({
  }) : () -> ()
  "llvm.mlir.global"() <{addr_space = 0 : i32, constant, global_type = i32, linkage = #llvm.linkage<internal>, sym_name = "\22g\22", value = 99 : i32}> ({
  }) : () -> ()
  "llvm.func"() <{function_type = !llvm.func<i32 ()>, sym_name = "main"}> ({
    %p = "llvm.mlir.addressof"() <{global_name = @"g"}> : () -> !llvm.ptr
    %r = "llvm.load"(%p) : (!llvm.ptr) -> i32
    "llvm.return"(%r) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x00000029#32]
