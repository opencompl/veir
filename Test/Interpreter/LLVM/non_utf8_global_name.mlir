// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the translator only accepts bare names in `llvm.mlir.addressof`.

// Distinct byte strings must stay distinct even when neither is valid UTF-8.
"builtin.module"() ({
  "llvm.mlir.global"() <{addr_space = 0 : i32, constant, global_type = i8, linkage = #llvm.linkage<internal>, sym_name = "a\09\FF", value = 17 : i8}> ({
  }) : () -> ()
  "llvm.mlir.global"() <{addr_space = 0 : i32, constant, global_type = i8, linkage = #llvm.linkage<internal>, sym_name = "a\09\FE", value = 99 : i8}> ({
  }) : () -> ()
  "llvm.func"() <{function_type = !llvm.func<i8 ()>, sym_name = "main"}> ({
    %a = "llvm.mlir.addressof"() <{global_name = @"a\09\FF"}> : () -> !llvm.ptr
    %v = "llvm.load"(%a) : (!llvm.ptr) -> i8
    "llvm.return"(%v) : (i8) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x11#8]
