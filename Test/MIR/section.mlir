// RUN: veir-opt %s -p=riscv > %t
// RUN: veir2mir %t | filecheck %s
// RUN: %if llc %{ veir2mir %t | llc -mtriple=riscv64-unknown-linux-gnu -x mir -o - | filecheck %s --check-prefix=ASM %}

// A symbol's section is carried to the stub IR module. This places
// `__attribute__((section(...)))` symbols, and keeps `@llvm.compiler.used`
// (from `__attribute__((used))`) in `llvm.metadata`, where llc requires it.

"builtin.module"() ({
  "llvm.mlir.global"() <{global_type = i32, linkage = #llvm.linkage<external>, sym_name = "section_var", section = ".data.mysec", alignment = 4 : i64, value = 6 : i32}> ({}) : () -> ()
  "llvm.mlir.global"() <{global_type = i32, linkage = #llvm.linkage<internal>, sym_name = "kept_var", alignment = 4 : i64, value = 8 : i32}> ({}) : () -> ()
  "llvm.mlir.global"() <{global_type = !llvm.array<2 x !llvm.ptr>, linkage = #llvm.linkage<appending>, section = "llvm.metadata", sym_name = "llvm.compiler.used"}> ({
    %0 = "llvm.mlir.addressof"() <{global_name = @kept_var}> : () -> !llvm.ptr
    %1 = "llvm.mlir.addressof"() <{global_name = @section_func}> : () -> !llvm.ptr
    %2 = "llvm.mlir.undef"() : () -> !llvm.array<2 x !llvm.ptr>
    %3 = "llvm.insertvalue"(%2, %0) <{position = array<i64: 0>}> : (!llvm.array<2 x !llvm.ptr>, !llvm.ptr) -> !llvm.array<2 x !llvm.ptr>
    %4 = "llvm.insertvalue"(%3, %1) <{position = array<i64: 1>}> : (!llvm.array<2 x !llvm.ptr>, !llvm.ptr) -> !llvm.array<2 x !llvm.ptr>
    "llvm.return"(%4) : (!llvm.array<2 x !llvm.ptr>) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "section_func", function_type = !llvm.func<void ()>, linkage = #llvm.linkage<internal>, section = ".text.my\"sec"}> ({
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK-DAG: @section_var = global i32 6, section ".data.mysec", align 4
// CHECK-DAG: @llvm.compiler.used = appending global [2 x ptr] [ptr @kept_var, ptr @section_func], section "llvm.metadata"
// CHECK-DAG: define internal i64 @section_func() #0 section ".text.my\22sec" {

// ASM-DAG: .section ".text.my\"sec","ax",@progbits
// ASM-DAG: section_func:
// ASM-DAG: .section .data.mysec,"aw",@progbits
// ASM-DAG: section_var:
// ASM-NOT: llvm.metadata
