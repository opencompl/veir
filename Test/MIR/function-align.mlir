// RUN: veir-opt %s -p=riscv > %t
// RUN: veir2mir %t | filecheck %s
// RUN: %if llc %{ veir2mir %t | llc -mtriple=riscv64-unknown-linux-gnu -x mir -o - | filecheck %s --check-prefix=ASM %}

// Every MIR function has alignment 4, as llc gives it without the C extension:
// otherwise the MIR parser makes it 1, which a function in a section of its own
// then keeps. An explicit alignment (`__attribute__((aligned))`) goes on the stub.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "aligned_func", function_type = !llvm.func<void ()>, linkage = #llvm.linkage<external>, alignment = 64 : i64}> ({
    "llvm.return"() : () -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "own_section", function_type = !llvm.func<void ()>, linkage = #llvm.linkage<external>, section = ".text.own"}> ({
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:       define i64 @aligned_func() #0 align 64 {
// CHECK:       define i64 @own_section() #0 section ".text.own" {
// CHECK-LABEL: name: aligned_func
// CHECK-NEXT:  alignment: 4
// CHECK-LABEL: name: own_section
// CHECK-NEXT:  alignment: 4

// ASM:       .p2align 6
// ASM-NEXT:  .type aligned_func,@function
// ASM:       .section .text.own,"ax",@progbits
// ASM:       .p2align 2
// ASM-NEXT:  .type own_section,@function
