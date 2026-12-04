// RUN: veir-opt %s -p=riscv > %t
// RUN: veir2mir %t | filecheck %s
// RUN: %if llc %{ veir2mir %t | llc -mtriple=riscv64-unknown-linux-gnu -x mir -o - | filecheck %s --check-prefix=ASM %}

// Every MIR function has alignment 4, as llc gives it without the C extension:
// otherwise the MIR parser makes it 1, which a function in a section of its own
// then keeps. An explicit alignment (`__attribute__((aligned))`) goes on the stub.
// Zero means unspecified alignment in MLIR and must not become LLVM's invalid
// `align 0`; the MIR function still gets the target's minimum alignment.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "aligned_func", function_type = !llvm.func<void ()>, linkage = #llvm.linkage<external>, alignment = 64 : i64}> ({
    "llvm.return"() : () -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "own_section", function_type = !llvm.func<void ()>, linkage = #llvm.linkage<external>, section = ".text.own"}> ({
    "llvm.return"() : () -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "zero_align", function_type = !llvm.func<void ()>, linkage = #llvm.linkage<external>, alignment = 0 : i64, section = ".text.zero"}> ({
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:       define i64 @aligned_func() #0 align 64 {
// CHECK:       define i64 @own_section() #0 section ".text.own" {
// CHECK:       define i64 @zero_align() #0 section ".text.zero" {
// CHECK-LABEL: name: aligned_func
// CHECK-NEXT:  alignment: 4
// CHECK-LABEL: name: own_section
// CHECK-NEXT:  alignment: 4
// CHECK-LABEL: name: zero_align
// CHECK-NEXT:  alignment: 4

// ASM:       .p2align 6
// ASM-NEXT:  .type aligned_func,@function
// ASM:       .section .text.own,"ax",@progbits
// ASM:       .p2align 2
// ASM-NEXT:  .type own_section,@function
// ASM:       .section .text.zero,"ax",@progbits
// ASM:       .p2align 2
// ASM-NEXT:  .type zero_align,@function
