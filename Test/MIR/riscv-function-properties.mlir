// RUN: veir2mir %s > %t.mir
// RUN: filecheck %s --input-file=%t.mir
// RUN: %if llc %{ llc -mtriple=riscv64-unknown-linux-gnu -x mir -start-after=finalize-isel %t.mir -o %t.s %}
// RUN: %if llc %{ filecheck %s --input-file=%t.s --check-prefix=ASM %}
// RUN: %if llc %{ not grep -E '\.globl[[:space:]]+rv_local|\.hidden[[:space:]]+rv_local_hidden' %t.s %}

// Direct RISC-V input carries the same function metadata as lowered llvm.func.
// Preserve it on both definitions and declarations in the stub IR module.
// A local symbol keeps default visibility, as LLVM IR requires.

"builtin.module"() ({
  "riscv_cf.func"() <{sym_name = "rv_local", function_type = () -> (), linkage = #llvm.linkage<internal>, section = ".text.rvlocal", alignment = 64 : i64}> ({
    "riscv_cf.return"() : () -> ()
  }) : () -> ()
  "riscv_cf.func"() <{sym_name = "rv_hook", function_type = () -> (), linkage = #llvm.linkage<extern_weak>, visibility_ = 1 : i64}> ({
  }) : () -> ()
  "riscv_cf.func"() <{sym_name = "rv_hidden", function_type = () -> (), visibility_ = 1 : i64}> ({
    "riscv_cf.call"() <{callee = @rv_hook}> : () -> ()
    "riscv_cf.call"() <{callee = @rv_local}> : () -> ()
    "riscv_cf.return"() : () -> ()
  }) : () -> ()
  "riscv_cf.func"() <{sym_name = "rv_protected", function_type = () -> (), visibility_ = 2 : i64}> ({
    "riscv_cf.return"() : () -> ()
  }) : () -> ()
  "riscv_cf.func"() <{sym_name = "rv_local_hidden", function_type = () -> (), linkage = #llvm.linkage<internal>, visibility_ = 1 : i64}> ({
    "riscv_cf.return"() : () -> ()
  }) : () -> ()
  "riscv_cf.func"() <{sym_name = "rv_zero_align", function_type = () -> (), visibility_ = 0 : i64, alignment = 0 : i64}> ({
    "riscv_cf.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: define internal i64 @rv_local() #0 section ".text.rvlocal" align 64 {
// CHECK: define hidden i64 @rv_hidden() #0 {
// CHECK: define protected i64 @rv_protected() #0 {
// CHECK: define internal i64 @rv_local_hidden() #0 {
// CHECK: define i64 @rv_zero_align() #0 {
// CHECK: declare extern_weak hidden void @rv_hook()
// CHECK-LABEL: name: rv_local
// CHECK-NEXT: alignment: 4

// ASM:      .section .text.rvlocal,"ax",@progbits
// ASM:      .p2align 6
// ASM-NEXT: .type rv_local,@function
// ASM:      rv_local:
// ASM:      .hidden rv_hidden
// ASM:      .protected rv_protected
// ASM:      .hidden rv_hook
// ASM:      .weak rv_hook
