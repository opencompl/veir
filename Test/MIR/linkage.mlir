// RUN: veir-opt %s -p=riscv > %t
// RUN: veir2mir %t | filecheck %s
// RUN: %if llc %{ veir2mir %t | llc -mtriple=riscv64-unknown-linux-gnu -x mir -o - | filecheck %s --check-prefix=ASM %}

// A function's linkage is carried to its stub definition in the IR module, so
// that a `static` function is a local symbol: two files may then each define
// one of the same name without a duplicate-symbol error at link time. A weak
// declaration stays weak, so that a program need not define it to link.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "local", function_type = !llvm.func<i64 (i64)>, linkage = #llvm.linkage<internal>}> ({
  ^bb0(%a: i64):
    "llvm.return"(%a) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "hook", function_type = !llvm.func<void ()>, linkage = #llvm.linkage<extern_weak>}> ({
  }) : () -> ()
  "llvm.func"() <{sym_name = "exported", function_type = !llvm.func<i64 (i64)>, linkage = #llvm.linkage<external>}> ({
  ^bb0(%a: i64):
    "llvm.call"() <{callee = @hook}> : () -> ()
    %r = "llvm.call"(%a) <{callee = @local}> : (i64) -> i64
    "llvm.return"(%r) : (i64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: define internal i64 @local(i64 %a0)
// CHECK: define i64 @exported(i64 %a0)
// CHECK: declare extern_weak void @hook()

// ASM-NOT: .globl local
// ASM:     .globl exported
// ASM:     .weak hook
