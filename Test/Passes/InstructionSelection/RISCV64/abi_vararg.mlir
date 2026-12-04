// RUN: veir-opt %s --print-op-generic -p=call-lowering-riscv64 | filecheck %s

// A variadic function is left entirely unlowered, even when its fixed
// arguments are all passed in registers: its variadic arguments are not modeled.
// A call to one is lowered, its variadic arguments passed like fixed ones.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "vararg", function_type = !llvm.func<i64 (i64, ...)>}> ({
  ^bb0(%x: i64):
    "llvm.return"(%x) : (i64) -> ()
  }) : () -> ()
  // CHECK-LABEL: "function_type" = !llvm.func<i64 (i64, ...)>, "sym_name" = "vararg"
  // CHECK-NEXT: ^{{.*}}(%{{.*}} : i64):
  // CHECK-NEXT: "llvm.return"(%{{.*}}) : (i64) -> ()
  "llvm.func"() <{sym_name = "printf", function_type = !llvm.func<i32 (ptr, ...)>}> ({}) : () -> ()
  "llvm.func"() <{sym_name = "caller", function_type = !llvm.func<void (ptr, i64)>}> ({
  ^bb0(%p: !llvm.ptr, %x: i64):
    %r = "llvm.call"(%p, %x) <{callee = @printf, var_callee_type = !llvm.func<i32 (ptr, ...)>}> : (!llvm.ptr, i64) -> i32
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "caller"
  // CHECK: "riscv_cf.call"(%{{.*}}, %{{.*}}) <{"callee" = @printf}> : (!riscv.reg, !riscv.reg) -> !riscv.reg
}) : () -> ()
