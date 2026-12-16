// RUN: veir-opt %s --print-op-generic -p=call-lowering-riscv64 | filecheck %s

// A variadic function's fixed arguments are lowered like those of any other
// function, and it stays variadic. A call to one is lowered, its variadic
// arguments passed like fixed ones.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "clobber", function_type = !llvm.func<void ()>}> ({}) : () -> ()
  "llvm.func"() <{sym_name = "vararg", function_type = !llvm.func<i64 (i64, ...)>}> ({
  ^bb0(%x: i64):
    "llvm.call"() <{callee = @clobber}> : () -> ()
    "llvm.return"(%x) : (i64) -> ()
  }) : () -> ()
  // CHECK-LABEL: "function_type" = !llvm.func<!riscv.reg (!riscv.reg, ...)>, "sym_name" = "vararg"
  // CHECK-NEXT: ^{{.*}}(%{{.*}} : !riscv.reg):
  // Save incoming variadic registers before the call can clobber them.
  // CHECK-NEXT: %[[AREA:.*]] = "riscv_stack.vararg_area"() : () -> !riscv.reg
  // CHECK-NEXT: %[[A1:.*]] = "rv64.get_register"() : () -> !riscv.reg<x11>
  // CHECK-NEXT: "riscv.sd"(%[[A1]], %[[AREA]]) <{"value" = 0 : i64}>
  // CHECK:      %[[A7:.*]] = "rv64.get_register"() : () -> !riscv.reg<x17>
  // CHECK-NEXT: "riscv.sd"(%[[A7]], %[[AREA]]) <{"value" = 48 : i64}>
  // CHECK:      "riscv_cf.call"() <{"callee" = @clobber}>
  // CHECK: "riscv_cf.return"(%{{.*}}) : (!riscv.reg) -> ()
  "llvm.func"() <{sym_name = "printf", function_type = !llvm.func<i32 (ptr, ...)>}> ({}) : () -> ()
  "llvm.func"() <{sym_name = "caller", function_type = !llvm.func<void (ptr, i64)>}> ({
  ^bb0(%p: !llvm.ptr, %x: i64):
    %r = "llvm.call"(%p, %x) <{callee = @printf, var_callee_type = !llvm.func<i32 (ptr, ...)>}> : (!llvm.ptr, i64) -> i32
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "caller"
  // CHECK: "riscv_cf.call"(%{{.*}}, %{{.*}}) <{"callee" = @printf}> : (!riscv.reg, !riscv.reg) -> !riscv.reg
}) : () -> ()
