// RUN: veir-opt %s --print-op-generic -p=call-lowering-riscv64 | filecheck %s
// RUN: veir-opt %s --print-op-generic -p=riscv | filecheck %s

// Eight integer arguments fit in a0-a7; a ninth goes on the stack. Calls with
// either are lowered, direct or indirect. An indirect target pointer does not
// consume an argument register.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "caller", function_type = !llvm.func<i64 (i64, ptr)>}> ({
  ^bb0(%a: i64, %p: !llvm.ptr):
    %l8 = "llvm.call"(%a, %a, %a, %a, %a, %a, %a, %a) <{callee = @llvm_eight}> : (i64, i64, i64, i64, i64, i64, i64, i64) -> i64
    %l9 = "llvm.call"(%l8, %a, %a, %a, %a, %a, %a, %a, %a) <{callee = @llvm_nine}> : (i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
    %i8 = "llvm.call"(%p, %l9, %a, %a, %a, %a, %a, %a, %a) : (!llvm.ptr, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
    %i9 = "llvm.call"(%p, %i8, %a, %a, %a, %a, %a, %a, %a, %a) : (!llvm.ptr, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
    "llvm.return"(%i9) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "llvm_eight", function_type = !llvm.func<i64 (i64, i64, i64, i64, i64, i64, i64, i64)>, sym_visibility = "private"}> ({}) : () -> ()
  "llvm.func"() <{sym_name = "llvm_nine", function_type = !llvm.func<i64 (i64, i64, i64, i64, i64, i64, i64, i64, i64)>, sym_visibility = "private"}> ({}) : () -> ()
}) : () -> ()

// CHECK-LABEL: "sym_name" = "caller"
// CHECK: "riscv_cf.call"({{.*}}) <{"callee" = @llvm_eight}>
// CHECK: "riscv_cf.call"({{.*}}) <{"callee" = @llvm_nine}> : (!riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg) -> !riscv.reg
// CHECK: "riscv_cf.call"({{.*}}) : (!riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg) -> !riscv.reg
// CHECK: "riscv_cf.call"({{.*}}) : (!riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg) -> !riscv.reg
// CHECK-NOT: "llvm.call"
// CHECK: "riscv_cf.return"
