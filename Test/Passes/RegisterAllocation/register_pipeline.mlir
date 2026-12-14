// RUN: veir-opt %s --print-op-generic -p='register-precolouring-riscv64,register-spilling-riscv64,register-allocation-riscv64{physical}' | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='register-precolouring-riscv64,register-spilling-riscv64,register-allocation-riscv64{physical=true}' | filecheck %s
// RUN: veir-opt %s --print-op-generic -p=register-precolouring-riscv64,register-spilling-riscv64,register-allocation-riscv64 | filecheck %s --check-prefix=VIRTUAL
// RUN: veir-opt %s --print-op-generic -p='register-precolouring-riscv64,register-spilling-riscv64,register-allocation-riscv64{physical=false}' | filecheck %s --check-prefix=VIRTUAL

// The register passes in pipeline order. Precolouring pins argument i to a<i> and copies it into
// a fresh value, and copies result i into its return value in a<i>. Spilling then inserts spills and
// reloads where needed to keep the live values within the register pool. Allocation then gives every
// remaining value a virtual register; with {physical}, it then maps each virtual register to its own
// physical register. The precoloured values keep their registers.
//
// The only physical register the pipeline assigns before precolouring is x0.
//
// Precolouring runs as rewrite patterns, whose driver erases dead operations, so every value in
// these functions is used.

"builtin.module"() ({
  // Non-function operations and declarations are passed over.
  "llvm.mlir.global"() <{addr_space = 0 : i32, alignment = 4 : i64,
    global_type = i32, linkage = #llvm.linkage<external>, sym_name = "global",
    value = 41 : i32}> ({}) : () -> ()

  // CHECK-LABEL: "llvm.mlir.global"()
  // CHECK-SAME:  "sym_name" = "global"

  "riscv_cf.func"() <{sym_name = "external", function_type = (!riscv.reg) -> !riscv.reg}> ({}) : () -> ()

  // CHECK-LABEL: "function_type" = (!riscv.reg) -> !riscv.reg, "sym_name" = "external"}> ({}) : () -> ()

  "riscv_cf.func"() <{sym_name = "return_only", function_type = () -> ()}> ({
    "riscv_cf.return"() : () -> ()
  }) : () -> ()

  // CHECK-LABEL: "sym_name" = "return_only"
  // CHECK-NEXT:  ^{{[^ ]+}}():
  // CHECK-NEXT:  "riscv_cf.return"() : () -> ()

  // A register is reused once its value dies, and assignment restarts from the start of the
  // allocation order in each function.
  "riscv_cf.func"() <{sym_name = "arithmetic", function_type = () -> !riscv.reg}> ({
    %a = "riscv.li"() <{value = 5 : i64}> : () -> !riscv.reg
    %b = "riscv.li"() <{value = 7 : i64}> : () -> !riscv.reg
    %sum = "riscv.add"(%a, %b) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    "riscv_cf.return"(%sum) : (!riscv.reg) -> ()
  }) : () -> ()

  // VIRTUAL-LABEL: "sym_name" = "arithmetic"
  // VIRTUAL-NEXT:  ^{{[^ ]+}}():
  // VIRTUAL-NEXT:  [[A:%[^ ]+]] = "riscv.li"() <{"value" = 5 : i64}> : () -> !riscv.reg<j0>
  // VIRTUAL-NEXT:  [[B:%[^ ]+]] = "riscv.li"() <{"value" = 7 : i64}> : () -> !riscv.reg<j1>
  // VIRTUAL-NEXT:  [[S:%[^ ]+]] = "riscv.add"([[A]], [[B]]) : (!riscv.reg<j0>, !riscv.reg<j1>) -> !riscv.reg<j0>
  // VIRTUAL-NEXT:  [[R:%[^ ]+]] = "riscv.mv"([[S]]) : (!riscv.reg<j0>) -> !riscv.reg<x10>
  // VIRTUAL-NEXT:  "riscv_cf.return"([[R]]) : (!riscv.reg<x10>) -> ()

  // CHECK-LABEL: "sym_name" = "arithmetic"
  // CHECK-NEXT:  ^{{[^ ]+}}():
  // CHECK-NEXT:  [[A:%[^ ]+]] = "riscv.li"() <{"value" = 5 : i64}> : () -> !riscv.reg<x5>
  // CHECK-NEXT:  [[B:%[^ ]+]] = "riscv.li"() <{"value" = 7 : i64}> : () -> !riscv.reg<x6>
  // CHECK-NEXT:  [[S:%[^ ]+]] = "riscv.add"([[A]], [[B]]) : (!riscv.reg<x5>, !riscv.reg<x6>) -> !riscv.reg<x5>
  // CHECK-NEXT:  [[R:%[^ ]+]] = "riscv.mv"([[S]]) : (!riscv.reg<x5>) -> !riscv.reg<x10>
  // CHECK-NEXT:  "riscv_cf.return"([[R]]) : (!riscv.reg<x10>) -> ()

  // A fixed x0 operand is left alone.
  "riscv_cf.func"() <{sym_name = "fixed_zero", function_type = () -> !riscv.reg}> ({
    %a = "riscv.li"() <{value = 5 : i64}> : () -> !riscv.reg
    %zero = "rv64.get_register"() : () -> !riscv.reg<x0>
    %sum = "riscv.add"(%a, %zero) : (!riscv.reg, !riscv.reg<x0>) -> !riscv.reg
    "riscv_cf.return"(%sum) : (!riscv.reg) -> ()
  }) : () -> ()

  // CHECK-LABEL: "sym_name" = "fixed_zero"
  // CHECK-NEXT:  ^{{[^ ]+}}():
  // CHECK-NEXT:  [[A:%[^ ]+]] = "riscv.li"() <{"value" = 5 : i64}> : () -> !riscv.reg<x5>
  // CHECK-NEXT:  [[Z:%[^ ]+]] = "rv64.get_register"() : () -> !riscv.reg<x0>
  // CHECK-NEXT:  [[S:%[^ ]+]] = "riscv.add"([[A]], [[Z]]) : (!riscv.reg<x5>, !riscv.reg<x0>) -> !riscv.reg<x5>
  // CHECK-NEXT:  [[R:%[^ ]+]] = "riscv.mv"([[S]]) : (!riscv.reg<x5>) -> !riscv.reg<x10>
  // CHECK-NEXT:  "riscv_cf.return"([[R]]) : (!riscv.reg<x10>) -> ()

  // Argument i is pinned to a<i> and copied into a fresh value; an unused argument is pinned
  // but not copied. The result is copied into its return value in a0. The signature follows
  // the arguments and its result type stays unassigned.
  "riscv_cf.func"() <{sym_name = "args_and_result", function_type = (!riscv.reg, !riscv.reg, !riscv.reg) -> !riscv.reg}> ({
  ^entry(%a : !riscv.reg, %unused : !riscv.reg, %b : !riscv.reg):
    %s = "riscv.add"(%a, %b) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %t = "riscv.add"(%s, %a) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    "riscv_cf.return"(%t) : (!riscv.reg) -> ()
  }) : () -> ()

  // CHECK-LABEL: "function_type" = (!riscv.reg<x10>, !riscv.reg<x11>, !riscv.reg<x12>) -> !riscv.reg, "sym_name" = "args_and_result"
  // CHECK-NEXT:  ^{{[^ ]+}}([[A:%[^ ]+]] : !riscv.reg<x10>, %{{[^ ]+}} : !riscv.reg<x11>, [[B:%[^ ]+]] : !riscv.reg<x12>):
  // CHECK-NEXT:  [[CA:%[^ ]+]] = "riscv.mv"([[A]]) : (!riscv.reg<x10>) -> !riscv.reg<x5>
  // CHECK-NEXT:  [[CB:%[^ ]+]] = "riscv.mv"([[B]]) : (!riscv.reg<x12>) -> !riscv.reg<x6>
  // CHECK-NEXT:  [[S:%[^ ]+]] = "riscv.add"([[CA]], [[CB]]) : (!riscv.reg<x5>, !riscv.reg<x6>) -> !riscv.reg<x6>
  // CHECK-NEXT:  [[T:%[^ ]+]] = "riscv.add"([[S]], [[CA]]) : (!riscv.reg<x6>, !riscv.reg<x5>) -> !riscv.reg<x6>
  // CHECK-NEXT:  [[R:%[^ ]+]] = "riscv.mv"([[T]]) : (!riscv.reg<x6>) -> !riscv.reg<x10>
  // CHECK-NEXT:  "riscv_cf.return"([[R]]) : (!riscv.reg<x10>) -> ()

  // A result preallocated to x0 is copied into its return value.
  "riscv_cf.func"() <{sym_name = "return_zero", function_type = () -> !riscv.reg}> ({
    %z = "rv64.get_register"() : () -> !riscv.reg<x0>
    "riscv_cf.return"(%z) : (!riscv.reg<x0>) -> ()
  }) : () -> ()

  // CHECK-LABEL: "function_type" = () -> !riscv.reg, "sym_name" = "return_zero"
  // CHECK-NEXT:  ^{{[^ ]+}}():
  // CHECK-NEXT:  [[Z:%[^ ]+]] = "rv64.get_register"() : () -> !riscv.reg<x0>
  // CHECK-NEXT:  [[R:%[^ ]+]] = "riscv.mv"([[Z]]) : (!riscv.reg<x0>) -> !riscv.reg<x10>
  // CHECK-NEXT:  "riscv_cf.return"([[R]]) : (!riscv.reg<x10>) -> ()

  // Returning one value twice copies it twice.
  "riscv_cf.func"() <{sym_name = "same_value_twice", function_type = () -> (!riscv.reg, !riscv.reg)}> ({
    %a = "riscv.li"() <{value = 5 : i64}> : () -> !riscv.reg
    "riscv_cf.return"(%a, %a) : (!riscv.reg, !riscv.reg) -> ()
  }) : () -> ()

  // CHECK-LABEL: "function_type" = () -> (!riscv.reg, !riscv.reg), "sym_name" = "same_value_twice"
  // CHECK-NEXT:  ^{{[^ ]+}}():
  // CHECK-NEXT:  [[A:%[^ ]+]] = "riscv.li"() <{"value" = 5 : i64}> : () -> !riscv.reg<x5>
  // CHECK-NEXT:  [[R0:%[^ ]+]] = "riscv.mv"([[A]]) : (!riscv.reg<x5>) -> !riscv.reg<x10>
  // CHECK-NEXT:  [[R1:%[^ ]+]] = "riscv.mv"([[A]]) : (!riscv.reg<x5>) -> !riscv.reg<x11>
  // CHECK-NEXT:  "riscv_cf.return"([[R0]], [[R1]]) : (!riscv.reg<x10>, !riscv.reg<x11>) -> ()

  // Arguments and return values already in their registers are kept.
  "riscv_cf.func"() <{sym_name = "already_precoloured", function_type = (!riscv.reg<x10>) -> (!riscv.reg, !riscv.reg)}> ({
  ^entry(%a : !riscv.reg<x10>):
    %c = "riscv.mv"(%a) : (!riscv.reg<x10>) -> !riscv.reg
    %d = "riscv.li"() <{value = 7 : i64}> : () -> !riscv.reg
    %r0 = "riscv.mv"(%c) : (!riscv.reg) -> !riscv.reg<x10>
    %r1 = "riscv.mv"(%d) : (!riscv.reg) -> !riscv.reg<x11>
    "riscv_cf.return"(%r0, %r1) : (!riscv.reg<x10>, !riscv.reg<x11>) -> ()
  }) : () -> ()

  // CHECK-LABEL: "function_type" = (!riscv.reg<x10>) -> (!riscv.reg, !riscv.reg), "sym_name" = "already_precoloured"
  // CHECK-NEXT:  ^{{[^ ]+}}([[A:%[^ ]+]] : !riscv.reg<x10>):
  // CHECK-NEXT:  [[C:%[^ ]+]] = "riscv.mv"([[A]]) : (!riscv.reg<x10>) -> !riscv.reg<x5>
  // CHECK-NEXT:  [[D:%[^ ]+]] = "riscv.li"() <{"value" = 7 : i64}> : () -> !riscv.reg<x6>
  // CHECK-NEXT:  [[R0:%[^ ]+]] = "riscv.mv"([[C]]) : (!riscv.reg<x5>) -> !riscv.reg<x10>
  // CHECK-NEXT:  [[R1:%[^ ]+]] = "riscv.mv"([[D]]) : (!riscv.reg<x6>) -> !riscv.reg<x11>
  // CHECK-NEXT:  "riscv_cf.return"([[R0]], [[R1]]) : (!riscv.reg<x10>, !riscv.reg<x11>) -> ()

  // Spilling inserts spills and reloads to make sure the live values stay under budget.
  "riscv_cf.func"() <{sym_name = "spilling_needed", function_type = () -> !riscv.reg}> ({
    %1 = "riscv.li"() <{value = 1 : i64}> : () -> !riscv.reg
    %2 = "riscv.li"() <{value = 2 : i64}> : () -> !riscv.reg
    %3 = "riscv.li"() <{value = 3 : i64}> : () -> !riscv.reg
    %4 = "riscv.li"() <{value = 4 : i64}> : () -> !riscv.reg
    %5 = "riscv.li"() <{value = 5 : i64}> : () -> !riscv.reg
    %6 = "riscv.li"() <{value = 6 : i64}> : () -> !riscv.reg
    %7 = "riscv.li"() <{value = 7 : i64}> : () -> !riscv.reg
    %8 = "riscv.li"() <{value = 8 : i64}> : () -> !riscv.reg
    %9 = "riscv.li"() <{value = 9 : i64}> : () -> !riscv.reg
    %10 = "riscv.li"() <{value = 10 : i64}> : () -> !riscv.reg
    %11 = "riscv.li"() <{value = 11 : i64}> : () -> !riscv.reg
    %12 = "riscv.li"() <{value = 12 : i64}> : () -> !riscv.reg
    %13 = "riscv.li"() <{value = 13 : i64}> : () -> !riscv.reg
    %14 = "riscv.li"() <{value = 14 : i64}> : () -> !riscv.reg
    %15 = "riscv.li"() <{value = 15 : i64}> : () -> !riscv.reg
    %16 = "riscv.li"() <{value = 16 : i64}> : () -> !riscv.reg
    %17 = "riscv.li"() <{value = 17 : i64}> : () -> !riscv.reg
    %18 = "riscv.li"() <{value = 18 : i64}> : () -> !riscv.reg
    %19 = "riscv.li"() <{value = 19 : i64}> : () -> !riscv.reg
    %20 = "riscv.li"() <{value = 20 : i64}> : () -> !riscv.reg
    %21 = "riscv.li"() <{value = 21 : i64}> : () -> !riscv.reg
    %22 = "riscv.li"() <{value = 22 : i64}> : () -> !riscv.reg
    %23 = "riscv.li"() <{value = 23 : i64}> : () -> !riscv.reg
    %24 = "riscv.li"() <{value = 24 : i64}> : () -> !riscv.reg
    %25 = "riscv.li"() <{value = 25 : i64}> : () -> !riscv.reg
    %26 = "riscv.li"() <{value = 26 : i64}> : () -> !riscv.reg
    %27 = "riscv.li"() <{value = 27 : i64}> : () -> !riscv.reg
    %28 = "riscv.li"() <{value = 28 : i64}> : () -> !riscv.reg
    %29 = "riscv.li"() <{value = 29 : i64}> : () -> !riscv.reg
    %30 = "riscv.li"() <{value = 30 : i64}> : () -> !riscv.reg
    %31 = "riscv.li"() <{value = 31 : i64}> : () -> !riscv.reg
    %32 = "riscv.li"() <{value = 32 : i64}> : () -> !riscv.reg
    %33 = "riscv.li"() <{value = 33 : i64}> : () -> !riscv.reg

    %s1 = "riscv.add"(%1, %2) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s2 = "riscv.add"(%s1, %3) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s3 = "riscv.add"(%s2, %4) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s4 = "riscv.add"(%s3, %5) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s5 = "riscv.add"(%s4, %6) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s6 = "riscv.add"(%s5, %7) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s7 = "riscv.add"(%s6, %8) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s8 = "riscv.add"(%s7, %9) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s9 = "riscv.add"(%s8, %10) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s10 = "riscv.add"(%s9, %11) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s11 = "riscv.add"(%s10, %12) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s12 = "riscv.add"(%s11, %13) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s13 = "riscv.add"(%s12, %14) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s14 = "riscv.add"(%s13, %15) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s15 = "riscv.add"(%s14, %16) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s16 = "riscv.add"(%s15, %17) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s17 = "riscv.add"(%s16, %18) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s18 = "riscv.add"(%s17, %19) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s19 = "riscv.add"(%s18, %20) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s20 = "riscv.add"(%s19, %21) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s21 = "riscv.add"(%s20, %22) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s22 = "riscv.add"(%s21, %23) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s23 = "riscv.add"(%s22, %24) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s24 = "riscv.add"(%s23, %25) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s25 = "riscv.add"(%s24, %26) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s26 = "riscv.add"(%s25, %27) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s27 = "riscv.add"(%s26, %28) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s28 = "riscv.add"(%s27, %29) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s29 = "riscv.add"(%s28, %30) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s30 = "riscv.add"(%s29, %31) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s31 = "riscv.add"(%s30, %32) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %s32 = "riscv.add"(%s31, %33) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    "riscv_cf.return"(%s32) : (!riscv.reg) -> ()
  }) : () -> ()

  // CHECK-LABEL: "function_type" = () -> !riscv.reg, "sym_name" = "spilling_needed"
  // CHECK-NEXT:  ^{{[^ ]+}}():

  // The first 26 values fit in registers.
  // CHECK-NEXT:  [[V1:%[^ ]+]] = "riscv.li"() <{"value" = 1 : i64}> : () -> !riscv.reg<x5>
  // CHECK-NEXT:  [[V2:%[^ ]+]] = "riscv.li"() <{"value" = 2 : i64}> : () -> !riscv.reg<x6>
  // CHECK-NEXT:  [[V3:%[^ ]+]] = "riscv.li"() <{"value" = 3 : i64}> : () -> !riscv.reg<x7>
  // CHECK-NEXT:  [[V4:%[^ ]+]] = "riscv.li"() <{"value" = 4 : i64}> : () -> !riscv.reg<x28>
  // CHECK-NEXT:  [[V5:%[^ ]+]] = "riscv.li"() <{"value" = 5 : i64}> : () -> !riscv.reg<x29>
  // CHECK-NEXT:  [[V6:%[^ ]+]] = "riscv.li"() <{"value" = 6 : i64}> : () -> !riscv.reg<x30>
  // CHECK-NEXT:  [[V7:%[^ ]+]] = "riscv.li"() <{"value" = 7 : i64}> : () -> !riscv.reg<x31>
  // CHECK-NEXT:  [[V8:%[^ ]+]] = "riscv.li"() <{"value" = 8 : i64}> : () -> !riscv.reg<x11>
  // CHECK-NEXT:  [[V9:%[^ ]+]] = "riscv.li"() <{"value" = 9 : i64}> : () -> !riscv.reg<x12>
  // CHECK-NEXT:  [[V10:%[^ ]+]] = "riscv.li"() <{"value" = 10 : i64}> : () -> !riscv.reg<x13>
  // CHECK-NEXT:  [[V11:%[^ ]+]] = "riscv.li"() <{"value" = 11 : i64}> : () -> !riscv.reg<x14>
  // CHECK-NEXT:  [[V12:%[^ ]+]] = "riscv.li"() <{"value" = 12 : i64}> : () -> !riscv.reg<x15>
  // CHECK-NEXT:  [[V13:%[^ ]+]] = "riscv.li"() <{"value" = 13 : i64}> : () -> !riscv.reg<x16>
  // CHECK-NEXT:  [[V14:%[^ ]+]] = "riscv.li"() <{"value" = 14 : i64}> : () -> !riscv.reg<x17>
  // CHECK-NEXT:  [[V15:%[^ ]+]] = "riscv.li"() <{"value" = 15 : i64}> : () -> !riscv.reg<x9>
  // CHECK-NEXT:  [[V16:%[^ ]+]] = "riscv.li"() <{"value" = 16 : i64}> : () -> !riscv.reg<x18>
  // CHECK-NEXT:  [[V17:%[^ ]+]] = "riscv.li"() <{"value" = 17 : i64}> : () -> !riscv.reg<x19>
  // CHECK-NEXT:  [[V18:%[^ ]+]] = "riscv.li"() <{"value" = 18 : i64}> : () -> !riscv.reg<x20>
  // CHECK-NEXT:  [[V19:%[^ ]+]] = "riscv.li"() <{"value" = 19 : i64}> : () -> !riscv.reg<x21>
  // CHECK-NEXT:  [[V20:%[^ ]+]] = "riscv.li"() <{"value" = 20 : i64}> : () -> !riscv.reg<x22>
  // CHECK-NEXT:  [[V21:%[^ ]+]] = "riscv.li"() <{"value" = 21 : i64}> : () -> !riscv.reg<x23>
  // CHECK-NEXT:  [[V22:%[^ ]+]] = "riscv.li"() <{"value" = 22 : i64}> : () -> !riscv.reg<x24>
  // CHECK-NEXT:  [[V23:%[^ ]+]] = "riscv.li"() <{"value" = 23 : i64}> : () -> !riscv.reg<x25>
  // CHECK-NEXT:  [[V24:%[^ ]+]] = "riscv.li"() <{"value" = 24 : i64}> : () -> !riscv.reg<x26>
  // CHECK-NEXT:  [[V25:%[^ ]+]] = "riscv.li"() <{"value" = 25 : i64}> : () -> !riscv.reg<x27>
  // CHECK-NEXT:  [[V26:%[^ ]+]] = "riscv.li"() <{"value" = 26 : i64}> : () -> !riscv.reg<x1>

  // Each further value evicts the value that has been loaded the longest and takes its register.
  // CHECK-NEXT:  [[S1:%[^ ]+]] = "riscv_regalloc.spill"([[V1]]) : (!riscv.reg<x5>) -> !riscv.stack<j8>
  // CHECK-NEXT:  [[V27:%[^ ]+]] = "riscv.li"() <{"value" = 27 : i64}> : () -> !riscv.reg<x5>
  // CHECK-NEXT:  [[S2:%[^ ]+]] = "riscv_regalloc.spill"([[V2]]) : (!riscv.reg<x6>) -> !riscv.stack<j7>
  // CHECK-NEXT:  [[V28:%[^ ]+]] = "riscv.li"() <{"value" = 28 : i64}> : () -> !riscv.reg<x6>
  // CHECK-NEXT:  [[S3:%[^ ]+]] = "riscv_regalloc.spill"([[V3]]) : (!riscv.reg<x7>) -> !riscv.stack<j6>
  // CHECK-NEXT:  [[V29:%[^ ]+]] = "riscv.li"() <{"value" = 29 : i64}> : () -> !riscv.reg<x7>
  // CHECK-NEXT:  [[S4:%[^ ]+]] = "riscv_regalloc.spill"([[V4]]) : (!riscv.reg<x28>) -> !riscv.stack<j5>
  // CHECK-NEXT:  [[V30:%[^ ]+]] = "riscv.li"() <{"value" = 30 : i64}> : () -> !riscv.reg<x28>
  // CHECK-NEXT:  [[S5:%[^ ]+]] = "riscv_regalloc.spill"([[V5]]) : (!riscv.reg<x29>) -> !riscv.stack<j4>
  // CHECK-NEXT:  [[V31:%[^ ]+]] = "riscv.li"() <{"value" = 31 : i64}> : () -> !riscv.reg<x29>
  // CHECK-NEXT:  [[S6:%[^ ]+]] = "riscv_regalloc.spill"([[V6]]) : (!riscv.reg<x30>) -> !riscv.stack<j3>
  // CHECK-NEXT:  [[V32:%[^ ]+]] = "riscv.li"() <{"value" = 32 : i64}> : () -> !riscv.reg<x30>
  // CHECK-NEXT:  [[S7:%[^ ]+]] = "riscv_regalloc.spill"([[V7]]) : (!riscv.reg<x31>) -> !riscv.stack<j2>
  // CHECK-NEXT:  [[V33:%[^ ]+]] = "riscv.li"() <{"value" = 33 : i64}> : () -> !riscv.reg<x31>

  // The first add needs values 1 and 2 back in registers, which evicts values 8 and 9. Stack slots
  // are allocated like registers, so each spill gets its own slot.
  // CHECK-NEXT:  [[S8:%[^ ]+]] = "riscv_regalloc.spill"([[V8]]) : (!riscv.reg<x11>) -> !riscv.stack<j1>
  // CHECK-NEXT:  [[S9:%[^ ]+]] = "riscv_regalloc.spill"([[V9]]) : (!riscv.reg<x12>) -> !riscv.stack<j0>
  // CHECK-NEXT:  [[R1:%[^ ]+]] = "riscv_regalloc.reload"([[S1]]) : (!riscv.stack<j8>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[R2:%[^ ]+]] = "riscv_regalloc.reload"([[S2]]) : (!riscv.stack<j7>) -> !riscv.reg<x11>
  // CHECK-NEXT:  [[A1:%[^ ]+]] = "riscv.add"([[R1]], [[R2]]) : (!riscv.reg<x12>, !riscv.reg<x11>) -> !riscv.reg<x12>

  // Each following add frees the register of its reloaded operand, so reloading the next spilled
  // value evicts nothing.
  // CHECK-NEXT:  [[R3:%[^ ]+]] = "riscv_regalloc.reload"([[S3]]) : (!riscv.stack<j6>) -> !riscv.reg<x11>
  // CHECK-NEXT:  [[A2:%[^ ]+]] = "riscv.add"([[A1]], [[R3]]) : (!riscv.reg<x12>, !riscv.reg<x11>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[R4:%[^ ]+]] = "riscv_regalloc.reload"([[S4]]) : (!riscv.stack<j5>) -> !riscv.reg<x11>
  // CHECK-NEXT:  [[A3:%[^ ]+]] = "riscv.add"([[A2]], [[R4]]) : (!riscv.reg<x12>, !riscv.reg<x11>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[R5:%[^ ]+]] = "riscv_regalloc.reload"([[S5]]) : (!riscv.stack<j4>) -> !riscv.reg<x11>
  // CHECK-NEXT:  [[A4:%[^ ]+]] = "riscv.add"([[A3]], [[R5]]) : (!riscv.reg<x12>, !riscv.reg<x11>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[R6:%[^ ]+]] = "riscv_regalloc.reload"([[S6]]) : (!riscv.stack<j3>) -> !riscv.reg<x11>
  // CHECK-NEXT:  [[A5:%[^ ]+]] = "riscv.add"([[A4]], [[R6]]) : (!riscv.reg<x12>, !riscv.reg<x11>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[R7:%[^ ]+]] = "riscv_regalloc.reload"([[S7]]) : (!riscv.stack<j2>) -> !riscv.reg<x11>
  // CHECK-NEXT:  [[A6:%[^ ]+]] = "riscv.add"([[A5]], [[R7]]) : (!riscv.reg<x12>, !riscv.reg<x11>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[R8:%[^ ]+]] = "riscv_regalloc.reload"([[S8]]) : (!riscv.stack<j1>) -> !riscv.reg<x11>
  // CHECK-NEXT:  [[A7:%[^ ]+]] = "riscv.add"([[A6]], [[R8]]) : (!riscv.reg<x12>, !riscv.reg<x11>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[R9:%[^ ]+]] = "riscv_regalloc.reload"([[S9]]) : (!riscv.stack<j0>) -> !riscv.reg<x11>
  // CHECK-NEXT:  [[A8:%[^ ]+]] = "riscv.add"([[A7]], [[R9]]) : (!riscv.reg<x12>, !riscv.reg<x11>) -> !riscv.reg<x12>

  // Values 10 to 33 were never evicted, so the remaining adds need no spill code.
  // CHECK-NEXT:  [[A9:%[^ ]+]] = "riscv.add"([[A8]], [[V10]]) : (!riscv.reg<x12>, !riscv.reg<x13>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A10:%[^ ]+]] = "riscv.add"([[A9]], [[V11]]) : (!riscv.reg<x12>, !riscv.reg<x14>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A11:%[^ ]+]] = "riscv.add"([[A10]], [[V12]]) : (!riscv.reg<x12>, !riscv.reg<x15>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A12:%[^ ]+]] = "riscv.add"([[A11]], [[V13]]) : (!riscv.reg<x12>, !riscv.reg<x16>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A13:%[^ ]+]] = "riscv.add"([[A12]], [[V14]]) : (!riscv.reg<x12>, !riscv.reg<x17>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A14:%[^ ]+]] = "riscv.add"([[A13]], [[V15]]) : (!riscv.reg<x12>, !riscv.reg<x9>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A15:%[^ ]+]] = "riscv.add"([[A14]], [[V16]]) : (!riscv.reg<x12>, !riscv.reg<x18>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A16:%[^ ]+]] = "riscv.add"([[A15]], [[V17]]) : (!riscv.reg<x12>, !riscv.reg<x19>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A17:%[^ ]+]] = "riscv.add"([[A16]], [[V18]]) : (!riscv.reg<x12>, !riscv.reg<x20>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A18:%[^ ]+]] = "riscv.add"([[A17]], [[V19]]) : (!riscv.reg<x12>, !riscv.reg<x21>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A19:%[^ ]+]] = "riscv.add"([[A18]], [[V20]]) : (!riscv.reg<x12>, !riscv.reg<x22>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A20:%[^ ]+]] = "riscv.add"([[A19]], [[V21]]) : (!riscv.reg<x12>, !riscv.reg<x23>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A21:%[^ ]+]] = "riscv.add"([[A20]], [[V22]]) : (!riscv.reg<x12>, !riscv.reg<x24>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A22:%[^ ]+]] = "riscv.add"([[A21]], [[V23]]) : (!riscv.reg<x12>, !riscv.reg<x25>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A23:%[^ ]+]] = "riscv.add"([[A22]], [[V24]]) : (!riscv.reg<x12>, !riscv.reg<x26>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A24:%[^ ]+]] = "riscv.add"([[A23]], [[V25]]) : (!riscv.reg<x12>, !riscv.reg<x27>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A25:%[^ ]+]] = "riscv.add"([[A24]], [[V26]]) : (!riscv.reg<x12>, !riscv.reg<x1>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A26:%[^ ]+]] = "riscv.add"([[A25]], [[V27]]) : (!riscv.reg<x12>, !riscv.reg<x5>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A27:%[^ ]+]] = "riscv.add"([[A26]], [[V28]]) : (!riscv.reg<x12>, !riscv.reg<x6>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A28:%[^ ]+]] = "riscv.add"([[A27]], [[V29]]) : (!riscv.reg<x12>, !riscv.reg<x7>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A29:%[^ ]+]] = "riscv.add"([[A28]], [[V30]]) : (!riscv.reg<x12>, !riscv.reg<x28>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A30:%[^ ]+]] = "riscv.add"([[A29]], [[V31]]) : (!riscv.reg<x12>, !riscv.reg<x29>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A31:%[^ ]+]] = "riscv.add"([[A30]], [[V32]]) : (!riscv.reg<x12>, !riscv.reg<x30>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[A32:%[^ ]+]] = "riscv.add"([[A31]], [[V33]]) : (!riscv.reg<x12>, !riscv.reg<x31>) -> !riscv.reg<x12>
  // CHECK-NEXT:  [[RET:%[^ ]+]] = "riscv.mv"([[A32]]) : (!riscv.reg<x12>) -> !riscv.reg<x10>
  // CHECK-NEXT:  "riscv_cf.return"([[RET]]) : (!riscv.reg<x10>) -> ()
}) : () -> ()
