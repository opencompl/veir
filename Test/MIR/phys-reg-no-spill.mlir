// RUN: veir-opt %s -p='register-precolouring-riscv64,register-spilling-riscv64,register-allocation-riscv64{physical}' | veir2mir | filecheck %s
// RUN: veir-opt %s -p='register-precolouring-riscv64,register-spilling-riscv64,register-allocation-riscv64{physical}' | veir2mir | not grep ':gpr'

// The functions of `Passes/RegisterAllocation/register_pipeline.mlir` that need no spill code, after
// precolouring, spilling and physical allocation. Every value is in a physical register, so the MIR
// names registers instead of virtual registers and is ready for the passes after register
// allocation; the second RUN line checks that no virtual register is defined.

"builtin.module"() ({
  "llvm.mlir.global"() <{addr_space = 0 : i32, alignment = 4 : i64,
    global_type = i32, linkage = #llvm.linkage<external>, sym_name = "global",
    value = 41 : i32}> ({}) : () -> ()

  "riscv_cf.func"() <{sym_name = "external", function_type = (!riscv.reg) -> !riscv.reg}> ({}) : () -> ()

  "riscv_cf.func"() <{sym_name = "return_only", function_type = () -> ()}> ({
    "riscv_cf.return"() : () -> ()
  }) : () -> ()

  // CHECK-LABEL: name: return_only
  // CHECK:       body:
  // CHECK-NEXT:    bb.0:
  // CHECK-NEXT:      PseudoRET

  "riscv_cf.func"() <{sym_name = "arithmetic", function_type = () -> !riscv.reg}> ({
    %a = "riscv.li"() <{value = 5 : i64}> : () -> !riscv.reg
    %b = "riscv.li"() <{value = 7 : i64}> : () -> !riscv.reg
    %sum = "riscv.add"(%a, %b) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    "riscv_cf.return"(%sum) : (!riscv.reg) -> ()
  }) : () -> ()

  // CHECK-LABEL: name: arithmetic
  // CHECK:       body:
  // CHECK-NEXT:    bb.0:
  // CHECK-NEXT:      $x5 = PseudoLI 5
  // CHECK-NEXT:      $x6 = PseudoLI 7
  // CHECK-NEXT:      $x5 = ADD $x5, $x6
  // CHECK-NEXT:      $x10 = COPY $x5
  // CHECK-NEXT:      PseudoRET implicit $x10

  "riscv_cf.func"() <{sym_name = "fixed_zero", function_type = () -> !riscv.reg}> ({
    %a = "riscv.li"() <{value = 5 : i64}> : () -> !riscv.reg
    %zero = "rv64.get_register"() : () -> !riscv.reg<x0>
    %sum = "riscv.add"(%a, %zero) : (!riscv.reg, !riscv.reg<x0>) -> !riscv.reg
    "riscv_cf.return"(%sum) : (!riscv.reg) -> ()
  }) : () -> ()

  // CHECK-LABEL: name: fixed_zero
  // CHECK:       body:
  // CHECK-NEXT:    bb.0:
  // CHECK-NEXT:      $x5 = PseudoLI 5
  // CHECK-NEXT:      $x5 = ADD $x5, $x0
  // CHECK-NEXT:      $x10 = COPY $x5
  // CHECK-NEXT:      PseudoRET implicit $x10

  "riscv_cf.func"() <{sym_name = "args_and_result", function_type = (!riscv.reg, !riscv.reg, !riscv.reg) -> !riscv.reg}> ({
  ^entry(%a : !riscv.reg, %unused : !riscv.reg, %b : !riscv.reg):
    %s = "riscv.add"(%a, %b) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    %t = "riscv.add"(%s, %a) : (!riscv.reg, !riscv.reg) -> !riscv.reg
    "riscv_cf.return"(%t) : (!riscv.reg) -> ()
  }) : () -> ()

  // The arguments are pinned to their argument registers, so they need no copy of their own.
  // CHECK-LABEL: name: args_and_result
  // CHECK:       liveins:
  // CHECK-NEXT:    - { reg: '$x10' }
  // CHECK-NEXT:    - { reg: '$x11' }
  // CHECK-NEXT:    - { reg: '$x12' }
  // CHECK-NEXT:  body:
  // CHECK-NEXT:    bb.0:
  // CHECK-NEXT:      liveins: $x10, $x11, $x12
  // CHECK-NEXT:      $x5 = COPY $x10
  // CHECK-NEXT:      $x6 = COPY $x12
  // CHECK-NEXT:      $x6 = ADD $x5, $x6
  // CHECK-NEXT:      $x6 = ADD $x6, $x5
  // CHECK-NEXT:      $x10 = COPY $x6
  // CHECK-NEXT:      PseudoRET implicit $x10


  "riscv_cf.func"() <{sym_name = "return_zero", function_type = () -> !riscv.reg}> ({
    %z = "rv64.get_register"() : () -> !riscv.reg<x0>
    "riscv_cf.return"(%z) : (!riscv.reg<x0>) -> ()
  }) : () -> ()

  // CHECK-LABEL: name: return_zero
  // CHECK:       body:
  // CHECK-NEXT:    bb.0:
  // CHECK-NEXT:      $x10 = COPY $x0
  // CHECK-NEXT:      PseudoRET implicit $x10

  "riscv_cf.func"() <{sym_name = "same_value_twice", function_type = () -> (!riscv.reg, !riscv.reg)}> ({
    %a = "riscv.li"() <{value = 5 : i64}> : () -> !riscv.reg
    "riscv_cf.return"(%a, %a) : (!riscv.reg, !riscv.reg) -> ()
  }) : () -> ()

  // CHECK-LABEL: name: same_value_twice
  // CHECK:       body:
  // CHECK-NEXT:    bb.0:
  // CHECK-NEXT:      $x5 = PseudoLI 5
  // CHECK-NEXT:      $x10 = COPY $x5
  // CHECK-NEXT:      $x11 = COPY $x5
  // CHECK-NEXT:      PseudoRET implicit $x10, implicit $x11

  "riscv_cf.func"() <{sym_name = "already_precoloured", function_type = (!riscv.reg<x10>) -> (!riscv.reg, !riscv.reg)}> ({
  ^entry(%a : !riscv.reg<x10>):
    %c = "riscv.mv"(%a) : (!riscv.reg<x10>) -> !riscv.reg
    %d = "riscv.li"() <{value = 7 : i64}> : () -> !riscv.reg
    %r0 = "riscv.mv"(%c) : (!riscv.reg) -> !riscv.reg<x10>
    %r1 = "riscv.mv"(%d) : (!riscv.reg) -> !riscv.reg<x11>
    "riscv_cf.return"(%r0, %r1) : (!riscv.reg<x10>, !riscv.reg<x11>) -> ()
    
  // CHECK-LABEL: name: already_precoloured
  // CHECK:       body:
  // CHECK-NEXT:    bb.0:
  // CHECK-NEXT:      liveins: $x10
  // CHECK-NEXT:      $x5 = COPY $x10
  // CHECK-NEXT:      $x6 = PseudoLI 7
  // CHECK-NEXT:      $x10 = COPY $x5
  // CHECK-NEXT:      $x11 = COPY $x6
  // CHECK-NEXT:      PseudoRET implicit $x10, implicit $x11
  }) : () -> ()

}) : () -> ()

