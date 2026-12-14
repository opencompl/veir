// RUN: veir-opt %s -p='register-precolouring-riscv64,register-spilling-riscv64,register-allocation-riscv64{physical}' | veir2mir | filecheck %s
// RUN: veir-opt %s -p='register-precolouring-riscv64,register-spilling-riscv64,register-allocation-riscv64{physical}' | veir2mir | not grep ':gpr'

// `spilling_needed` from `Passes/RegisterAllocation/register_pipeline.mlir`, after precolouring,
// spilling and physical allocation. Each `riscv_regalloc.spill` / `reload` becomes the store / load
// that LLVM's own spiller emits, on a `spill-slot` frame object: stack slot `jk` is
// `%stack.k`, after any allocas. `llc` lays out the frame and turns `%stack.k` into an
// `sp`-relative offset. The second RUN line checks that no virtual register is defined.

"builtin.module"() ({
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
}) : () -> ()

// CHECK-LABEL: name: spilling_needed

// One 8-byte spill slot per stack slot j0..j8.
// CHECK:       stack:
// CHECK-NEXT:    - { id: 0, type: spill-slot, size: 8, alignment: 8 }
// CHECK-NEXT:    - { id: 1, type: spill-slot, size: 8, alignment: 8 }
// CHECK-NEXT:    - { id: 2, type: spill-slot, size: 8, alignment: 8 }
// CHECK-NEXT:    - { id: 3, type: spill-slot, size: 8, alignment: 8 }
// CHECK-NEXT:    - { id: 4, type: spill-slot, size: 8, alignment: 8 }
// CHECK-NEXT:    - { id: 5, type: spill-slot, size: 8, alignment: 8 }
// CHECK-NEXT:    - { id: 6, type: spill-slot, size: 8, alignment: 8 }
// CHECK-NEXT:    - { id: 7, type: spill-slot, size: 8, alignment: 8 }
// CHECK-NEXT:    - { id: 8, type: spill-slot, size: 8, alignment: 8 }
// CHECK-NEXT:  body:
// CHECK-NEXT:    bb.0:

// The first 26 values fit in registers; the last of them takes ra = x1.
// CHECK-NEXT:      $x5 = PseudoLI 1
// CHECK:           $x1 = PseudoLI 26

// Value 1 is spilled to slot j8, and value 27 takes its register.
// CHECK-NEXT:      SD $x5, %stack.8, 0 :: (store (s64) into %stack.8)
// CHECK-NEXT:      $x5 = PseudoLI 27
// CHECK-NEXT:      SD $x6, %stack.7, 0 :: (store (s64) into %stack.7)
// CHECK-NEXT:      $x6 = PseudoLI 28

// The first add spills values 8 and 9, then reloads values 1 and 2.
// CHECK:           $x31 = PseudoLI 33
// CHECK-NEXT:      SD $x11, %stack.1, 0 :: (store (s64) into %stack.1)
// CHECK-NEXT:      SD $x12, %stack.0, 0 :: (store (s64) into %stack.0)
// CHECK-NEXT:      $x12 = LD %stack.8, 0 :: (load (s64) from %stack.8)
// CHECK-NEXT:      $x11 = LD %stack.7, 0 :: (load (s64) from %stack.7)
// CHECK-NEXT:      $x12 = ADD $x12, $x11

// The last reload is from slot j0.
// CHECK:           $x11 = LD %stack.0, 0 :: (load (s64) from %stack.0)
// CHECK-NEXT:      $x12 = ADD $x12, $x11
// CHECK-NOT:       LD
// CHECK:           $x12 = ADD $x12, $x31
// CHECK-NEXT:      $x10 = COPY $x12
// CHECK-NEXT:      PseudoRET implicit $x10
