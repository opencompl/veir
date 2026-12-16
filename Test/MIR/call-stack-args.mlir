// RUN: veir2mir %s > %t.mir
// RUN: filecheck %s --input-file %t.mir
// RUN: %if llc %{ llc %t.mir -verify-machineinstrs -o - | filecheck %s --check-prefix=ASM %}

// Calls with more than eight arguments. The standard calling convention passes
// the first eight in a0-a7 (x10-x17) and the rest in 8-byte slots at offsets
// 0, 8, ... from `sp` at the call, which `ADJCALLSTACKDOWN` reserves. LLVM's
// selector emits the same sequence. An indirect target does not take a slot.

"builtin.module"() ({
  "riscv_cf.func"() <{sym_name = "caller", function_type = (!riscv.reg, !riscv.reg, !riscv.reg) -> !riscv.reg}> ({
  ^entry(%target: !riscv.reg, %x: !riscv.reg, %y: !riscv.reg):
    %r = "riscv_cf.call"(%x, %x, %x, %x, %x, %x, %x, %x, %x, %y) <{callee = @ten}> : (!riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg) -> !riscv.reg
    %s = "riscv_cf.call"(%target, %r, %x, %x, %x, %x, %x, %x, %x, %y) : (!riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg) -> !riscv.reg
    "riscv_cf.return"(%s) : (!riscv.reg) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK-LABEL:  name: caller
// CHECK:        frameInfo:
// CHECK-NEXT:     adjustsStack: true
// CHECK-NEXT:     hasCalls: true

// The direct call: two stack arguments, the ninth (%x) at offset 0 and the
// tenth (%y) at offset 8, stored before a0-a7 are set.
// CHECK:        [[X:%[a-z0-9_]+]]:gpr = COPY $x11
// CHECK-NEXT:   [[Y:%[a-z0-9_]+]]:gpr = COPY $x12
// CHECK:        ADJCALLSTACKDOWN 16, 0, implicit-def dead $x2, implicit $x2
// CHECK-NEXT:   SD [[X]], $x2, 0 :: (store (s64) into stack)
// CHECK-NEXT:   SD [[Y]], $x2, 8 :: (store (s64) into stack + 8)
// CHECK-NEXT:   $x10 = COPY [[X]]
// CHECK:        $x17 = COPY [[X]]
// CHECK-NEXT:   PseudoCALL target-flags(riscv-call) @ten, csr_ilp32d_lp64d, implicit-def dead $x1, implicit $x10, implicit $x11, implicit $x12, implicit $x13, implicit $x14, implicit $x15, implicit $x16, implicit $x17, implicit-def $x2, implicit-def $x10
// CHECK-NEXT:   ADJCALLSTACKUP 16, 0, implicit-def dead $x2, implicit $x2

// The indirect call: nine arguments after the target, so one stack argument.
// CHECK:        {{%t[0-9]+}}:gprjalrnonx7 = COPY
// CHECK-NEXT:   ADJCALLSTACKDOWN 8, 0, implicit-def dead $x2, implicit $x2
// CHECK-NEXT:   SD [[Y]], $x2, 0 :: (store (s64) into stack)
// CHECK-NEXT:   $x10 = COPY
// CHECK:        $x17 = COPY [[X]]
// CHECK-NEXT:   PseudoCALLIndirect {{%t[0-9]+}}, csr_ilp32d_lp64d, implicit-def dead $x1, implicit $x10, implicit $x11, implicit $x12, implicit $x13, implicit $x14, implicit $x15, implicit $x16, implicit $x17, implicit-def $x2, implicit-def $x10
// CHECK-NEXT:   ADJCALLSTACKUP 8, 0, implicit-def dead $x2, implicit $x2

// llc reserves the outgoing argument area in the prologue, so the stores land
// at the bottom of the frame, sp+0 and sp+8.
// ASM-LABEL:    caller:
// ASM:          sd {{[a-z0-9]+}}, 0(sp)
// ASM:          sd {{[a-z0-9]+}}, 8(sp)
// ASM:          call ten
// ASM:          sd {{[a-z0-9]+}}, 0(sp)
// ASM:          jalr
