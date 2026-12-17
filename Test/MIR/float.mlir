// RUN: veir2mir %s > %t.mir
// RUN: filecheck %s --input-file %t.mir
// RUN: %if llc %{ llc %t.mir -o - | filecheck %s --check-prefix=ASM %}

"builtin.module"() ({
  "riscv_cf.func"() <{sym_name = "nonneg", function_type = (!riscv.reg) -> (!riscv.reg, !riscv.reg)}> ({
  ^entry(%x: !riscv.reg):
    %bits = "riscv.li"() <{value = 0 : i64}> : () -> !riscv.reg
    %zero = "riscv.fmvdx"(%bits) : (!riscv.reg) -> !riscv.freg
    %d = "riscv.fcvtdl"(%x) : (!riscv.reg) -> !riscv.freg
    %lt = "riscv.fltd"(%d, %zero) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    %ge = "riscv.fled"(%zero, %d) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    "riscv_cf.return"(%lt, %ge) : (!riscv.reg, !riscv.reg) -> ()
  }) : () -> ()
  "riscv_cf.func"() <{sym_name = "nonneg_single", function_type = (!riscv.reg) -> (!riscv.reg, !riscv.reg)}> ({
  ^entry(%x: !riscv.reg):
    %bits = "riscv.li"() <{value = 0 : i64}> : () -> !riscv.reg
    %zero = "riscv.fmvwx"(%bits) : (!riscv.reg) -> !riscv.freg
    %s = "riscv.fcvtsl"(%x) : (!riscv.reg) -> !riscv.freg
    %lt = "riscv.flts"(%s, %zero) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    %ge = "riscv.fles"(%zero, %s) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    "riscv_cf.return"(%lt, %ge) : (!riscv.reg, !riscv.reg) -> ()
  }) : () -> ()
  "riscv_cf.func"() <{sym_name = "eq", function_type = (!riscv.reg) -> (!riscv.reg, !riscv.reg)}> ({
  ^entry(%x: !riscv.reg):
    %d = "riscv.fcvtdl"(%x) : (!riscv.reg) -> !riscv.freg
    %s = "riscv.fcvtsl"(%x) : (!riscv.reg) -> !riscv.freg
    %eq = "riscv.feqd"(%d, %d) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    %eq_s = "riscv.feqs"(%s, %s) : (!riscv.freg, !riscv.freg) -> !riscv.reg
    "riscv_cf.return"(%eq, %eq_s) : (!riscv.reg, !riscv.reg) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: [[BITS:%v[0-9]+]]:gpr = PseudoLI 0
// CHECK: [[ZERO:%v[0-9]+]]:fpr64 = FMV_D_X [[BITS]]
// CHECK: [[D:%v[0-9]+]]:fpr64 = nofpexcept FCVT_D_L %arg{{[0-9_]+}}, 0
// CHECK: {{%v[0-9]+}}:gpr = nofpexcept FLT_D [[D]], [[ZERO]]
// CHECK: {{%v[0-9]+}}:gpr = nofpexcept FLE_D [[ZERO]], [[D]]
// CHECK: [[BITS_S:%v[0-9]+]]:gpr = PseudoLI 0
// CHECK: [[ZERO_S:%v[0-9]+]]:fpr32 = FMV_W_X [[BITS_S]]
// CHECK: [[S:%v[0-9]+]]:fpr32 = nofpexcept FCVT_S_L %arg{{[0-9_]+}}, 0
// CHECK: {{%v[0-9]+}}:gpr = nofpexcept FLT_S [[S]], [[ZERO_S]]
// CHECK: {{%v[0-9]+}}:gpr = nofpexcept FLE_S [[ZERO_S]], [[S]]
// CHECK: {{%v[0-9]+}}:gpr = nofpexcept FEQ_D [[EQ:%v[0-9]+]], [[EQ]]
// CHECK: {{%v[0-9]+}}:gpr = nofpexcept FEQ_S [[EQ_S:%v[0-9]+]], [[EQ_S]]

// ASM: fmv.d.x [[ZERO:f[a-z0-9]+]], {{a[0-9]}}
// ASM: fcvt.d.l [[D:f[a-z0-9]+]], a0, rne
// ASM: flt.d {{a[0-9]}}, [[D]], [[ZERO]]
// ASM: fle.d {{a[0-9]}}, [[ZERO]], [[D]]
// ASM: fmv.w.x [[ZERO_S:f[a-z0-9]+]], {{a[0-9]}}
// ASM: fcvt.s.l [[S:f[a-z0-9]+]], a0, rne
// ASM: flt.s {{a[0-9]}}, [[S]], [[ZERO_S]]
// ASM: fle.s {{a[0-9]}}, [[ZERO_S]], [[S]]
// ASM: feq.d {{a[0-9]}}, [[EQ:f[a-z0-9]+]], [[EQ]]
// ASM: feq.s {{a[0-9]}}, [[EQ_S:f[a-z0-9]+]], [[EQ_S]]
