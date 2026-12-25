// RUN: veir-opt %s --print-op-generic -p=riscv | filecheck %s
// RUN: veir-opt %s -p=riscv > %t && veir2mir %t | filecheck %s --check-prefix=MIR

"builtin.module"() ({
  "llvm.func"() <{sym_name = "ret_i48", function_type = !llvm.func<i48 ()>}> ({
    %c = "llvm.mlir.constant"() <{value = 1 : i48}> : () -> i48
    "llvm.return"(%c) : (i48) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "ret_i48"
  // CHECK: %[[R:.*]] = "riscv.li"() <{"value" = 1 : i64}>
  // CHECK-NEXT: "riscv_cf.return"(%[[R]])
  // MIR-LABEL: name: ret_i48
  // MIR: %[[R:.*]]:gpr = PseudoLI 1
  // MIR-NEXT: $x10 = COPY %[[R]]
  // MIR-NEXT: PseudoRET implicit $x10

  "llvm.func"() <{sym_name = "any_i17", function_type = !llvm.func<i17 (i17)>}> ({
  ^bb0(%x: i17):
    "llvm.return"(%x) : (i17) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "any_i17"
  // CHECK-NEXT: ^{{.*}}(%[[X:.*]] : !riscv.reg):
  // CHECK-NEXT: "riscv_cf.return"(%[[X]])

  "llvm.func"() <{sym_name = "sext_i48", function_type = !llvm.func<i48 (i48)>, res_attrs = [{llvm.signext}]}> ({
  ^bb0(%x: i48):
    "llvm.return"(%x) : (i48) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "sext_i48"
  // CHECK-NEXT: ^{{.*}}(%[[X:.*]] : !riscv.reg):
  // CHECK-NEXT: %[[L:.*]] = "riscv.slli"(%[[X]]) <{"value" = 16 : i64}>
  // CHECK-NEXT: %[[R:.*]] = "riscv.srai"(%[[L]]) <{"value" = 16 : i64}>
  // CHECK-NEXT: "riscv_cf.return"(%[[R]])

  "llvm.func"() <{sym_name = "zext_i48", function_type = !llvm.func<i48 (i48)>, res_attrs = [{llvm.zeroext}]}> ({
  ^bb0(%x: i48):
    "llvm.return"(%x) : (i48) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "zext_i48"
  // CHECK-NEXT: ^{{.*}}(%[[X:.*]] : !riscv.reg):
  // CHECK-NEXT: %[[M:.*]] = "riscv.li"() <{"value" = 281474976710655 : i64}>
  // CHECK-NEXT: %[[R:.*]] = "riscv.and"(%[[X]], %[[M]])
  // CHECK-NEXT: "riscv_cf.return"(%[[R]])

  "llvm.func"() <{sym_name = "widen_i48", function_type = !llvm.func<i64 (i48)>}> ({
  ^bb0(%x: i48):
    %w = "llvm.zext"(%x) : (i48) -> i64
    "llvm.return"(%w) : (i64) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "widen_i48"
  // CHECK-NEXT: ^{{.*}}(%[[X:.*]] : !riscv.reg):
  // CHECK-NEXT: %[[M:.*]] = "riscv.li"() <{"value" = 281474976710655 : i64}>
  // CHECK-NEXT: %[[R:.*]] = "riscv.and"(%[[X]], %[[M]])
  // CHECK-NEXT: "riscv_cf.return"(%[[R]])

  "llvm.func"() <{sym_name = "call_i48", function_type = !llvm.func<i64 (i48)>}> ({
  ^bb0(%x: i48):
    %r = "llvm.call"(%x) <{callee = @zext_i48, res_attrs = [{llvm.zeroext}]}> : (i48) -> i48
    %w = "llvm.zext"(%r) : (i48) -> i64
    "llvm.return"(%w) : (i64) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "call_i48"
  // CHECK-NEXT: ^{{.*}}(%[[X:.*]] : !riscv.reg):
  // CHECK-NEXT: %[[R:.*]] = "riscv_cf.call"(%[[X]]) <{"callee" = @zext_i48}>
  // CHECK-NEXT: "riscv_cf.return"(%[[R]])
  // MIR-LABEL: name: call_i48
  // MIR: PseudoCALL target-flags(riscv-call) @zext_i48
}) : () -> ()
