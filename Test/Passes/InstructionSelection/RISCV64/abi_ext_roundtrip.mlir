// RUN: veir-opt %s --print-op-generic -p=riscv | filecheck %s

// Losing incoming extension guarantees leaves redundant normalization at
// outgoing boundaries. Reusing a register with the wrong guarantee miscompiles
// signed i1 true (-1) versus zero-extended true (1).
"builtin.module"() ({
  // Read formal argument attributes from the discardable dictionary too.
  "llvm.func"() <{sym_name = "signed_identity", function_type = !llvm.func<i8 (i8)>}> ({
  ^bb0(%x: i8):
    "llvm.return"(%x) : (i8) -> ()
  }) {arg_attrs = [{llvm.signext}], res_attrs = [{llvm.signext}]} : () -> ()
  // CHECK-LABEL: "sym_name" = "signed_identity"
  // CHECK-NEXT: ^{{.*}}(%[[S:.*]] : !riscv.reg):
  // CHECK-NEXT: "riscv_cf.return"(%[[S]])

  // Both argument and result attributes fall back to the declaration.
  "llvm.func"() <{sym_name = "direct_bool", function_type = !llvm.func<i1 (i1)>, arg_attrs = [{llvm.zeroext}], res_attrs = [{llvm.zeroext}]}> ({
  ^bb0(%x: i1):
    %r = "llvm.call"(%x) <{callee = @bool_source}> : (i1) -> i1
    "llvm.return"(%r) : (i1) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "direct_bool"
  // CHECK-NEXT: ^{{.*}}(%[[D:.*]] : !riscv.reg):
  // CHECK-NEXT: %[[DR:.*]] = "riscv_cf.call"(%[[D]]) <{"callee" = @bool_source}>
  // CHECK-NEXT: "riscv_cf.return"(%[[DR]])

  // The target pointer is not part of the call's argument attribute array.
  "llvm.func"() <{sym_name = "indirect_bool", function_type = !llvm.func<i1 (ptr, i1)>, arg_attrs = [{}, {llvm.zeroext}], res_attrs = [{llvm.zeroext}]}> ({
  ^bb0(%fp: !llvm.ptr, %x: i1):
    %r = "llvm.call"(%fp, %x) <{arg_attrs = [{llvm.zeroext}], res_attrs = [{llvm.zeroext}]}> : (!llvm.ptr, i1) -> i1
    "llvm.return"(%r) : (i1) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "indirect_bool"
  // CHECK-NEXT: ^{{.*}}(%[[FP:.*]] : !riscv.reg, %[[I:.*]] : !riscv.reg):
  // CHECK-NEXT: %[[IR:.*]] = "riscv_cf.call"(%[[FP]], %[[I]])
  // CHECK-NEXT: "riscv_cf.return"(%[[IR]])

  // Opposite guarantees must not fold: signed i1 true is -1, zeroext true is 1.
  "llvm.func"() <{sym_name = "signed_to_bool", function_type = !llvm.func<i1 (i1)>, arg_attrs = [{llvm.signext}], res_attrs = [{llvm.zeroext}]}> ({
  ^bb0(%x: i1):
    "llvm.return"(%x) : (i1) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "signed_to_bool"
  // CHECK: %[[ZM:.*]] = "riscv.andi"(%{{.*}}) <{"value" = 1 : i64}>
  // CHECK-NEXT: "riscv_cf.return"(%[[ZM]])

  "llvm.func"() <{sym_name = "bool_to_signed", function_type = !llvm.func<i1 (i1)>, arg_attrs = [{llvm.zeroext}], res_attrs = [{llvm.signext}]}> ({
  ^bb0(%x: i1):
    "llvm.return"(%x) : (i1) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "bool_to_signed"
  // CHECK: %[[SM:.*]] = "riscv.srai"(%{{.*}}) <{"value" = 63 : i64}>
  // CHECK-NEXT: "riscv_cf.return"(%[[SM]])

  "llvm.func"() <{sym_name = "bool_source", function_type = !llvm.func<i1 (i1)>, arg_attrs = [{llvm.zeroext}], res_attrs = [{llvm.zeroext}]}> ({}) : () -> ()
}) : () -> ()
