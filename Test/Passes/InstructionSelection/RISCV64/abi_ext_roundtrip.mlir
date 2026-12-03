// RUN: veir-opt %s --print-op-generic -p=llvm-to-gmir,call-lowering-riscv64 | filecheck %s --check-prefix=ABI
// RUN: veir-opt %s --print-op-generic -p=riscv | filecheck %s

// Incoming extension guarantees belong on the truncations, so the artifact
// combiner can eliminate matching extensions at outgoing boundaries.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "bool_identity", function_type = !llvm.func<i1 (i1)>, arg_attrs = [{llvm.zeroext}], res_attrs = [{llvm.zeroext}]}> ({
  ^bb0(%x: i1):
    "llvm.return"(%x) : (i1) -> ()
  }) : () -> ()
  // ABI-LABEL: "sym_name" = "bool_identity"
  // ABI: "gmir.g_trunc"(%{{.*}}) <{"overflowFlags" = 2 : i32}> : (i64) -> i1
  // CHECK-LABEL: "sym_name" = "bool_identity"
  // CHECK-NEXT: ^{{.*}}(%[[B:.*]] : !riscv.reg):
  // CHECK-NEXT: "riscv_cf.return"(%[[B]])

  // Also read formal argument attributes from the discardable dictionary.
  "llvm.func"() <{sym_name = "signed_identity", function_type = !llvm.func<i8 (i8)>}> ({
  ^bb0(%x: i8):
    "llvm.return"(%x) : (i8) -> ()
  }) {arg_attrs = [{llvm.signext}], res_attrs = [{llvm.signext}]} : () -> ()
  // ABI-LABEL: "sym_name" = "signed_identity"
  // ABI: "gmir.g_trunc"(%{{.*}}) <{"overflowFlags" = 1 : i32}> : (i64) -> i8
  // CHECK-LABEL: "sym_name" = "signed_identity"
  // CHECK-NEXT: ^{{.*}}(%[[S:.*]] : !riscv.reg):
  // CHECK-NEXT: "riscv_cf.return"(%[[S]])

  // Both argument and result attributes fall back to the declaration.
  "llvm.func"() <{sym_name = "direct_bool", function_type = !llvm.func<i1 (i1)>, arg_attrs = [{llvm.zeroext}], res_attrs = [{llvm.zeroext}]}> ({
  ^bb0(%x: i1):
    %r = "llvm.call"(%x) <{callee = @bool_source}> : (i1) -> i1
    "llvm.return"(%r) : (i1) -> ()
  }) : () -> ()
  // ABI-LABEL: "sym_name" = "direct_bool"
  // ABI: %[[DC:.*]] = "riscv_cf.call"(%{{.*}}) <{"callee" = @bool_source}>
  // ABI-NEXT: %[[DW:.*]] = "builtin.unrealized_conversion_cast"(%[[DC]]) : (!riscv.reg) -> i64
  // ABI-NEXT: "gmir.g_trunc"(%[[DW]]) <{"overflowFlags" = 2 : i32}> : (i64) -> i1
  // CHECK-LABEL: "sym_name" = "direct_bool"
  // CHECK-NEXT: ^{{.*}}(%[[D:.*]] : !riscv.reg):
  // CHECK-NEXT: %[[DR:.*]] = "riscv_cf.call"(%[[D]]) <{"callee" = @bool_source}>
  // CHECK-NEXT: "riscv_cf.return"(%[[DR]])

  "llvm.func"() <{sym_name = "callsite_bool", function_type = !llvm.func<i1 ()>, res_attrs = [{llvm.zeroext}]}> ({
    %r = "llvm.call"() <{callee = @plain_source, res_attrs = [{llvm.zeroext}]}> : () -> i1
    "llvm.return"(%r) : (i1) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "callsite_bool"
  // CHECK: %[[CR:.*]] = "riscv_cf.call"() <{"callee" = @plain_source}>
  // CHECK-NEXT: "riscv_cf.return"(%[[CR]])

  // The target pointer is not part of the call's argument attribute array.
  "llvm.func"() <{sym_name = "indirect_bool", function_type = !llvm.func<i1 (ptr, i1)>, arg_attrs = [{}, {llvm.zeroext}], res_attrs = [{llvm.zeroext}]}> ({
  ^bb0(%fp: !llvm.ptr, %x: i1):
    %r = "llvm.call"(%fp, %x) <{arg_attrs = [{llvm.zeroext}], res_attrs = [{llvm.zeroext}]}> : (!llvm.ptr, i1) -> i1
    "llvm.return"(%r) : (i1) -> ()
  }) : () -> ()
  // ABI-LABEL: "sym_name" = "indirect_bool"
  // ABI: %[[IC:.*]] = "riscv_cf.call"(%{{.*}}, %{{.*}})
  // ABI-NEXT: %[[IW:.*]] = "builtin.unrealized_conversion_cast"(%[[IC]]) : (!riscv.reg) -> i64
  // ABI-NEXT: "gmir.g_trunc"(%[[IW]]) <{"overflowFlags" = 2 : i32}> : (i64) -> i1
  // CHECK-LABEL: "sym_name" = "indirect_bool"
  // CHECK-NEXT: ^{{.*}}(%[[FP:.*]] : !riscv.reg, %[[I:.*]] : !riscv.reg):
  // CHECK-NEXT: %[[IR:.*]] = "riscv_cf.call"(%[[FP]], %[[I]])
  // CHECK-NEXT: "riscv_cf.return"(%[[IR]])

  "llvm.func"() <{sym_name = "direct_signed", function_type = !llvm.func<i8 ()>, res_attrs = [{llvm.signext}]}> ({
    %r = "llvm.call"() <{callee = @signed_source}> : () -> i8
    "llvm.return"(%r) : (i8) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "direct_signed"
  // CHECK: %[[SR:.*]] = "riscv_cf.call"() <{"callee" = @signed_source}>
  // CHECK-NEXT: "riscv_cf.return"(%[[SR]])

  // With no incoming extension guarantee, the outgoing mask is required.
  "llvm.func"() <{sym_name = "plain_bool", function_type = !llvm.func<i1 (i1)>, res_attrs = [{llvm.zeroext}]}> ({
  ^bb0(%x: i1):
    "llvm.return"(%x) : (i1) -> ()
  }) : () -> ()
  // ABI-LABEL: "sym_name" = "plain_bool"
  // ABI: "gmir.g_trunc"(%{{.*}}) : (i64) -> i1
  // CHECK-LABEL: "sym_name" = "plain_bool"
  // CHECK: %[[PM:.*]] = "riscv.andi"(%{{.*}}) <{"value" = 1 : i64}>
  // CHECK-NEXT: "riscv_cf.return"(%[[PM]])

  "llvm.func"() <{sym_name = "plain_call", function_type = !llvm.func<i1 ()>, res_attrs = [{llvm.zeroext}]}> ({
    %r = "llvm.call"() <{callee = @plain_source}> : () -> i1
    "llvm.return"(%r) : (i1) -> ()
  }) : () -> ()
  // CHECK-LABEL: "sym_name" = "plain_call"
  // CHECK: %[[PC:.*]] = "riscv_cf.call"() <{"callee" = @plain_source}>
  // CHECK-NEXT: %[[PCM:.*]] = "riscv.andi"(%[[PC]]) <{"value" = 1 : i64}>
  // CHECK-NEXT: "riscv_cf.return"(%[[PCM]])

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
  "llvm.func"() <{sym_name = "plain_source", function_type = !llvm.func<i1 ()>}> ({}) : () -> ()
  "llvm.func"() <{sym_name = "signed_source", function_type = !llvm.func<i8 ()>, res_attrs = [{llvm.signext}]}> ({}) : () -> ()
}) : () -> ()
