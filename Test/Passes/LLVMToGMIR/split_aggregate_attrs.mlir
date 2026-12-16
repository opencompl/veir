// RUN: veir-opt %s --print-op-generic -p=llvm-to-gmir | filecheck %s --check-prefix=SPLIT
// RUN: veir-opt %s --print-op-generic -p=llvm-to-gmir,call-lowering-riscv64 | filecheck %s --check-prefix=ABI

// Discardable argument attributes must follow the split arguments on declarations,
// definitions, and direct and indirect calls. The callee pointer of an indirect
// call has no entry in arg_attrs. Result and unrelated attributes stay unchanged.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "callee", function_type = !llvm.func<void (!llvm.array<2 x i64>, i32)>}> ({
  }) {arg_attrs = [{llvm.noundef}, {llvm.zeroext}]} : () -> ()
  // SPLIT-LABEL: "function_type" = !llvm.func<void (i64, i64, i32)>, "sym_name" = "callee"
  // SPLIT-SAME: }) {"arg_attrs" = [{llvm.noundef}, {llvm.noundef}, {llvm.zeroext}]}

  "llvm.func"() <{sym_name = "plain", function_type = !llvm.func<void (!llvm.array<2 x i64>, i32)>}> ({}) : () -> ()
  // SPLIT-LABEL: "function_type" = !llvm.func<void (i64, i64, i32)>, "sym_name" = "plain"

  "llvm.func"() <{sym_name = "forward", function_type = !llvm.func<void (ptr, !llvm.array<2 x i64>, i32)>}> ({
  ^bb0(%f: !llvm.ptr, %s: !llvm.array<2 x i64>, %x: i32):
    // No call-site attributes: extension falls back to the declaration.
    "llvm.call"(%s, %x) <{callee = @callee, operandSegmentSizes = array<i32: 2, 0>, op_bundle_sizes = array<i32>}> : (!llvm.array<2 x i64>, i32) -> ()
    // No declaration attributes: extension must come from the call site.
    "llvm.call"(%s, %x) <{callee = @plain, operandSegmentSizes = array<i32: 2, 0>, op_bundle_sizes = array<i32>}> {arg_attrs = [{llvm.noundef}, {llvm.zeroext}], res_attrs = [], test.keep} : (!llvm.array<2 x i64>, i32) -> ()
    "llvm.call"(%f, %s, %x) <{operandSegmentSizes = array<i32: 3, 0>, op_bundle_sizes = array<i32>}> {arg_attrs = [{llvm.noundef}, {llvm.zeroext}]} : (!llvm.ptr, !llvm.array<2 x i64>, i32) -> ()
    "llvm.return"() : () -> ()
  }) {arg_attrs = [{}, {llvm.noundef}, {llvm.zeroext}], res_attrs = [], test.keep} : () -> ()

  // SPLIT-LABEL: "function_type" = !llvm.func<void (!llvm.ptr, i64, i64, i32)>, "sym_name" = "forward"
  // SPLIT: ^{{.*}}(%[[F:.*]] : !llvm.ptr, %[[A:.*]] : i64, %[[B:.*]] : i64, %[[X:.*]] : i32):
  // SPLIT-NEXT: "llvm.call"(%[[A]], %[[B]], %[[X]]) <{"callee" = @callee, {{.*}}"operandSegmentSizes" = array<i32: 3, 0>}>
  // SPLIT-NEXT: "llvm.call"(%[[A]], %[[B]], %[[X]]) <{"callee" = @plain, {{.*}}"operandSegmentSizes" = array<i32: 3, 0>}> {"arg_attrs" = [{llvm.noundef}, {llvm.noundef}, {llvm.zeroext}], "res_attrs" = [], test.keep}
  // SPLIT-NEXT: "llvm.call"(%[[F]], %[[A]], %[[B]], %[[X]]) <{{.*}}"operandSegmentSizes" = array<i32: 4, 0>}> {"arg_attrs" = [{llvm.noundef}, {llvm.noundef}, {llvm.zeroext}]}
  // SPLIT-NEXT: "llvm.return"()
  // SPLIT-NEXT: }) {"arg_attrs" = [{}, {llvm.noundef}, {llvm.noundef}, {llvm.zeroext}], "res_attrs" = [], test.keep}

  // All three outgoing i32 arguments must be zero-extended, not the default
  // sign extension that would result from leaving zeroext at its old index.
  // ABI-LABEL: "sym_name" = "forward"
  // ABI: "gmir.g_zext"(%{{.*}}) : (i32) -> i64
  // ABI: "riscv_cf.call"({{.*}}) <{"callee" = @callee}>
  // ABI: "gmir.g_zext"(%{{.*}}) : (i32) -> i64
  // ABI: "riscv_cf.call"({{.*}}) <{"callee" = @plain}>
  // ABI: "gmir.g_zext"(%{{.*}}) : (i32) -> i64
  // ABI: "riscv_cf.call"({{.*}}) : (!riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg) -> ()
}) : () -> ()
