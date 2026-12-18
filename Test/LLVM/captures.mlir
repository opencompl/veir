// RUN: VEIR_ROUNDTRIP
// RUN: %if mlir-min-24 %{ MLIR_ROUNDTRIP %}
//
// `#llvm.captures` is what `arg_attrs` carry in place of LLVM's `captures(...)`
// parameter attribute, from MLIR 24 on; older MLIR imports only `captures(none)`,
// as the unit attribute `llvm.nocapture`. Hence the gated MLIR round trip.

"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<ptr (ptr)>, linkage = #llvm.linkage<external>,
    sym_name = "decl_none", arg_attrs = [{llvm.captures = #llvm.captures<none>}]}> ({}) : () -> ()
  "llvm.func"() <{function_type = !llvm.func<ptr (ptr)>, linkage = #llvm.linkage<external>, 
    sym_name = "decl_address", arg_attrs = [{llvm.captures = #llvm.captures<address>}]}> ({}) : () -> ()
  "llvm.func"() <{function_type = !llvm.func<ptr (ptr)>, linkage = #llvm.linkage<external>, 
    sym_name = "decl_addr_null_prov", arg_attrs = [{llvm.captures = #llvm.captures<address_is_null, read_provenance>}]}> ({}) : () -> ()
  "llvm.func"() <{function_type = !llvm.func<ptr (ptr)>, linkage = #llvm.linkage<external>, 
    sym_name = "decl_ret_addr_prov", arg_attrs = [{llvm.captures = #llvm.captures<ret: address, provenance>}]}> ({}) : () -> ()
  "llvm.func"() <{function_type = !llvm.func<ptr (ptr)>, linkage = #llvm.linkage<external>, 
    sym_name = "decl_add_null_addr", arg_attrs = [{llvm.captures = #llvm.captures<address_is_null, ret: address>}]}> ({}) : () -> ()
  // On a definition's argument, next to other attributes, and on a call site.
  "llvm.func"() <{function_type = !llvm.func<void (ptr)>, linkage = #llvm.linkage<external>, sym_name = "caller", arg_attrs = [{llvm.captures = #llvm.captures<none>, llvm.noundef, llvm.readonly}]}> ({
  ^bb0(%p: !llvm.ptr):
    "llvm.call"(%p) <{callee = @callee, arg_attrs = [{llvm.captures = #llvm.captures<none>}], op_bundle_sizes = array<i32>, operandSegmentSizes = array<i32: 1, 0>}> : (!llvm.ptr) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  "llvm.func"() <{function_type = !llvm.func<void (ptr)>, linkage = #llvm.linkage<external>, sym_name = "callee"}> ({
  }) : () -> ()
}) : () -> ()

// CHECK: "arg_attrs" = [{"llvm.captures" = #llvm.captures<none>}]
// CHECK: "arg_attrs" = [{"llvm.captures" = #llvm.captures<address>}]
// CHECK: "arg_attrs" = [{"llvm.captures" = #llvm.captures<address_is_null, read_provenance>}]
// CHECK: "arg_attrs" = [{"llvm.captures" = #llvm.captures<ret: address, provenance>}]
// CHECK: "arg_attrs" = [{"llvm.captures" = #llvm.captures<address_is_null, ret: address>}]
// CHECK: "arg_attrs" = [{"llvm.captures" = #llvm.captures<none>, llvm.noundef, llvm.readonly}]
// CHECK: "arg_attrs" = [{"llvm.captures" = #llvm.captures<none>}]
