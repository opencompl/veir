// RUN: veir-opt %s --split-input-file -p=llvm-to-gmir | filecheck %s

// Arrays of integers get one value per element, as in LLVM's IRTranslator. An
// array argument becomes one argument per element, in its place, and its
// attribute entry is repeated, so the arguments after it keep theirs.

// CHECK-LABEL: "arg_attrs" = [{}, {}, {}, {llvm.signext}], "function_type" = !llvm.func<i64 (i64, i64, i64, i32)>, "sym_name" = "callee"
// CHECK:         ^{{.*}}(%[[X:.*]] : i64, %{{.*}} : i64, %[[HI:.*]] : i64, %{{.*}} : i32):
// CHECK-NEXT:    "gmir.g_add"(%[[X]], %[[HI]])

// Elements follow the insertvalue positions; constants keep their sign; a
// loaded element is at its offset, with the alignment that offset allows.
// CHECK-LABEL: "sym_name" = "caller"
// CHECK:         ^{{.*}}(%[[P:.*]] : !llvm.ptr, %[[A:.*]] : i64, %[[B:.*]] : i64):
// CHECK:         "llvm.call"(%[[A]], %[[B]], %[[A]], %{{.*}}) <{"arg_attrs" = [{}, {}, {}, {llvm.signext}], {{.*}}"operandSegmentSizes" = array<i32: 4, 0>}>
// CHECK:         %[[C0:.*]] = "gmir.g_constant"() <{"value" = 3 : i64}>
// CHECK-NEXT:    %[[C1:.*]] = "gmir.g_constant"() <{"value" = -1 : i64}>
// CHECK-NEXT:    "llvm.call"(%[[A]], %[[C0]], %[[C1]], %{{.*}})
// CHECK-NEXT:    %[[L0:.*]] = "gmir.g_load"(%[[P]]) <{"alignment" = 16 : i64, "size" = 64 : i64}>
// CHECK-NEXT:    %[[P1:.*]] = "llvm.getelementptr"(%[[P]]) <{"elem_type" = i8, "noWrapFlags" = 7 : i32, "rawConstantIndices" = array<i32: 8>}>
// CHECK-NEXT:    %[[L1:.*]] = "gmir.g_load"(%[[P1]]) <{"alignment" = 8 : i64, "size" = 64 : i64}>
// CHECK-NEXT:    "llvm.call"(%[[A]], %[[L0]], %[[L1]], %{{.*}})
"builtin.module"() ({
  "llvm.func"() <{sym_name = "callee", function_type = !llvm.func<i64 (i64, !llvm.array<2 x i64>, i32)>, arg_attrs = [{}, {}, {llvm.signext}]}> ({
  ^bb0(%x: i64, %s: !llvm.array<2 x i64>, %w: i32):
    %hi = "llvm.extractvalue"(%s) <{position = array<i64: 1>}> : (!llvm.array<2 x i64>) -> i64
    %r = "llvm.add"(%x, %hi) <{overflowFlags = 0 : i32}> : (i64, i64) -> i64
    "llvm.return"(%r) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "caller", function_type = !llvm.func<void (ptr, i64, i64)>}> ({
  ^bb0(%p: !llvm.ptr, %a: i64, %b: i64):
    %w = "llvm.mlir.constant"() <{value = 7 : i32}> : () -> i32
    %u = "llvm.mlir.poison"() : () -> !llvm.array<2 x i64>
    %s0 = "llvm.insertvalue"(%u, %a) <{position = array<i64: 1>}> : (!llvm.array<2 x i64>, i64) -> !llvm.array<2 x i64>
    %s1 = "llvm.insertvalue"(%s0, %b) <{position = array<i64: 0>}> : (!llvm.array<2 x i64>, i64) -> !llvm.array<2 x i64>
    %r0 = "llvm.call"(%a, %s1, %w) <{callee = @callee, operandSegmentSizes = array<i32: 3, 0>, op_bundle_sizes = array<i32>, arg_attrs = [{}, {}, {llvm.signext}]}> : (i64, !llvm.array<2 x i64>, i32) -> i64
    %c = "llvm.mlir.constant"() <{value = dense<[3, -1]> : tensor<2xi64>}> : () -> !llvm.array<2 x i64>
    %r1 = "llvm.call"(%a, %c, %w) <{callee = @callee, operandSegmentSizes = array<i32: 3, 0>, op_bundle_sizes = array<i32>}> : (i64, !llvm.array<2 x i64>, i32) -> i64
    %l = "llvm.load"(%p) <{alignment = 16 : i64}> : (!llvm.ptr) -> !llvm.array<2 x i64>
    %r2 = "llvm.call"(%a, %l, %w) <{callee = @callee, operandSegmentSizes = array<i32: 3, 0>, op_bundle_sizes = array<i32>}> : (i64, !llvm.array<2 x i64>, i32) -> i64
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// -----

// Dense splats must not disable aggregate splitting for the module. Each scalar
// keeps the splat's bits, including negative, unsigned, and raw hex spellings.

// CHECK-LABEL: "function_type" = !llvm.func<void (i64, i64)>, "sym_name" = "consume_splat"
// CHECK-LABEL: "sym_name" = "dense_splats"
// CHECK:         %[[Z0:.*]] = "gmir.g_constant"() <{"value" = 0 : i64}>
// CHECK-NEXT:    %[[Z1:.*]] = "gmir.g_constant"() <{"value" = 0 : i64}>
// CHECK-NEXT:    "llvm.call"(%[[Z0]], %[[Z1]])
// CHECK-NEXT:    %[[N0:.*]] = "gmir.g_constant"() <{"value" = -7 : i64}>
// CHECK-NEXT:    %[[N1:.*]] = "gmir.g_constant"() <{"value" = -7 : i64}>
// CHECK-NEXT:    "llvm.call"(%[[N0]], %[[N1]])
// CHECK-NEXT:    %[[U0:.*]] = "gmir.g_constant"() <{"value" = -1 : i64}>
// CHECK-NEXT:    %[[U1:.*]] = "gmir.g_constant"() <{"value" = -1 : i64}>
// CHECK-NEXT:    "llvm.call"(%[[U0]], %[[U1]])
// CHECK-NEXT:    %[[H0:.*]] = "gmir.g_constant"() <{"value" = -1 : i64}>
// CHECK-NEXT:    %[[H1:.*]] = "gmir.g_constant"() <{"value" = -1 : i64}>
// CHECK-NEXT:    "llvm.call"(%[[H0]], %[[H1]])
// CHECK-NEXT:    "llvm.return"() : () -> ()
"builtin.module"() ({
  "llvm.func"() <{sym_name = "consume_splat", function_type = !llvm.func<void (!llvm.array<2 x i64>)>}> ({}) : () -> ()
  "llvm.func"() <{sym_name = "dense_splats", function_type = !llvm.func<void ()>}> ({
    %zero = "llvm.mlir.constant"() <{value = dense<0> : tensor<2xi64>}> : () -> !llvm.array<2 x i64>
    "llvm.call"(%zero) <{callee = @consume_splat, operandSegmentSizes = array<i32: 1, 0>, op_bundle_sizes = array<i32>}> : (!llvm.array<2 x i64>) -> ()
    %negative = "llvm.mlir.constant"() <{value = dense<-7> : vector<2xi64>}> : () -> !llvm.array<2 x i64>
    "llvm.call"(%negative) <{callee = @consume_splat, operandSegmentSizes = array<i32: 1, 0>, op_bundle_sizes = array<i32>}> : (!llvm.array<2 x i64>) -> ()
    %unsigned = "llvm.mlir.constant"() <{value = dense<18446744073709551615> : tensor<2xi64>}> : () -> !llvm.array<2 x i64>
    "llvm.call"(%unsigned) <{callee = @consume_splat, operandSegmentSizes = array<i32: 1, 0>, op_bundle_sizes = array<i32>}> : (!llvm.array<2 x i64>) -> ()
    %raw = "llvm.mlir.constant"() <{value = dense<"0xFFFFFFFFFFFFFFFF"> : tensor<2xi64>}> : () -> !llvm.array<2 x i64>
    "llvm.call"(%raw) <{callee = @consume_splat, operandSegmentSizes = array<i32: 1, 0>, op_bundle_sizes = array<i32>}> : (!llvm.array<2 x i64>) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// -----

// A one-element array still changes type even though the argument count stays
// the same. Split definitions, declarations, extracts, and calls consistently.

// CHECK-LABEL: "arg_attrs" = [{}, {llvm.signext}], "function_type" = !llvm.func<i64 (i64, i32)>, "sym_name" = "single_element"
// CHECK:         ^{{.*}}(%[[X:.*]] : i64, %[[W:.*]] : i32):
// CHECK-NEXT:    %[[R:.*]] = "llvm.call"(%[[X]], %[[W]]) <{"arg_attrs" = [{}, {llvm.signext}], {{.*}}"operandSegmentSizes" = array<i32: 2, 0>}>
// CHECK-NEXT:    %[[SUM:.*]] = "gmir.g_add"(%[[X]], %[[R]])
// CHECK-NEXT:    "llvm.return"(%[[SUM]]) : (i64) -> ()
// CHECK-LABEL: "arg_attrs" = [{}, {llvm.signext}], "function_type" = !llvm.func<i64 (i64, i32)>, "sym_name" = "single_decl"
"builtin.module"() ({
  "llvm.func"() <{sym_name = "single_element", function_type = !llvm.func<i64 (!llvm.array<1 x i64>, i32)>, arg_attrs = [{}, {llvm.signext}]}> ({
  ^bb0(%s: !llvm.array<1 x i64>, %w: i32):
    %x = "llvm.extractvalue"(%s) <{position = array<i64: 0>}> : (!llvm.array<1 x i64>) -> i64
    %r = "llvm.call"(%s, %w) <{callee = @single_decl, operandSegmentSizes = array<i32: 2, 0>, op_bundle_sizes = array<i32>, arg_attrs = [{}, {llvm.signext}]}> : (!llvm.array<1 x i64>, i32) -> i64
    %sum = "llvm.add"(%x, %r) <{overflowFlags = 0 : i32}> : (i64, i64) -> i64
    "llvm.return"(%sum) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "single_decl", function_type = !llvm.func<i64 (!llvm.array<1 x i64>, i32)>, arg_attrs = [{}, {llvm.signext}]}> ({}) : () -> ()
}) : () -> ()

// -----

// Empty arrays disappear from signatures and calls. Shrink the first operand
// segment, preserving indirect targets, operand bundles, and scalar attributes.

// CHECK-LABEL: "arg_attrs" = [{}, {llvm.signext}], "function_type" = !llvm.func<void (!llvm.ptr, i32)>, "sym_name" = "empty_arguments"
// CHECK:         ^{{.*}}(%[[F:.*]] : !llvm.ptr, %[[X:.*]] : i32):
// CHECK-NEXT:    "llvm.call"(%[[X]]) <{"arg_attrs" = [{llvm.signext}], {{.*}}"operandSegmentSizes" = array<i32: 1, 0>}>
// CHECK-NEXT:    "llvm.call"(%[[F]], %[[X]]) <{"arg_attrs" = [{llvm.signext}], {{.*}}"operandSegmentSizes" = array<i32: 2, 0>}>
// CHECK-NEXT:    "llvm.call"(%[[X]], %[[X]]) <{"arg_attrs" = [{llvm.signext}], {{.*}}"op_bundle_sizes" = array<i32: 1>, "op_bundle_tags" = ["deopt"], "operandSegmentSizes" = array<i32: 1, 1>}>
// CHECK-NEXT:    "llvm.call"() <{{.*}}"operandSegmentSizes" = array<i32: 0, 0>}>
// CHECK-NEXT:    "llvm.return"() : () -> ()
// CHECK-LABEL: "arg_attrs" = [{llvm.signext}], "function_type" = !llvm.func<void (i32)>, "sym_name" = "empty_decl"
// CHECK-LABEL: "function_type" = !llvm.func<void ()>, "sym_name" = "empty_only"
"builtin.module"() ({
  "llvm.func"() <{sym_name = "empty_arguments", function_type = !llvm.func<void (ptr, !llvm.array<0 x i64>, i32)>, arg_attrs = [{}, {}, {llvm.signext}]}> ({
  ^bb0(%f: !llvm.ptr, %s: !llvm.array<0 x i64>, %x: i32):
    "llvm.call"(%s, %x) <{callee = @empty_decl, operandSegmentSizes = array<i32: 2, 0>, op_bundle_sizes = array<i32>, arg_attrs = [{}, {llvm.signext}]}> : (!llvm.array<0 x i64>, i32) -> ()
    "llvm.call"(%f, %s, %x) <{operandSegmentSizes = array<i32: 3, 0>, op_bundle_sizes = array<i32>, arg_attrs = [{}, {llvm.signext}]}> : (!llvm.ptr, !llvm.array<0 x i64>, i32) -> ()
    "llvm.call"(%s, %x, %x) <{callee = @empty_decl, operandSegmentSizes = array<i32: 2, 1>, op_bundle_sizes = array<i32: 1>, op_bundle_tags = ["deopt"], arg_attrs = [{}, {llvm.signext}]}> : (!llvm.array<0 x i64>, i32, i32) -> ()
    "llvm.call"(%s) <{callee = @empty_only, operandSegmentSizes = array<i32: 1, 0>, op_bundle_sizes = array<i32>}> : (!llvm.array<0 x i64>) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "empty_decl", function_type = !llvm.func<void (!llvm.array<0 x i64>, i32)>, arg_attrs = [{}, {llvm.signext}]}> ({}) : () -> ()
  "llvm.func"() <{sym_name = "empty_only", function_type = !llvm.func<void (!llvm.array<0 x i64>)>}> ({}) : () -> ()
}) : () -> ()

// -----

// A function whose only argument is an empty array keeps its body, which now
// has no arguments at all.

// CHECK-LABEL: "function_type" = !llvm.func<i64 ()>, "sym_name" = "only_empty"
// CHECK:         ^{{.*}}():
// CHECK-NEXT:    "llvm.call"() <{{.*}}"operandSegmentSizes" = array<i32: 0, 0>}>
// CHECK-NEXT:    %[[C:.*]] = "gmir.g_constant"() <{"value" = 7 : i64}>
// CHECK-NEXT:    "llvm.return"(%[[C]]) : (i64) -> ()
// CHECK-LABEL: "function_type" = !llvm.func<void ()>, "sym_name" = "take_empty"
"builtin.module"() ({
  "llvm.func"() <{sym_name = "only_empty", function_type = !llvm.func<i64 (!llvm.array<0 x i64>)>}> ({
  ^bb0(%s: !llvm.array<0 x i64>):
    "llvm.call"(%s) <{callee = @take_empty, operandSegmentSizes = array<i32: 1, 0>, op_bundle_sizes = array<i32>}> : (!llvm.array<0 x i64>) -> ()
    %c = "llvm.mlir.constant"() <{value = 7 : i64}> : () -> i64
    "llvm.return"(%c) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "take_empty", function_type = !llvm.func<void (!llvm.array<0 x i64>)>}> ({}) : () -> ()
}) : () -> ()

// -----

// Replacing an extract updates the operands of later insertvalues. Resolve
// their elements from those operands, including through another insert chain.

// CHECK-LABEL: "sym_name" = "extract_insert_extract"
// CHECK:         ^{{.*}}(%[[X:.*]] : i64):
// CHECK-NEXT:    "llvm.return"(%[[X]]) : (i64) -> ()
"builtin.module"() ({
  "llvm.func"() <{sym_name = "extract_insert_extract", function_type = !llvm.func<i64 (i64)>}> ({
  ^bb0(%x: i64):
    %p = "llvm.mlir.poison"() : () -> !llvm.array<2 x i64>
    %a = "llvm.insertvalue"(%p, %x) <{position = array<i64: 0>}> : (!llvm.array<2 x i64>, i64) -> !llvm.array<2 x i64>
    %y = "llvm.extractvalue"(%a) <{position = array<i64: 0>}> : (!llvm.array<2 x i64>) -> i64
    %b = "llvm.insertvalue"(%p, %y) <{position = array<i64: 0>}> : (!llvm.array<2 x i64>, i64) -> !llvm.array<2 x i64>
    %z = "llvm.extractvalue"(%b) <{position = array<i64: 0>}> : (!llvm.array<2 x i64>) -> i64
    %c = "llvm.insertvalue"(%b, %z) <{position = array<i64: 1>}> : (!llvm.array<2 x i64>, i64) -> !llvm.array<2 x i64>
    %w = "llvm.extractvalue"(%c) <{position = array<i64: 1>}> : (!llvm.array<2 x i64>) -> i64
    "llvm.return"(%w) : (i64) -> ()
  }) : () -> ()
}) : () -> ()

// -----

// A rewritten call's result can be inserted into an array, then extracted or
// passed to another call. Both calls reuse the original load's scalar elements;
// a volatile aggregate load must not be materialized again for each use.

// CHECK-LABEL: "sym_name" = "split_call_result"
// CHECK:         ^{{.*}}(%[[P:.*]] : !llvm.ptr):
// CHECK-NEXT:    %[[L0:.*]] = "gmir.g_load"(%[[P]]) <{"alignment" = 8 : i64, "size" = 64 : i64, volatile_}>
// CHECK-NEXT:    %[[P1:.*]] = "llvm.getelementptr"(%[[P]])
// CHECK-NEXT:    %[[L1:.*]] = "gmir.g_load"(%[[P1]]) <{"alignment" = 8 : i64, "size" = 64 : i64, volatile_}>
// CHECK-NEXT:    %[[R0:.*]] = "llvm.call"(%[[L0]], %[[L1]])
// CHECK-NEXT:    %[[R1:.*]] = "llvm.call"(%[[R0]], %[[L1]])
// CHECK-NEXT:    %[[SUM:.*]] = "gmir.g_add"(%[[R0]], %[[R1]])
// CHECK-NEXT:    "llvm.return"(%[[SUM]]) : (i64) -> ()
"builtin.module"() ({
  "llvm.func"() <{sym_name = "split_call_result", function_type = !llvm.func<i64 (ptr)>}> ({
  ^bb0(%p: !llvm.ptr):
    %s = "llvm.load"(%p) <{alignment = 8 : i64, volatile_}> : (!llvm.ptr) -> !llvm.array<2 x i64>
    %r0 = "llvm.call"(%s) <{callee = @callee, operandSegmentSizes = array<i32: 1, 0>, op_bundle_sizes = array<i32>}> : (!llvm.array<2 x i64>) -> i64
    %updated = "llvm.insertvalue"(%s, %r0) <{position = array<i64: 0>}> : (!llvm.array<2 x i64>, i64) -> !llvm.array<2 x i64>
    %v = "llvm.extractvalue"(%updated) <{position = array<i64: 0>}> : (!llvm.array<2 x i64>) -> i64
    %r1 = "llvm.call"(%updated) <{callee = @callee, operandSegmentSizes = array<i32: 1, 0>, op_bundle_sizes = array<i32>}> : (!llvm.array<2 x i64>) -> i64
    %sum = "llvm.add"(%v, %r1) <{overflowFlags = 0 : i32}> : (i64, i64) -> i64
    "llvm.return"(%sum) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "callee", function_type = !llvm.func<i64 (!llvm.array<2 x i64>)>}> ({}) : () -> ()
}) : () -> ()

// -----

// A stored array, as clang stores a coerced argument to its alloca at -O0, is
// stored element by element: each element at its offset, with the alignment
// that offset allows and the flags of the store.

// CHECK-LABEL: "function_type" = !llvm.func<void (!llvm.ptr, i64, i64)>, "sym_name" = "callee"
// CHECK:         ^{{.*}}(%[[P:.*]] : !llvm.ptr, %[[A:.*]] : i64, %[[B:.*]] : i64):
// CHECK-NEXT:    "gmir.g_store"(%[[A]], %[[P]]) <{"alignment" = 16 : i64, "size" = 64 : i64, volatile_}>
// CHECK-NEXT:    %[[P1:.*]] = "llvm.getelementptr"(%[[P]]) <{"elem_type" = i8, "noWrapFlags" = 7 : i32, "rawConstantIndices" = array<i32: 8>}>
// CHECK-NEXT:    "gmir.g_store"(%[[B]], %[[P1]]) <{"alignment" = 8 : i64, "size" = 64 : i64, volatile_}>
// CHECK-LABEL: "sym_name" = "caller"
// CHECK:         "llvm.call"({{.*}} : (!llvm.ptr, i64, i64) -> ()

"builtin.module"() ({
  "llvm.func"() <{sym_name = "callee", function_type = !llvm.func<void (ptr, !llvm.array<2 x i64>)>}> ({
  ^bb0(%p: !llvm.ptr, %s: !llvm.array<2 x i64>):
    "llvm.store"(%s, %p) <{alignment = 16 : i64, volatile_}> : (!llvm.array<2 x i64>, !llvm.ptr) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "caller", function_type = !llvm.func<void (ptr)>}> ({
  ^bb0(%p: !llvm.ptr):
    %c = "llvm.mlir.constant"() <{value = dense<[3, 4]> : tensor<2xi64>}> : () -> !llvm.array<2 x i64>
    "llvm.call"(%p, %c) <{callee = @callee, operandSegmentSizes = array<i32: 2, 0>, op_bundle_sizes = array<i32>}> : (!llvm.ptr, !llvm.array<2 x i64>) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// -----

// An array used in a way that is not split yet, here by a return, leaves the
// whole module unchanged: the call in @caller is not split either, since it
// must agree with the signature of @callee.

// CHECK-LABEL: "function_type" = !llvm.func<!llvm.array<2 x i64> (!llvm.ptr, !llvm.array<2 x i64>)>, "sym_name" = "callee"
// CHECK:         "llvm.return"
// CHECK-LABEL: "sym_name" = "caller"
// CHECK:         "llvm.call"({{.*}} : (!llvm.ptr, !llvm.array<2 x i64>) -> !llvm.array<2 x i64>

"builtin.module"() ({
  "llvm.func"() <{sym_name = "callee", function_type = !llvm.func<!llvm.array<2 x i64> (ptr, !llvm.array<2 x i64>)>}> ({
  ^bb0(%p: !llvm.ptr, %s: !llvm.array<2 x i64>):
    "llvm.return"(%s) : (!llvm.array<2 x i64>) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "caller", function_type = !llvm.func<void (ptr)>}> ({
  ^bb0(%p: !llvm.ptr):
    %c = "llvm.mlir.constant"() <{value = dense<[3, 4]> : tensor<2xi64>}> : () -> !llvm.array<2 x i64>
    %r = "llvm.call"(%p, %c) <{callee = @callee, operandSegmentSizes = array<i32: 2, 0>, op_bundle_sizes = array<i32>}> : (!llvm.ptr, !llvm.array<2 x i64>) -> !llvm.array<2 x i64>
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
