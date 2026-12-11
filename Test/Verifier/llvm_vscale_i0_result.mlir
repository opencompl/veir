// RUN: not veir-opt %s 2>&1 | filecheck %s

// An `i0` cannot hold `vscale`.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void (i64)>, linkage = #llvm.linkage<external>, sym_name = "f"}> ({
  ^bb0(%x: i64):
    %r = "llvm.intr.vscale"() : () -> i0
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: result 0 has forbidden i0 type
