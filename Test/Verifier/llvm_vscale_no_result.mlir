// RUN: not veir-opt %s 2>&1 | filecheck %s

// There is exactly one result.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void (i64)>, linkage = #llvm.linkage<external>, sym_name = "f"}> ({
  ^bb0(%x: i64):
    "llvm.intr.vscale"() : () -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Expected 1 result(s)
