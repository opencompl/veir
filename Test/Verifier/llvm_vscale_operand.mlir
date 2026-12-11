// RUN: not veir-opt %s 2>&1 | filecheck %s

// `llvm.vscale` takes no operand.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void (i64)>, linkage = #llvm.linkage<external>, sym_name = "f"}> ({
  ^bb0(%x: i64):
    %r = "llvm.intr.vscale"(%x) : (i64) -> i64
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Expected 0 operand(s)
