// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: MLIR_INVALID

// A literal `::@` in a flat name does not introduce a nested selector.
"builtin.module"() ({
  "llvm.comdat"() <{sym_name = "pool\09"}> ({
    "llvm.comdat_selector"() <{comdat = 0 : i64, sym_name = "ok"}> : () -> ()
  }) : () -> ()
  "llvm.func"() <{comdat = @"pool\t::@ok", function_type = !llvm.func<void ()>, sym_name = "f"}> ({
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.func: expected comdat symbol
