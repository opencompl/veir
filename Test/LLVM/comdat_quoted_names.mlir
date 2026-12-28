// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_ROUNDTRIP

// Both selectors have the same spelling if their decoded names are joined with `::@`.
"builtin.module"() ({
  "llvm.comdat"() <{sym_name = "a"}> ({
    "llvm.comdat_selector"() <{comdat = 0 : i64, sym_name = "b::@c"}> : () -> ()
  }) : () -> ()
  "llvm.comdat"() <{sym_name = "a::@b"}> ({
    "llvm.comdat_selector"() <{comdat = 0 : i64, sym_name = "c"}> : () -> ()
  }) : () -> ()
  "llvm.func"() <{comdat = @a::@"b::@c", function_type = !llvm.func<void ()>, sym_name = "f"}> ({
  }) : () -> ()
  "llvm.func"() <{comdat = @"a::@b"::@c, function_type = !llvm.func<void ()>, sym_name = "g"}> ({
  }) : () -> ()
}) : () -> ()

// CHECK: "comdat" = @a::@"b::@c"
// CHECK: "comdat" = @"a::@b"::@c
