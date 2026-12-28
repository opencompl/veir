// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_ROUNDTRIP

// Short escapes in flat and nested references name the same bytes as
// the hexadecimal escapes in the definitions. MLIR prints the hexadecimal
// ones, so the checks accept either spelling.
"builtin.module"() ({
  "llvm.comdat"() <{sym_name = "group\09"}> ({
    "llvm.comdat_selector"() <{comdat = 0 : i64, sym_name = "item\0A"}> : () -> ()
  }) : () -> ()
  "llvm.func"() <{comdat = @"group\t"::@"item\n", function_type = !llvm.func<ptr ()>, sym_name = "a\0Ab\09c"}> ({
    %p = "llvm.mlir.addressof"() <{global_name = @"a\nb\tc"}> : () -> !llvm.ptr
    "llvm.return"(%p) : (!llvm.ptr) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: "comdat" = @"group{{\\t|\\09}}"::@"item{{\\n|\\0A}}"
// CHECK: "llvm.mlir.addressof"() <{"global_name" = @"a{{\\n|\\0A}}b{{\\t|\\09}}c"}> : () -> !llvm.ptr
