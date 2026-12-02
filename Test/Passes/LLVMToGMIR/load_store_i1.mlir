// RUN: veir-opt %s -p=llvm-to-gmir | filecheck %s

// As in LLVM's IRTranslator, an `i1` load or store becomes a `g_load` or
// `g_store` with a 1-bit memory size.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i1 (ptr, i1)>}> ({
  ^bb0(%p: !llvm.ptr, %v: i1):
    // CHECK:      "gmir.g_store"(%{{.*}}, %{{.*}}) <{"alignment" = 1 : i64, "size" = 1 : i64}> : (i1, !llvm.ptr) -> ()
    // CHECK-NEXT: "gmir.g_load"(%{{.*}}) <{"alignment" = 1 : i64, "size" = 1 : i64, volatile_}> : (!llvm.ptr) -> i1
    "llvm.store"(%v, %p) : (i1, !llvm.ptr) -> ()
    %l = "llvm.load"(%p) <{alignment = 1 : i64, volatile_}> : (!llvm.ptr) -> i1
    "llvm.return"(%l) : (i1) -> ()
  }) : () -> ()
}) : () -> ()
