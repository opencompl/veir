// RUN: veir2mir %s > %t.mir
// RUN: filecheck %s --input-file %t.mir
// RUN: %if llc %{ llc %t.mir -filetype=obj -o %t.o %}

// A module that defines no function, like a C file holding only data or only
// declarations, still yields MIR: its globals, and no machine functions.

"builtin.module"() ({
  "llvm.mlir.global"() <{addr_space = 0 : i32, alignment = 4 : i64, global_type = i32, linkage = #llvm.linkage<external>, sym_name = "x", tls_mode = 0 : i64, value = 5 : i32}> ({
  }) : () -> ()
  "llvm.mlir.global"() <{addr_space = 0 : i32, constant, global_type = !llvm.array<3 x i8>, linkage = #llvm.linkage<internal>, sym_name = "s", value = "hi\00"}> ({
  }) : () -> ()
  "llvm.func"() <{function_type = !llvm.func<i32 (!llvm.ptr)>, sym_name = "puts"}> ({
  }) : () -> ()
}) : () -> ()

// CHECK:          @x = global i32 5, align 4
// CHECK-NEXT:     @s = internal constant [3 x i8] c"hi\00"
// CHECK-NEXT:     declare void @puts()
// CHECK:        ...
// CHECK-NOT:    name:
