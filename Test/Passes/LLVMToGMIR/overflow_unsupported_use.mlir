// RUN: not veir-opt %s -p=llvm-to-gmir 2>&1 | filecheck %s

// Only the `extractvalue`s of an overflow result are unfolded, so a struct that is returned as a
// whole is rejected.

"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<!llvm.struct<(i32, i1)> (i32, i32)>, sym_name = "f"}> ({
  ^bb0(%a: i32, %b: i32):
    %pair = "llvm.intr.uadd.with.overflow"(%a, %b) : (i32, i32) -> !llvm.struct<(i32, i1)>
    "llvm.return"(%pair) : (!llvm.struct<(i32, i1)>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm-to-gmir: unsupported use of a with.overflow result
