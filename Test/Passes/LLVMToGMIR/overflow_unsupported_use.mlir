// RUN: veir-opt %s -p=llvm-to-gmir | filecheck %s

// Only the `extractvalue`s of an overflow result are unfolded, so an intrinsic whose
// struct is returned as a whole is left unlowered.

"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<!llvm.struct<(i32, i1)> (i32, i32)>, sym_name = "f"}> ({
  ^bb0(%a: i32, %b: i32):
    %pair = "llvm.intr.uadd.with.overflow"(%a, %b) : (i32, i32) -> !llvm.struct<(i32, i1)>
    "llvm.return"(%pair) : (!llvm.struct<(i32, i1)>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:      %{{.*}} = "llvm.intr.uadd.with.overflow"(%{{.*}}, %{{.*}}) : (i32, i32) -> !llvm.struct<(i32, i1)>
// CHECK-NEXT: "llvm.return"(%{{.*}}) : (!llvm.struct<(i32, i1)>) -> ()
