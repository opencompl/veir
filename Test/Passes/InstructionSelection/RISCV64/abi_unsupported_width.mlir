// RUN: veir-opt %s --print-op-generic -p=call-lowering-riscv64 | filecheck %s

// A function with any boundary type that is not passed in a single register is
// left entirely unlowered, rather than having only its other boundaries coerced.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "void_i65", function_type = !llvm.func<void (i65, i64)>}> ({
  ^bb0(%x: i65, %y: i64):
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "function_type" = !llvm.func<void (i65, i64)>, "sym_name" = "void_i65"
  // CHECK-NEXT: ^{{.*}}(%{{.*}} : i65, %{{.*}} : i64):
  // CHECK-NEXT: "llvm.return"() : () -> ()

  "llvm.func"() <{sym_name = "ret_i128", function_type = !llvm.func<i128 (i64)>}> ({
  ^bb0(%y: i64):
    %t = "llvm.zext"(%y) : (i64) -> i128
    "llvm.return"(%t) : (i128) -> ()
  }) : () -> ()
  // CHECK-LABEL: "function_type" = !llvm.func<i128 (i64)>, "sym_name" = "ret_i128"
  // CHECK-NEXT: ^{{.*}}(%{{.*}} : i64):
  // CHECK: "llvm.return"(%{{.*}}) : (i128) -> ()
}) : () -> ()
