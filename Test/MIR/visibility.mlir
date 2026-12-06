// RUN: veir-opt %s -p=riscv > %t
// RUN: veir2mir %t | filecheck %s
// RUN: %if llc %{ veir2mir %t | llc -mtriple=riscv64-unknown-linux-gnu -x mir -o - | filecheck %s --check-prefix=ASM %}

// A symbol's visibility (`visibility_`: 1 is hidden, 2 protected) is carried to
// the stub IR module, for definitions and declarations alike, so that a hidden
// symbol is not exported from a shared object. A local symbol keeps default
// visibility, as LLVM IR requires.

"builtin.module"() ({
  "llvm.mlir.global"() <{global_type = i32, linkage = #llvm.linkage<external>, sym_name = "hidden_var", visibility_ = 1 : i64, alignment = 4 : i64, value = 5 : i32}> ({}) : () -> ()
  "llvm.mlir.global"() <{global_type = i32, linkage = #llvm.linkage<external>, sym_name = "hidden_ext_var", visibility_ = 1 : i64, alignment = 4 : i64}> ({}) : () -> ()
  "llvm.mlir.global"() <{global_type = i32, linkage = #llvm.linkage<external>, sym_name = "default_var", visibility_ = 0 : i64, alignment = 4 : i64, value = 6 : i32}> ({}) : () -> ()
  "llvm.func"() <{sym_name = "hidden_decl", function_type = !llvm.func<void ()>, linkage = #llvm.linkage<external>, visibility_ = 1 : i64}> ({
  }) : () -> ()
  "llvm.func"() <{sym_name = "hidden_func", function_type = !llvm.func<void ()>, linkage = #llvm.linkage<external>, visibility_ = 1 : i64}> ({
    "llvm.call"() <{callee = @hidden_decl}> : () -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "protected_func", function_type = !llvm.func<void ()>, linkage = #llvm.linkage<external>, visibility_ = 2 : i64}> ({
    "llvm.return"() : () -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "default_func", function_type = !llvm.func<i64 ()>, linkage = #llvm.linkage<external>, visibility_ = 0 : i64}> ({
    %p = "llvm.mlir.addressof"() <{global_name = @hidden_ext_var}> : () -> !llvm.ptr
    %r = "llvm.ptrtoint"(%p) : (!llvm.ptr) -> i64
    "llvm.return"(%r) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "local_hidden", function_type = !llvm.func<void ()>, linkage = #llvm.linkage<internal>, visibility_ = 1 : i64}> ({
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK-DAG: @hidden_var = hidden global i32 5, align 4
// CHECK-DAG: @hidden_ext_var = external hidden global i32, align 4
// CHECK-DAG: @default_var = global i32 6, align 4
// CHECK-DAG: define hidden i64 @hidden_func() #0 {
// CHECK-DAG: define protected i64 @protected_func() #0 {
// CHECK-DAG: define i64 @default_func() #0 {
// CHECK-DAG: define internal i64 @local_hidden() #0 {
// CHECK-DAG: declare hidden void @hidden_decl()

// ASM-DAG: .hidden hidden_func
// ASM-DAG: .protected protected_func
// ASM-DAG: .hidden hidden_var
// ASM-DAG: .hidden hidden_decl
// ASM-DAG: .hidden hidden_ext_var
// ASM-NOT: .hidden default
