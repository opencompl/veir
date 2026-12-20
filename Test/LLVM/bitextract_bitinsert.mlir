// RUN: VEIR_ROUNDTRIP

// `mlir-opt` has no `llvm.bitextract` or `llvm.bitinsert` yet, so there is no MLIR run line.

"builtin.module"() ({
  "func.func"() <{function_type = (!llvm.byte<32>, i8, i32) -> (i8, !llvm.byte<8>, !llvm.byte<32>), sym_name = "ops"}> ({
  ^bb0(%b: !llvm.byte<32>, %v: i8, %off: i32):
    %e = "llvm.bitextract"(%b, %off) : (!llvm.byte<32>, i32) -> i8
    %eb = "llvm.bitextract"(%b, %off) : (!llvm.byte<32>, i32) -> !llvm.byte<8>
    %i = "llvm.bitinsert"(%b, %v, %off) : (!llvm.byte<32>, i8, i32) -> !llvm.byte<32>
    "func.return"(%e, %eb, %i) : (i8, !llvm.byte<8>, !llvm.byte<32>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: "llvm.bitextract"({{.*}}) : (!llvm.byte<32>, i32) -> i8
// CHECK: "llvm.bitextract"({{.*}}) : (!llvm.byte<32>, i32) -> !llvm.byte<8>
// CHECK: "llvm.bitinsert"({{.*}}) : (!llvm.byte<32>, i8, i32) -> !llvm.byte<32>
