// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_ROUNDTRIP
//
// Scalable vector types, as used by RVV and SVE code: a bracketed dimension is
// multiplied by the runtime constant `vscale`. They are accepted wherever a
// fixed-size vector is, including inside a struct.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void (vector<[4]xi32>, vector<[2]xi64>, vector<[16]xi1>, vector<4xi32>, i64, i32)>, linkage = #llvm.linkage<external>, sym_name = "scalable"}> ({
  ^bb0(%words: vector<[4]xi32>, %dwords: vector<[2]xi64>, %mask: vector<[16]xi1>, %fixed: vector<4xi32>, %d: i64, %i: i32):
    %a = "llvm.intr.vector.reduce.or"(%words) : (vector<[4]xi32>) -> i32
    %b = "llvm.intr.vector.reduce.or"(%mask) : (vector<[16]xi1>) -> i1
    %c = "llvm.insertelement"(%dwords, %d, %i) : (vector<[2]xi64>, i64, i32) -> vector<[2]xi64>
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: !llvm.func<void (vector<[4]xi32>, vector<[2]xi64>, vector<[16]xi1>, vector<4xi32>, i64, i32)>
// CHECK: "llvm.intr.vector.reduce.or"(%{{[a-z0-9_]+}}) : (vector<[4]xi32>) -> i32
// CHECK: "llvm.intr.vector.reduce.or"(%{{[a-z0-9_]+}}) : (vector<[16]xi1>) -> i1
// CHECK: "llvm.insertelement"(%{{[a-z0-9_]+}}, %{{[a-z0-9_]+}}, %{{[a-z0-9_]+}}) : (vector<[2]xi64>, i64, i32) -> vector<[2]xi64>
