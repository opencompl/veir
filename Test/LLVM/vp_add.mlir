// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_ROUNDTRIP
//
// Vector-predicated addition, `llvm.vp.add(lhs, rhs, mask, evl)`: the lanes that
// `mask` enables among the first `evl` ones are added, and the other lanes of
// the result are poison. The element width and the number of lanes may vary
// independently; the mask has one `i1` per lane and `evl` is always an `i32`.
"builtin.module"() ({
  "llvm.func"() <{function_type = !llvm.func<void (vector<4xi32>, vector<4xi32>, vector<4xi1>, vector<2xi64>, vector<2xi1>, vector<8xi8>, vector<8xi1>, i32)>, linkage = #llvm.linkage<external>, sym_name = "vp_add"}> ({
  ^bb0(%words: vector<4xi32>, %words2: vector<4xi32>, %mask4: vector<4xi1>, %dwords: vector<2xi64>, %mask2: vector<2xi1>, %bytes: vector<8xi8>, %mask8: vector<8xi1>, %evl: i32):
    %a = "llvm.intr.vp.add"(%words, %words2, %mask4, %evl) : (vector<4xi32>, vector<4xi32>, vector<4xi1>, i32) -> vector<4xi32>
    %b = "llvm.intr.vp.add"(%dwords, %dwords, %mask2, %evl) : (vector<2xi64>, vector<2xi64>, vector<2xi1>, i32) -> vector<2xi64>
    %c = "llvm.intr.vp.add"(%bytes, %bytes, %mask8, %evl) : (vector<8xi8>, vector<8xi8>, vector<8xi1>, i32) -> vector<8xi8>
    "llvm.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: "llvm.intr.vp.add"(%{{[a-z0-9_]+}}, %{{[a-z0-9_]+}}, %{{[a-z0-9_]+}}, %{{[a-z0-9_]+}}) : (vector<4xi32>, vector<4xi32>, vector<4xi1>, i32) -> vector<4xi32>
// CHECK: "llvm.intr.vp.add"(%{{[a-z0-9_]+}}, %{{[a-z0-9_]+}}, %{{[a-z0-9_]+}}, %{{[a-z0-9_]+}}) : (vector<2xi64>, vector<2xi64>, vector<2xi1>, i32) -> vector<2xi64>
// CHECK: "llvm.intr.vp.add"(%{{[a-z0-9_]+}}, %{{[a-z0-9_]+}}, %{{[a-z0-9_]+}}, %{{[a-z0-9_]+}}) : (vector<8xi8>, vector<8xi8>, vector<8xi1>, i32) -> vector<8xi8>
