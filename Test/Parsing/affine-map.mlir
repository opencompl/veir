// RUN: VEIR_UNREGISTERED_ROUNDTRIP
// RUN: MLIR_UNREGISTERED_ROUNDTRIP

// Affine maps are parsed into a structured form with positional binders, simplified as
// MLIR does when building them, and printed with canonical binder names.
#transpose = affine_map<(i, j) -> (j, i)>
"builtin.module"() ({
  "test.op"() {
    identity = affine_map<(d0, d1) -> (d0, d1)>,
    alias = #transpose,
    symbols = affine_map<(d0)[s0, s1] -> (s0 + d0, d0 * 3 - s1, d0 floordiv 4, d0 mod 2, d0 ceildiv 8)>,
    simplified = affine_map<(d0) -> (d0 + 0, 2 * d0, 3 + 4, d0 - (d0 floordiv 4) * 4)>,
    empty = affine_map<() -> ()>,
    zero_results = affine_map<(d0, d1) -> ()>,
    nested = affine_map<(d0) -> (((d0)) + ((1)), -(-(d0)))>,
    semi = affine_map<(d0)[s0, s1] -> (s0 * d0, d0 floordiv s0, d0 ceildiv s1, d0 mod (s0 * s1), (d0 * s0) floordiv s0)>,
    in_array = [#transpose, affine_map<(d0) -> (d0)>],
    indexing_maps = [affine_map<(m, n, k) -> (m, k)>, affine_map<(m, n, k) -> (k, n)>, affine_map<(m, n, k) -> (m, n)>]
  } : () -> ()
}) : () -> ()

// CHECK:      "test.op"()
// CHECK-SAME: "alias" = affine_map<(d0, d1) -> (d1, d0)>
// CHECK-SAME: "empty" = affine_map<() -> ()>
// CHECK-SAME: "identity" = affine_map<(d0, d1) -> (d0, d1)>
// CHECK-SAME: "in_array" = [affine_map<(d0, d1) -> (d1, d0)>, affine_map<(d0) -> (d0)>]
// CHECK-SAME: "indexing_maps" = [affine_map<(d0, d1, d2) -> (d0, d2)>, affine_map<(d0, d1, d2) -> (d2, d1)>, affine_map<(d0, d1, d2) -> (d0, d1)>]
// CHECK-SAME: "nested" = affine_map<(d0) -> (d0 + 1, d0)>
// CHECK-SAME: "semi" = affine_map<(d0)[s0, s1] -> (d0 * s0, d0 floordiv s0, d0 ceildiv s1, d0 mod (s0 * s1), (d0 * s0) floordiv s0)>
// CHECK-SAME: "simplified" = affine_map<(d0) -> (d0, d0 * 2, 7, d0 mod 4)>
// CHECK-SAME: "symbols" = affine_map<(d0)[s0, s1] -> (d0 + s0, d0 * 3 - s1, d0 floordiv 4, d0 mod 2, d0 ceildiv 8)>
// CHECK-SAME: "zero_results" = affine_map<(d0, d1) -> ()>
