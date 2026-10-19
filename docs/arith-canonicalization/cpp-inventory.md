# C++ canonicalization and fold inventory

At [LLVM commit `a8d64261bc4d`](https://github.com/llvm/llvm-project/commit/a8d64261bc4d45209be621bd01a4349aa99e50dd), the [C++ inventory](cpp-inventory.json) covers 13 handwritten pattern registrations in `ArithOps.cpp`. These are ten `NarrowExtremum` instances, `CmpFIntToFPConst`, `SelectToExtUI` and `SelectCommonElementwiseOp`. The two `SelectToExtUI` cases have separate entries, giving **14 pattern entries**.

There are also **180 fold entries** across the 55 operation fold hooks used by the greedy canonicalizer. The [greedy driver](upstream/GreedyPatternRewriteDriver.cpp#L874-L878) skips the remaining hook, `ConstantOp::fold`, to prevent repeated folding and rematerialization of constants.

Each entry records the formula, guards, opcodes and source range. F149 keeps only the flags shared by both truncations. For floating-point casts, the conversion helper rejects negative inputs when the destination format lacks a sign. VeIR retains undefined behavior for signed `INT_MIN % -1`, as explained in the [verification report](../arith-canonicalization.md).

The [shared folds](trait-inventory.json) G001–G006 cover constant ordering, idempotence, identity bitcasts and poison propagation. The [TableGen inventory](tablegen-inventory.md) covers generated patterns.
