# TableGen canonicalization inventory

At [LLVM commit `a8d64261bc4d`](https://github.com/llvm/llvm-project/commit/a8d64261bc4d45209be621bd01a4349aa99e50dd), Arith registers **68 concrete TableGen patterns**. These comprise 52 direct `Pat` or `Pattern` definitions and 16 instances of two parameterized select bases. The [machine-readable inventory](tablegen-inventory.json) excludes helper constraints, native calls and the base classes themselves.

The `getCanonicalizationPatterns` hooks in `ArithOps.cpp` register these definitions. The [C++ inventory](cpp-inventory.md) covers handwritten patterns and operation folds.

## Pattern families

| Family | Count | Rewrites |
|---|---:|---|
| Integer arithmetic and extended integer ops | 18 | TD001–TD018 |
| Bitwise integer ops | 10 | TD019–TD022, TD049–TD054 |
| Integer comparisons | 2 | TD023–TD024 |
| Select and min/max | 20 | TD025–TD044 |
| Integer casts, bitcasts, and truncations | 7 | TD045–TD048, TD055–TD057 |
| Floating-point arithmetic, conversions and comparisons | 11 | TD058–TD068 |

## Conditions and semantic cautions

- TD001–TD003, TD006 and TD010–TD014 intersect the source overflow flags. For fixed-width integers, [the reassociation helper](upstream/ArithOps.cpp#L102-L130) also drops `nsw` or `nuw` if the constant calculation overflows in the corresponding signedness. It skips these checks for `index`.
- TD057 clears `nsw` on the truncation after replacing an arithmetic right shift with a logical one. It preserves `nuw` and the shift’s `exact` flag.
- Materializing zero in TD015 requires a scalar or a statically shaped type. Some other patterns accept either scalar constants or splats.
- Extended arithmetic rewrites that discard the overflow, borrow or high result require that result to have no uses.
- Pushing a bitwise operation through `extui` retains `nneg` when both inputs have it for XOR and OR, or either input has it for AND. The comparison patterns restrict the predicate to equality or inequality.
- TD058 and TD059 require default rounding and an exact intermediate integer-to-float conversion for every input. TD068 complements the floating-point comparison predicate and preserves its fast-math flags.
