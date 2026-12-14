# Compiling many scoped Puddle rules

This experiment starts from the scoped RISC-V pass at `fa85d5547`. That pass
already used the direct executor for each pattern. The baseline here is the
sequential greedy combination of those executables. See the [previous
experiment](BenchRISCVCombines.md) for the older Puddle interpreter.

For the alternative to shared fallbacks, see the [discrimination tree experiment](#discrimination-tree-experiment).

## What changed

[Combine.lean](../Veir/Passes/RISCVCombines/Combine.lean) keeps the 166
registrations as ordered groups of 193 closed `PatternDef` values. The
source order, individual builders and validity statements are unchanged.
Flattening the groups before compilation exposes overlap across group
boundaries. There is one index per pass, reused across operations and modules.

The compiler in [Execution.Many](../Veir/PatternRewriter/Puddle/Execution/Many.lean)
runs after elaboration. A client can transform the scoped patterns in Lean
and compile the changed list. For example, inside `Veir.Puddle.Scoped`,

```lean
def selectRules (rules : List PatternDef) (keep : PatternDef → Bool) :=
  Many.compileMany (rules.filter keep) { budget := 8, minRows := 5 }
```

For lower-level experiments, `Many.prepare` produces an executable plus a
list of necessary facts. `Many.index` builds a table from rows. Look up an
opcode in the table, then traverse the `Decision` constructors. A switch
exposes its path and all explicit case keys, and its branch function gives
the corresponding subtree. The [unit tests](../UnitTest/Puddle/Execution/Many.lean)
include a traversal. The equivalence theorem covers the compiler's own
facts. A custom transformation that introduces fresh filters needs to
establish that they cannot discard a match.

### The three stages

1. **Root index.** Group by root opcode, preserving priority within each
   bucket. There are 38 buckets. A missing opcode immediately returns the
   unchanged rewriter. With `budget := 0`, a bucket is a linear scan.
2. **Producer discrimination.** Recover operand paths from the optimized
   structural instructions shared with [the single-rule
   compiler](../Veir/PatternRewriter/Puddle/Execution/Basic.lean). Each edge
   records the operand and the required producer result number. A switch
   reads the producer once for the group and branches on opcode, result
   count and operand count. A block argument, wrong result or absent
   operand fails that observation. With `budget := 1` there can be at most
   one such switch per root. A leading wildcard can consume the budget.
3. **Ordered decision graph.** Choose the first unused path in the first
   row. Split a contiguous run of rows requiring that path, then compile
   the remaining rows once as the fallback of a `choice`. All outcomes of
   the switch share that continuation, including residual guard failure.
   Recursion can discriminate several operands and deeper producers.
   A wildcard between two specific rules stays between them. No row is
   copied into every branch. The budget bounds recursive splitting, and
   `minRows` stops splitting small remaining groups. Both limits fall back
   to direct execution.

There are 243 inferred path facts. The following counts traverse the actual
trees. The residual bound adds both arms of a choice and takes the maximum
over switch branches. It is an upper bound, since some paths are infeasible.

| Configuration | Producer switches | Residual rules stored | Maximum probes per root |
| --- | ---: | ---: | ---: |
| Root only | 0 | 193 | 51 |
| One split | 37 | 193 | 47 |
| Budget 8, minimum 2 | 75 | 193 | 5 |
| Budget 8, minimum 5 (RISC-V) | 12 | 193 | 6 |

The `sextw` bucket illustrates why one split is insufficient. A wildcard
interrupts the sequence of producer constraints. The first switch handles
the prefix, the wildcard gets its original priority, and a second switch
can then dispatch the long suffix. The two switches reduce the upper bound
for this bucket from 51 residual probes to three.

The graph is a filter. The selected executable still validates the whole
pattern, including repeated values, type constraints, property predicates,
contextual inspection and creation. The root record is shared across
probes. A deeper path can reread its ancestors, and a surviving residual
can read a producer again. There is no cross-rule cache of arbitrary Lean
predicates or creation actions. This keeps opaque helpers and the
single-rule proof interface unchanged.

### Correctness boundary

* `Many.interpret_eq` proves equality with `Many.ordered` applied to the list
  of lowered Puddle patterns. The proof tracks symbolic paths alongside
  the direct executor's captures, shows necessary conditions for each
  successful probe, and proves that stable filtering preserves the first
  hit. It covers every budget and threshold. Rejection falls through,
  creation failure is fatal, and success returns the same context, created
  operations and replacements.
* `Many.run_eq` transfers this to the rewriter, including preservation of
  the incoming action flag on a miss. `Many.apply_eq` transfers it through
  the worklist and any number of greedy rounds. The generic theorems use
  only `propext`, `Classical.choice` and `Quot.sound` according to
  `#print axioms`.
* `RISCV.compile_eq` and `RISCV.Combine.run_eq` instantiate these results.
  Their reference is a single greedy wrapper around the ordered Puddle
  interpreter. The comparison with the old nested arrays of greedy
  wrappers is differential testing. The existing semantic obligations,
  native decision procedures, six zero-register assumptions and missing
  end-to-end refinement proof are still separate issues.

## Measurement method

Lean 4.37.0-rc1 on a shared Linux VM. All build figures use cached imports.
The Lean phase uses one thread, a 400000 stack and olean, ilean and C
generation. The native phase compiles the C object with `leanc`. Link
time is excluded. The sweep recompiles the actual rewrite module in a
temporary directory with Lake's module setup and relinks both executables
with the resulting object. Optimization levels in the sweep apply only to
that object. Other modules, including the shared matcher, stay optimized.

The [native harness](BenchRISCVCombines.lean) parses fresh modules outside
the timer and measures the entire greedy pass including worklist management
and mutations. Each process warms up once, then times five trials. The
[sweep](benchmark-scoped-many) rotates the order and runs the reverse
order each round. All variants must also print byte-identical IR before
DCE with `LEAN_ABORT_ON_NONLINEAR=1`. Each generated workload has 256
stages. Packs exercise multiple loads, shifts and creations. Hits put
`sextw` after `sextb`, late in registration order. Misses put it after
`add`. The script checks the final counts of packs and extensions.

## Compilation costs

| Rewrite module | Lean (s) | Native at -O3 (s) | Total (s) |
| --- | ---: | ---: | ---: |
| Original sequential scoped pass | 24.18 | 87.37 | 111.55 |
| Same pass, defining equations only | 14.78 | 4.80 | 19.58 |
| Indexed pass, original registration simplification | 25.55 | 88.44 | 113.99 |
| Indexed pass with defining equations and shared worklist driver | 15.80 | 3.53 | 19.33 |

These are individual builds. Most of the saving is independent of indexing.
Using `Riscv.interpretOp'.eq_def` for registration checks avoids generating
a large interpreter splitter in this module. The two largest splitter
symbols alone occupied about 1.25 MB in the original object. The same
approach works for the simplification attributes in
[Proofs.lean](../Veir/Passes/RISCVCombines/Proofs.lean). The full proof
module took 178.63 s in Lean and 2.81 s native in a serial rebuild.
Both modules together took 200.78 s, with a peak of 1,372 MiB for one
compiler process. The proof module is still the main cost.

The rewrite object shrank from 3.32 MB to 1.14 MB. The new shared backend
adds a separate 0.37 MB object and takes about 3 s in Lean and 2 s native
to build once. The linked `veir-opt` changed little, from 152.45 to
152.41 MB. Dead code elimination at link time already removed most of the
large unused splitter code.

## Index construction

This is separate from Lean compilation and from executing a prepared pass.
Starting from already closed definitions, one 201-trial native run gave
the following median times in milliseconds. Timing includes discarding the
temporary plan. It excludes module loading and reifying the closed rules.

| Separate executables | Root only | One split | Budget 8, minimum 2 | RISC-V |
| ---: | ---: | ---: | ---: | ---: |
| 0.591 | 0.625 | 0.666 | 0.707 | 0.623 |

An earlier version regenerated the optimized instructions when extracting
facts and took 0.85 ms for RISC-V in a 51-trial run. Returning the
instructions alongside the executable removed that work. The production
pass builds its index once. Rebuilding it for every small module would
materially change the comparison.

## Execution times by stage

Medians in milliseconds over 40 samples per cell. All stage variants used
the shared worklist driver. All four columns exclude setup of both
the input module and the rule index.

| Plan | 31 modules | Packs | Late hits | Misses |
| --- | ---: | ---: | ---: | ---: |
| Saved sequential scoped pass | 24.315 | 75.167 | 23.387 | 13.387 |
| Root only | 2.783 | 5.318 | 2.770 | 1.449 |
| One split | 2.665 | 6.641 | 2.606 | 1.280 |
| Budget 8, minimum 2 | 2.528 | 5.342 | 1.745 | 0.377 |
| Budget 8, minimum 5 | 2.667 | 6.107 | 1.787 | 0.411 |

Root dispatch accounts for most of the gain. The larger extension family
justifies the next two stages. The four pack alternatives illustrate the
cost of checking a path again inside the residual. A second, dedicated
40-sample comparison of the old pass and the chosen configuration gave
24.637 ms (IQR 23.983–25.956) and 2.473 ms (2.333–2.667) on the 31 modules.

The two cutoffs changed order across runs. In a direct 100-sample comparison
on one CPU, the minimum of two gave 2.133 ms on the suite and 4.959 ms on
packs. Five gave 2.112 ms and 4.950 ms. The interquartile ranges overlap
substantially. I chose **five for RISC-V** to keep the smaller graph with
12 switches, still covering the large buckets. The generic default stays
at two. A deeper budget of 16 with a minimum of one and intermediate
thresholds of three and eight were also tried during tuning. None gave a
consistent advantage.

## The observed Pareto frontier

I varied the inlining attributes of the 37 parameterized builders and
registration wrappers, including the helper definitions. I left the
shared executor and proof definitions alone. For each policy the same
generated C was compiled at three optimization levels. The measurements
below use 50 trials per workload and variant. Wall-clock build times are in
seconds, object sizes in decimal MB and pass medians in milliseconds.
The score is the geometric mean of the four runtime ratios relative to
the default policy at O3. Each workload has equal weight. Lower is better.

| Builder policy | Level | Lean | Native | Total | MB | Suite | Packs | Hits | Misses | Score |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| default | O0 | 16.52 | 0.68 | 17.19 | 1.53 | 2.477 | 5.657 | 2.005 | 0.404 | 1.059 |
| default | O1 | 16.52 | 3.21 | 19.72 | 1.13 | 2.589 | 5.822 | 1.755 | 0.401 | 1.042 |
| default | O3 | 16.52 | 3.15 | 19.67 | 1.14 | 2.672 | 5.816 | 1.756 | 0.330 | 1.000 |
| noinline | O0 | 16.67 | 0.64 | 17.31 | 1.53 | 2.665 | 6.011 | 2.006 | 0.400 | 1.093 |
| noinline | O1 | 16.67 | 3.18 | 19.85 | 1.13 | 2.836 | 5.304 | 1.765 | 0.386 | 1.032 |
| noinline | O3 | 16.67 | 3.14 | 19.81 | 1.14 | 2.373 | 5.375 | 1.850 | 0.357 | 0.984 |
| inline | O0 | 19.62 | 1.43 | 21.05 | 2.82 | 2.890 | 5.080 | 1.940 | 0.376 | 1.044 |
| inline | O1 | 19.62 | 7.42 | 27.04 | 1.83 | 2.619 | 5.278 | 1.807 | 0.367 | 1.004 |
| inline | O3 | 19.62 | 8.13 | 27.75 | 1.87 | 2.732 | 5.479 | 1.835 | 0.385 | 1.040 |

Using the raw build time and score gives default O0, default O3 and
noinline O3 as the nondominated points. The default and noinline policies
generated **byte-identical C**. The small difference between their
scores is measurement noise. My recommendation is therefore two choices.

* **Default O3 for production.** The pass benefits from optimizing the
  predicates on late hits and misses. Forced inlining increased both
  object size and build time without a reproducible execution advantage.
* **Default O0 on the rule file for local iteration.** This saved about
  2.5 seconds per rebuild, at a roughly 6% aggregate execution cost in the
  sweep. Keep the shared backend optimized. There is no change to the
  project's Lake flags.

Before moving the worklist specialization into the shared backend,
compiling just the rewrite file at O0 slowed the 31-module run from
2.55 to 4.43 ms in an earlier sweep. With the shared driver, execution no
longer pays that penalty. An O1 build may also be attractive for object
size. There is no evidence here for a unique optimum across workloads,
machines or future rule sets. Timing differences smaller than the variation
between identical builds deserve little weight.

## Reproduction

Use a checkout at `fa85d5547` to save the baseline, then run the remaining
commands in the updated tree. Use the same Lean toolchain for both.

```sh
Tools/benchmark-riscv-combines --save /tmp/combines-before
```

```sh
lake test --iofail
PATH="$PWD/.venv/bin:$PATH" .venv/bin/lit -j4 -sv Test/Passes/RISCVCombines
Tools/benchmark-riscv-combines --compile
Tools/benchmark-riscv-combines --baseline /tmp/combines-before --rounds 4
Tools/benchmark-scoped-many --baseline /tmp/combines-before --plans root one dag --rounds 4
Tools/benchmark-scoped-many --plans default --policies default noinline inline --levels O0 O1 O3 --rounds 5
.lake/build/bin/bench-riscv-combines --prepare 201
```

The sweep starts with a smoke test of the production binary. Each
`build` line reports variant, Lean seconds, native seconds and object bytes.
Each `runtime` line reports workload, variant, first quartile, median and
third quartile in milliseconds. The preparation command prints raw
nanoseconds. The sweep uses Lake's generated setup and linker response
files, and needs space in the temporary directory for two native
executables per variant. It leaves tracked sources unchanged.

The final checks passed the Lean unit suite and all 32 focused lit tests.
The optional QEMU, llubi, alive-exec and compatible external MLIR checks
were unavailable in this environment. No end-to-end machine-code speedup
is inferred from compiler pass timings.

## Follow-up on the RISC-V test files

A separate run compared the same saved sequential pass and the final
indexed pass. On one CPU the 31 modules took 11.588 ms (IQR 11.514–11.633)
and 0.835 ms (0.826–0.850) respectively over 50 trials. All printed outputs
matched. Absolute times changed across VM sessions, so use ratios from
within one run.

Each row below measures the **whole pass** with all 193 rules registered on
one file from `Test/Passes/RISCVCombines`. Some files exercise several rules.
Each process ran one warmup and ten timed trials. The process order was
ABBA followed by BAAB, giving 40 samples per version and file. Times are
medians in microseconds. Timing the whole corpus again in this order gave
11.582 ms and 0.835 ms.

| Input file | Sequential (µs) | Indexed (µs) | Speedup |
| --- | ---: | ---: | ---: |
| `add_li_to_addi.mlir` | 225.18 | 16.52 | 13.63× |
| `and_li_to_zextw.mlir` | 192.84 | 11.36 | 16.98× |
| `andi_255_lbu.mlir` | 119.87 | 4.02 | 29.82× |
| `drop_sextw_low_word.mlir` | 1136.59 | 140.55 | 8.09× |
| `drop_sextw_sb.mlir` | 114.15 | 6.91 | 16.52× |
| `drop_sextw_sw.mlir` | 178.96 | 10.69 | 16.75× |
| `drop_slli_srli_bool.mlir` | 494.04 | 16.98 | 29.10× |
| `drop_zextw_low_word.mlir` | 1339.17 | 160.71 | 8.33× |
| `drop_zextw_sb.mlir` | 110.94 | 7.08 | 15.66× |
| `drop_zextw_sw.mlir` | 168.81 | 10.86 | 15.55× |
| `ext_bitwise_byte_half.mlir` | 641.96 | 22.48 | 28.56× |
| `ext_idempotent_byte_half.mlir` | 292.66 | 12.44 | 23.53× |
| `ext_li_byte_half.mlir` | 445.05 | 15.34 | 29.01× |
| `ext_store_byte_half.mlir` | 274.98 | 18.64 | 14.75× |
| `ext_x0_byte_half.mlir` | 296.96 | 9.66 | 30.72× |
| `li_zero_to_x0.mlir` | 205.91 | 7.25 | 28.38× |
| `packh_high_bytes.mlir` | 275.89 | 16.66 | 16.56× |
| `packh_low_bytes.mlir` | 187.63 | 12.73 | 14.73× |
| `sextw_bitwise.mlir` | 464.61 | 15.35 | 30.27× |
| `sextw_li_low32.mlir` | 144.80 | 6.11 | 23.72× |
| `sextw_on_sign_extended.mlir` | 2319.98 | 124.93 | 18.57× |
| `sextw_sextw.mlir` | 74.99 | 3.45 | 21.77× |
| `sextw_x0.mlir` | 129.85 | 3.99 | 32.54× |
| `shift_amount.mlir` | 386.89 | 31.65 | 12.23× |
| `zextb_lbu.mlir` | 110.14 | 4.40 | 25.03× |
| `zextw_bitwise.mlir` | 529.91 | 20.10 | 26.36× |
| `zextw_li_low32.mlir` | 146.27 | 4.71 | 31.06× |
| `zextw_slliw_lbu.mlir` | 201.15 | 14.81 | 13.58× |
| `zextw_x0.mlir` | 126.31 | 4.12 | 30.69× |
| `zextw_zextb.mlir` | 201.24 | 9.87 | 20.40× |
| `zextw_zextw.mlir` | 69.51 | 3.74 | 18.58× |

### Isolating the registration proof change

For each pass I built two copies of `Combine.lean` differing only in the
two `simp only` calls in `sextw_signExtendingOpW` and `drop_ext_low_word`.
Each pair was built twice in opposite orders, with each pair pinned to
one CPU. The table shows means in seconds for Lean with cached imports
and native compilation at O3, excluding linking. Independent pairs ran
concurrently.

| Driver | Simplification | Lean | Native | Total |
| --- | --- | ---: | ---: | ---: |
| Sequential | `Riscv.interpretOp'` | 6.333 | 20.534 | 26.868 |
| Sequential | `Riscv.interpretOp'.eq_def` | 4.116 | 1.815 | 5.932 |
| Indexed | `Riscv.interpretOp'` | 6.248 | 19.702 | 25.950 |
| Indexed | `Riscv.interpretOp'.eq_def` | 3.988 | 1.291 | 5.279 |

Giving `simp` the function name requests its equation lemmas. Here Lean
generates a case splitter for the large match over RISC-V opcodes. With
`Riscv.interpretOp'.eq_def`, the simplifier uses the single defining equation
and the concrete opcode reduces the match. In the indexed module the
plain build emitted two splitter symbols totaling 1,252,500 bytes.
Neither symbol appears in the defining-equation build. No instruction
semantics, premises or runtime predicates changed in this comparison.
## Discrimination tree experiment

The opt-in tree uses the same root buckets, observations, residual executables
and rewriter as the DAG. Select it with

```lean
Many.compileMany rules { strategy := .tree, minRows := 2 }
```

Each lookup follows one branch at every switch and reaches one ordered
leaf. The compiler emits no `choice` nodes. Consider three rules in order
that require a load, accept any producer, and require a shift. The wildcard
can have an arbitrary guard. Dispatching on the producer gives these leaves.

| Producer | Probe order |
| --- | --- |
| Load | Load rule, wildcard |
| Shift | Wildcard, shift rule |
| Missing or other | Wildcard |

A rejected guard moves to the next candidate in the leaf. A successful
match followed by failed creation remains fatal. In the shared DAG the
wildcard and following rules instead form a continuation. In the tree we
copy references to the wildcard into each compatible leaf. The `none` key
of a tree switch exposes the default subtree for introspection.

To control growth, each opcode bucket starts with an extra entry allowance
of `extraCopies * rows.length`. A split with W wildcards and K explicit
shapes adds W × K entries, counting the default arm. The compiler stops
partitioning once this exceeds the allowance and emits a linear leaf.
Otherwise it divides the remainder among the K + 1 children. With the
default `extraCopies := 3`, the total leaf entries stay within four times
the input length. Zero allows only splits that require no duplication.
The bound concerns leaf entries. Switch tables have a separate cost.
The existing `Many.interpret_eq`, `Many.run_eq` and `Many.apply_eq` proofs
cover both strategies, every cutoff and every copy allowance.

### RISC-V results

All 193 rules were enabled. The table reports median milliseconds over
80 samples per workload with the same setup as the [stage comparison](#measurement-method).
All variants produced byte-identical IR with the linearity check enabled.
The production DAG remains the default. The minimum is the number of
remaining rows required to attempt a split.

| Strategy | Minimum | 31 modules | 256 packs | 256 late hits | 256 misses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Production DAG | 5 | 0.8264 | 1.8076 | 0.8815 | 0.1524 |
| Tree | 5 | 0.7945 | 1.8080 | 0.8465 | 0.1370 |
| DAG | 2 | 0.7995 | 1.8682 | 0.9091 | 0.1493 |
| Tree | 2 | 0.7591 | 1.8256 | 0.8488 | 0.1302 |
| Tree, one split | 2 | 0.7746 | 1.8168 | 0.8474 | 0.1303 |
| Tree | 1 | 0.7580 | 1.8563 | 0.8581 | 0.1219 |

The tree cut suite time by 3.9% at a minimum of five and 5.1% at two
against the corresponding DAG. Changing both layout and cutoff reduced
time by 8.1% relative to production. Packs were about 1% slower in that
comparison. With a minimum of two, the suite IQR was 0.7493–0.7679 ms
for the tree and 0.7935–0.8112 ms for the DAG.

A separate single-CPU comparison rotated the three variants and reversed
their order for 60 samples each. On the full suite the production DAG,
two-row DAG and two-row tree took 0.8142, 0.7810 and 0.7540 ms. The tree
improved the median on 24 of 31 files relative to production. The
largest relative increase was 1.9% on `andi_255_lbu.mlir` (3.980 to
4.055 µs). The extension family benefited most in absolute time on
`sextw_on_sign_extended.mlir` (121.56 to 105.52 µs).

| Strategy | Minimum | Switches | Choices | Leaf entries | Max probes | Prepare (µs) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Production DAG | 5 | 12 | 13 | 193 | 6 | 336 |
| Tree | 5 | 11 | 0 | 290 | 4 | 338 |
| DAG | 2 | 75 | 84 | 193 | 5 | 352 |
| Tree | 2 | 103 | 0 | 409 | 4 | 370 |
| Tree, one split | 2 | 37 | 0 | 328 | 8 | 348 |
| Tree | 1 | 107 | 0 | 409 | 4 | 372 |

Preparation medians pool three runs of 201 trials starting from closed
rules. At a minimum of five the tree resolves the 51-rule `sextw` bucket
with one switch and at most two residual probes, using 101 references.
The DAG needs two switches and at most three probes, using 51 references.
These counts do not measure heap bytes.

The two-row tree is a reasonable candidate when the index is reused.
The one-split tree recovers much of the speedup with fewer switches.
The five recompiled variants took 3.99–4.22 s in Lean and 1.25–1.29 s
in native compilation, with identical object sizes of 1,142,272 bytes.
These single builds give little evidence of a compile-time difference.
The tree is built during index preparation.

To reproduce the comparison, run from the repository root.

```sh
Tools/benchmark-scoped-many --plans tree dag tree2 shallow tree1 --rounds 8
.lake/build/bin/bench-riscv-combines --stats
.lake/build/bin/bench-riscv-combines --prepare 201
```

## Sharing subtrees of the ordered tree

The earlier DAG shares a fallback that may run after a failed residual
probe. This experiment keeps the tree's single path to an ordered leaf.
It shares identical objects *after* compilation. A lookup performs the
same tests with or without sharing.

```lean
def sharedIndex := Many.compileMany combineRules { strategy := .shared }
```

The original switch stores its children behind a Lean function. Applying
Lean's sharing primitive directly to that index left those children
untouched. The two experimental strategies therefore use `Decision.packed`.
Both reuse the original tree builder, priority, budget and copy bound.

* `.explicit` stores a direct comparison and two children for a single
  shape, or a shape-to-slot map, dense array of children and default for
  a wider switch. The array can be traversed and edited in Lean.
* `.shared` additionally runs `ShareCommon.shareCommon'` on the finished
  index. Native code can merge structurally identical subtrees and
  candidate-list tails. This gives no guarantee of maximal sharing across
  distinct closures, table orderings or separately written equivalent
  predicates. Construction still incurs the cost of the unshared tree.

The proof in [Execution.Many](../Veir/PatternRewriter/Puddle/Execution/Many.lean)
shows that either switch representation selects the same compatible rows,
including missing shapes. Sharing is logically the identity. The existing
`interpret_eq`, `run_eq` and `apply_eq` therefore cover both strategies.
Only the benchmark uses unsafe pointer observations, to distinguish
physical sharing from logical counts.

### RISC-V measurements

Native medians in milliseconds for 80 samples per cell, with rotating
and reversed order on one CPU. The suite contains 31 modules. Each
synthetic input contains 256 repetitions. Every variant produced
byte-identical IR with the linearity check enabled. Preparation is a
separate median over 603 trials from closed rules, measured in µs.

| Strategy | Minimum | Suite | Pack | Extension hit | Extension miss | Prepare (µs) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Saved pre-experiment DAG | 5 | 0.8186 | 1.8136 | 0.8879 | 0.1497 | — |
| Current default DAG | 5 | 0.8301 | 1.8331 | 0.8969 | 0.1539 | 330 |
| DAG | 2 | 0.7896 | 1.8413 | 0.8952 | 0.1492 | 351 |
| Tree | 2 | 0.7499 | 1.8394 | 0.8424 | 0.1348 | 366 |
| Explicit children | 2 | 0.7496 | 1.8283 | 0.8307 | 0.1174 | 380 |
| Shared children | 2 | 0.7546 | 1.8284 | 0.8308 | 0.1173 | 496 |

The suite interquartile ranges overlap substantially. They were
0.7417–0.7606 ms for the tree, 0.7424–0.7597 for explicit children and
0.7433–0.7669 for shared children. The saved default DAG ran 1.4% faster
than the current default on this run. The default configuration stayed
unchanged, but the evaluator gained a constructor, borrowed arguments
and an inlined one-edge path. Small changes in either direction should
be treated cautiously.

A second run on the same CPU included the previous tree evaluator,
relinked with the two-row tree configuration. It used 120 samples per
cell and also included a separate experiment borrowing the list during
residual scanning. That change was dropped as it increased pack time.

| Strategy | Suite | Pack | Extension hit | Extension miss |
| --- | ---: | ---: | ---: | ---: |
| Saved pre-experiment DAG | 0.8149 | 1.8164 | 0.8831 | 0.1517 |
| Previous tree | 0.7590 | 1.8508 | 0.8424 | 0.1308 |
| Tree | 0.7520 | 1.8396 | 0.8373 | 0.1349 |
| Explicit children | 0.7459 | 1.8234 | 0.8277 | 0.1178 |
| Shared children | 0.7444 | 1.8332 | 0.8242 | 0.1169 |

The ordering of explicit and shared children flipped on the suite.
Both improved extension misses by about 10–11% over the previous tree.
The lookup layout accounts for the repeatable gain. Sharing alone
added about 116 µs of preparation with no clear throughput benefit.

| Physical objects, minimum 2 | Switches | Nonempty leaves | Empty leaves | Candidate list cells |
| --- | ---: | ---: | ---: | ---: |
| Explicit children | 103 | 263 | 33 | 409 |
| Shared children | 103 | 245 | 1 | 301 |
| Synthetic overlap, explicit | 8 | 12 | 3 | 16 |
| Synthetic overlap, shared | 6 | 8 | 1 | 8 |

No RISC-V switches merged. The 26% reduction in list cells measures
only those cells, not total heap usage. The four-row synthetic case in
`--stats` deliberately rejoins two wildcard rules on multiple paths.
It verifies that repeated switches can merge. The synthetic facts are
used only for construction and never executed.

Single builds of the four two-row variants took 4.10–4.91 s in Lean
and 1.26–1.37 s in native compilation. All four Combine objects were
1,142,272 bytes. Two paired single-threaded Lean builds of `Proofs.lean`
against the respective Combine modules swapped CPUs between runs.
The tree took 49.80 and 52.01 s, the shared version 52.27 and 50.13 s.
The ordering followed the CPU. There is no evidence of a proof-time win.

For RISC-V, prefer the ordinary tree for lower setup cost, or explicit
children for workloads heavy in extension misses. Reserve sharing for
indexes where the reduction in retained objects justifies preparation.
The production strategy remains the five-row DAG.

```sh
Tools/benchmark-scoped-many --plans dag tree2 explicit shared --rounds 8
.lake/build/bin/bench-riscv-combines --stats
.lake/build/bin/bench-riscv-combines --prepare 201
```
