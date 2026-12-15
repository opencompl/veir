# Compiling many scoped Puddle rules

This experiment starts from the scoped RISC-V pass at `fa85d5547`. That pass
already used the direct executor for each pattern. The baseline here is the
sequential greedy combination of those executables. See the [previous
experiment](BenchRISCVCombines.md) for the older Puddle interpreter.

## What changed

[Combine.lean](../Veir/Passes/RISCVCombines/Combine.lean) keeps the 166
registrations as ordered groups of 193 closed `PatternDef` values. The
source order, individual builders and validity statements are unchanged.
Flattening the groups before compilation exposes overlap across group
boundaries. There is one index per pass, reused across operations and modules.

The compiler in [ScopedMany.lean](../Veir/PatternRewriter/Puddle/ScopedMany.lean)
runs after elaboration. A client can transform the scoped patterns in Lean
and compile the changed list. For example, inside the scoped program namespace,

```lean
def selectRules (rules : List PatternDef) (keep : PatternDef → Bool) :=
  Many.compileMany (rules.filter keep) { budget := 8, minRows := 5 }
```

For lower-level experiments, `Many.prepare` produces an executable plus a
list of necessary facts. `Many.index` builds a table from rows. Look up an
opcode in the table, then traverse the `Decision` constructors. A switch
exposes its path and all explicit case keys, and its branch function gives
the corresponding subtree. The [unit tests](../UnitTest/ScopedMany.lean)
include a traversal. The equivalence theorem covers the compiler's own
facts. A custom transformation that introduces fresh filters needs to
establish that they cannot discard a match.

### The three stages

1. **Root index.** Group by root opcode, preserving priority within each
   bucket. There are 38 buckets. A missing opcode immediately returns the
   unchanged rewriter. With `budget := 0`, a bucket is a linear scan.
2. **Producer discrimination.** Recover operand paths from the optimized
   structural instructions shared with [the single-rule
   compiler](../Veir/PatternRewriter/Puddle/ScopedExecution.lean). Each edge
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
