# RISC-V combine performance

All measurements use the RISC-V combines from this repository. [Run the comparison](benchmark-puddle-riscv) from a checkout with the pre-migration commit in its Git history.

```sh
Tools/benchmark-puddle-riscv --rounds 40 --cpu 8 --samples /tmp/puddle.csv
```

Omit `--cpu 8` to use the system's default affinity. The tool emits medians and quartiles. Each CSV row gives the elapsed nanoseconds and the number of roots or corpus runs in that batch.

## Whole combine pass

Milliseconds per corpus, median [25th, 75th percentile]. All 166 registrations are enabled in their original priority order. The scoped representation exposes 193 individual alternatives.

| Backend | 31 combine tests | 111 pipeline inputs | 256 chained packs |
| --- | ---: | ---: | ---: |
| Original | 17.737 [17.287, 18.177] | 51.539 [50.782, 52.764] | 47.020 [45.968, 48.568] |
| Scoped sequential | 7.676 [7.436, 8.121] | 21.960 [21.496, 22.620] | 18.974 [18.056, 20.692] |
| Production DAG | 1.900 [1.828, 1.949] | 1.613 [1.568, 1.748] | 2.610 [2.256, 3.669] |
| Optimized index | 1.430 [1.366, 1.497] | 1.171 [1.137, 1.258] | 2.087 [1.763, 2.653] |
| Tree | 1.918 [1.829, 1.976] | 1.618 [1.521, 1.762] | 2.497 [2.102, 3.103] |
| Fused bytecode | 1.825 [1.717, 1.926] | 1.396 [1.267, 1.550] | 2.150 [1.825, 2.791] |

* The first corpus contains every module in [RISCVCombines](../Test/Passes/RISCVCombines) whose test invokes the combine pass. The inputs contain 379 RISC-V operations.
* The second uses tests invoking the repository's `riscv` pipeline. The harness runs that pipeline through cast reconciliation and saves the resulting modules before running the benchmark. The saved inputs contain 1,336 RISC-V operations. Only the combine pass is timed.
* The last is a generated stress test of the real high-byte pack rule. Each pack feeds the next pair of load addresses. It is a single module.

The driver reparses each module before each trial to give the pass exclusive ownership. The timer includes worklist traversal, dead-operation removal, matching and rewriting. It excludes file I/O, parsing, rule preparation, printing and later passes. All six runners produced identical generic printed IR on every input. These are tests and a stress case, not an application throughput estimate.

## Single-root microbenchmarks

Median ns per attempted full rewrite. Each hit includes replacement, insertion or erasure and worklist updates. Inputs are individual operations from real combine tests. Each batch reuses the same immutable starting context, so the absolute cost of mutating it can differ from the whole pass.

### Only the relevant rule enabled

Each multi-pattern compiler receives a singleton list. The last row tests an LBU root against the high-byte pack rule.

| Root | Original | Scoped sequential | Production DAG | Optimized index |
| --- | ---: | ---: | ---: | ---: |
| Add immediate | 3,427.3 | 2,168.3 | 3,301.0 | 2,489.3 |
| Pack low | 4,387.2 | 2,393.1 | 3,666.3 | 2,785.6 |
| Pack high | 5,453.8 | 2,843.8 | 4,831.7 | 3,476.3 |
| Redundant zextw | 2,028.3 | 1,146.9 | 1,501.4 | 1,243.3 |
| sextw of lw | 2,295.0 | 1,408.9 | 1,748.7 | 1,512.3 |
| li 0 to x0 | 2,774.9 | 1,904.9 | 2,853.0 | 2,033.5 |
| Immediate out of range | 577.7 | 102.6 | 115.4 | 118.3 |
| Wrong pack shift | 733.1 | 71.5 | 84.2 | 86.6 |
| Unmatched root opcode | 51.7 | 15.6 | 12.7 | 12.9 |

### All rules enabled

These measurements include finding the matching rule or rejecting the root. Pack low and high are near the start of the sequential list. The zero-immediate conversion is last. A rejected immediate or pack still forces the sequential implementations to try the remaining groups.

| Root | Original | Scoped sequential | Production DAG | Optimized index |
| --- | ---: | ---: | ---: | ---: |
| Add immediate | 3,914.4 | 2,384.6 | 3,350.6 | 2,525.8 |
| Pack low | 4,427.2 | 2,455.2 | 3,726.4 | 2,901.6 |
| Pack high | 6,618.2 | 3,033.0 | 4,966.1 | 3,607.4 |
| Redundant zextw | 5,164.0 | 1,946.7 | 1,556.9 | 1,269.2 |
| sextw of lw | 13,654.6 | 5,289.5 | 1,974.5 | 1,622.2 |
| li 0 to x0 | 15,649.1 | 7,112.8 | 2,864.9 | 2,040.1 |
| Immediate out of range | 14,336.4 | 5,370.5 | 177.0 | 166.9 |
| Wrong pack shift | 14,912.1 | 5,410.1 | 218.9 | 222.2 |
| Unmatched root opcode | 12,533.4 | 5,109.3 | 13.1 | 13.1 |

## Implementations and checks

* **Original** uses the original builder, patterns and `fromLocalRewrite` compiler from `f9902484f`. The script verifies the interpreter and builder sources against that revision and puts the old compiler in a temporary benchmark module. Calling today's `Pattern.compile` would instead use the specialized compiler on root-first patterns.
* **Scoped sequential** compiles each alternative with `PatternDef.compile` and preserves the old nested greedy groups. The [Lean harness](BenchPuddleRISCV.lean) materializes the compiled patterns before selecting their rewrite functions.
* **Production DAG** runs `RISCV.Combine.run` with `Many.compileMany` and `minRows = 5`. **Optimized index** uses `Optimized.compile`, including dense opcode dispatch, direct forwarding, prepared creation and application. **Tree** uses the same cutoff as production. **Fused bytecode** enables precompiled creation.
* Runtime trials used release builds on AMD EPYC, Linux, Lean 4.37.0-rc1, pinned to CPU 8. Each case had one warmup and 40 timed batches, reversing the order on alternate rounds. Each microbenchmark round includes all nine roots in both modes, with the order of the modes swapped every two rounds. Hit batches had 3,000 attempts and miss batches 6,000. All micro cases checked action flags and generic printed IR before timing. Full-pass trials used `LEAN_ABORT_ON_NONLINEAR=1`. The time for an opcode miss includes loop overhead.
* Output equality on the selected examples is an empirical check across the historical migration. The scoped backends also have Lean equivalence theorems relating them to their own lowered rules.

## Build and proof cost

Build times were measured separately from the runtime script. One fresh build per source version with cached dependencies, using `lean -j1 --tstack=400000` with olean, ilean and C output. The original and current builds ran concurrently on different pinned cores. The original build restored the original Execution module and both RISC-V source files. The two scoped execution strategies use the same rule definitions and validity proofs. These times exclude compilation of generic backend libraries.

| Phase | Original | Current scoped |
| --- | ---: | ---: |
| Combine.lean, Lean | 9.42 s | 9.31 s |
| Combine.c, native compilation | 59.73 s | 2.14 s |
| Proofs.lean, Lean | 279.17 s | 100.70 s |
| Proofs.lean, peak resident memory | 3,640 MiB | 1,377 MiB |

Native compilation used `leanc -O3 -DNDEBUG -c` on the rule definitions only. Proof time includes elaboration, tactics, kernel checking and C generation. The proof files also differ in how they share the low-word proofs. The runtime backend alone does not account for this difference.
