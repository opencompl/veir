# LLVM-to-GMIR scoped Puddle benchmark

The baseline is `99dc9580`, which includes the LLVM-to-GMIR proofs from
[#2270](https://github.com/opencompl/veir/pull/2270). It already compiles
each original Puddle rule with the single-pattern compiler. The port closes
all 59 rules with the scoped builders and uses one opcode index with the
`.tree` strategy. The tree uses `Many.compileFused` to prepare a worklist update
for each leaf rule. GEP normalization still runs as a handwritten rule.

## In-place lowering

The LLVM-to-GMIR tree uses `RootIndex.runInPlace`. When a rule creates one
operation with the same operands in the same order and the same single
result type, the executor can keep the root and its use lists. It takes the
new opcode and properties from that rule and resets the attribute dictionary
as a fresh allocation would. The root must be attached, have no regions or
successors, and have no self-use. Other cases use the existing executor.

`Many.inPlace_correct` proves a local step against the ordered rules. The
in-place case requires a successful reference creation and replacement by
its sole result. The proof specifies the entire updated IR, including
unchanged links and IDs. `OperationPtr.retag_wellFormed` establishes structural
well-formedness. These statements allow the in-place and allocating drivers
to assign different IDs and do not establish whole-pass equivalence.

Median native times in milliseconds on CPU 4 compare the dense tree with
fresh allocation against the in-place version. The rewrite columns cover
`RewritePattern.applyToFunctions` alone over 60 trials per variant in one
binary. The full-pass columns cover 50 trials per binary with preprocessing
and final DCE. All 31 inputs agreed up to numeric SSA names.

| Workload | Rewrite before | Rewrite after | Speedup | Pass before | Pass after | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 29 test modules | 0.554 | 0.435 | 1.27× | 1.047 | 0.926 | 1.13× |
| Arithmetic chain | 4.649 | 2.633 | 1.77× | 5.429 | 3.414 | 1.59× |
| Count chain | 3.891 | 2.440 | 1.59× | 4.644 | 3.190 | 1.46× |

## Dense root dispatch

The pass now uses `Many.Fused.toDense` to turn the compiled hash map into
an array with 97 slots. The 53 occupied slots hold the same decision trees.
Slot zero handles `builtin.unrealized_conversion_cast`. LLVM operations
use `ctorIdx + 1`. A hole, an out-of-range index or an unrelated dialect
immediately misses. Other clients with unmapped rule roots keep the general
index. Lean proves that both representations select the same rewrite.

The table gives median full-pass times in milliseconds over 80 trials per
binary and workload on each pinned CPU. The only change was root dispatch.
Both binaries produced identical printed IR on all 31 benchmark inputs.

| Workload | Hash, CPU 4 | Array, CPU 4 | Hash, CPU 12 | Array, CPU 12 |
| --- | ---: | ---: | ---: | ---: |
| 29 test modules | 1.075 | 1.063 | 1.072 | 1.065 |
| Arithmetic chain | 5.543 | 5.378 | 5.543 | 5.342 |
| Count chain | 4.787 | 4.573 | 4.792 | 4.570 |

The following comparisons of the executor, proofs and tree strategies
predate this change and use hash-based root dispatch.

## Full pass

Median elapsed time on an AMD EPYC Linux VM with Lean 4.37.0-rc1. Each row
compares two native binaries in the same run. Speedup is baseline time
divided by the time for the fused tree.

| Workload | Baseline | Baseline ms | Fused tree ms | Speedup |
| --- | --- | ---: | ---: | ---: |
| 29 test modules | Original | 1.630 | 1.051 | 1.55× |
| 2,000 dependent integer operations | Original | 11.628 | 5.494 | 2.12× |
| 2,000 alternating count operations | Original | 12.043 | 4.751 | 2.53× |
| 29 test modules | Previous scoped tree | 1.273 | 1.079 | 1.18× |
| 2,000 dependent integer operations | Previous scoped tree | 7.801 | 5.488 | 1.42× |
| 2,000 alternating count operations | Previous scoped tree | 6.643 | 4.707 | 1.41× |

The last three rows isolate the executor change. The scoped rules, tree
configuration and handwritten GEP path stayed the same. The previous tree
ran the selected rule through `fromLocalRewrite`. The new executor forwards
an existing value directly or inserts a sequence ending in a single
producer. Other replacement shapes use the general executor. Lean proves
`Many.fused_eq` for every configuration, including the DAG.

The current benchmark compares generic printed IR on all 31 inputs before
timing. It consistently renumbers numeric SSA names while preserving quoted
strings, use identity and result indices. The index is built once outside the timer and retains both
the reference and specialized rewrites. The benchmark parses fresh modules
outside the timer and runs the full
pass including preprocessing and final DCE. The test corpus includes the
split modules in `Test/Passes/LLVMToGMIR`. The arithmetic chain cycles through
add, xor, mul and sub. A second chain alternates `ctlz` and `cttz`, switching
`is_zero_poison` every two operations. The benchmark requires 500 occurrences
of each of the four target opcodes. These workloads measure pass time on small examples
and a rewrite-heavy function. Whole compiler pipelines can show different gains.

In a separate comparison, running just the pass on all 57 MLIR files
that invoke it gave identical exit status, printed IR and diagnostics.

Each pair ran 50 timed trials per version and workload on CPU 4. Each
round ran the baseline, candidate, candidate and baseline in order, with
one warmup and five measurements per process. The interquartile ranges
on the test modules were 1.623–1.645 and 1.041–1.060 ms against the original,
and 1.259–1.301 and 1.068–1.093 ms against the previous tree.

RISC-V combines kept its usual DAG and general executor. The shared leaf
representation changed, so we also checked 31 combine inputs. The printed
IR was identical and medians were 0.805 and 0.804 ms over 50 trials each.

## Where the time went

A separate native experiment timed just `RewritePattern.applyToFunctions`
on CPU 12. It used the same tree settings and GEP handling in all four
variants. The table gives cumulative changes to the executor and median
rewrite times in milliseconds over 40 trials. All four printed identical IR.

| Executor | Test modules | Arithmetic | Count |
| --- | ---: | ---: | ---: |
| General tree | 0.751 | 7.110 | 6.038 |
| Direct worklist update | 0.735 | 6.832 | 5.731 |
| Also precompile creation and enable direct forwarding | 0.596 | 5.489 | 4.522 |
| Also use single-pattern insertion and replacement | 0.564 | 4.729 | 4.009 |

On the test modules, preprocessing took about 0.47 ms and final DCE
about 0.05 ms across all variants. That leaves roughly 60% of the old
pass time for the rewrite optimization to improve. The synthetic chains
spend about 90% of their time in rewriting.

## Lean compilation

| Module | Original | Scoped with fused tree | Speedup |
| --- | ---: | ---: | ---: |
| `LLVMToGMIR/Proofs.lean`, one thread | 68.258 s | 28.839 s | 2.37× |
| `LLVMToGMIR/Proofs.lean`, 32 threads | 21.571 s | 14.942 s | 1.44× |
| `LLVMToGMIR.lean`, one thread | 3.253 s | 3.448 s | 0.94× |

The original measurements are from the initial port. The earlier scoped
proof builds took 30.147 s and 14.892 s respectively. The executor change
leaves the semantic proofs unchanged. Their speedup comes from the scoped
port, which discharges the static check after the semantic proof so that
Lean can work on independent proofs in parallel.

All 55 validity theorems have the same axiom lists as before.
`Proofs.olean.private` shrank from 45.1 to 24.3 MiB with the scoped port.
Both versions leave stores, static allocas and the two byte shifts without
validity proofs.

Each compilation median covers three fresh Lean processes with cached
dependencies, including imports, elaboration, tactics, kernel checking and
C generation. Native compilation and linking are excluded. The proof times
cover the full module, including shared lemmas. Some trials shared the VM
with other builds.

## Merged matcher comparison

`Many.compileMany` groups 59 rules under 53 root opcodes. Six have two
alternatives each, distinguished by types or properties. The default DAG
tries a choice between two leaves for each pair. The tree keeps both rules
in priority order in a single leaf. The only rule that inspects a producer
is the cast round trip, which already has its own root opcode.

Before specializing the executor, we measured 80 trials per version on
each CPU with the same inputs and trial order as above. The table shows
median pass times in milliseconds. Both versions produced
identical printed IR on all 31 inputs.

| Workload | DAG, CPU 4 | Tree, CPU 4 | DAG, CPU 12 | Tree, CPU 12 |
| --- | ---: | ---: | ---: | ---: |
| Test corpus | 1.249 | 1.232 | 1.252 | 1.231 |
| Arithmetic chain | 7.858 | 7.699 | 7.868 | 7.714 |
| Count chain | 6.776 | 6.610 | 6.829 | 6.644 |

The tree had the lower median in both runs. The arithmetic chain uses
only single-rule opcodes and also improved by about 2%, so binary layout
or other effects may account for part of the small difference.

With the fused executor, a separate 60-trial comparison on CPU 12 put
the tree and DAG within 1.1% on all three workloads. The tree retained a
small lead. The root opcode distribution leaves little scope for deeper
dispatch to distinguish these strategies.

To repeat the comparison with the current executor, set `loweringConfig` in `Veir/Passes/LLVMToGMIR.lean`
to `{ strategy := .dag }`, run the benchmark with `--save /tmp/gmir-dag-ref`,
then restore `.tree` and run with `--baseline /tmp/gmir-dag-ref --rounds 8`.

## Reproduce

For the full-pass in-place comparison, change only the call in
`LLVMToGMIR.rewrite` from `loweringIndex.runInPlace` to `loweringIndex.run`.
Save that build, restore the call and run the paired comparison.

```sh
Tools/benchmark-llvm-to-gmir --save /tmp/gmir-dense-ref --rounds 1
# Restore loweringIndex.runInPlace before running the next command.
taskset -c 4 Tools/benchmark-llvm-to-gmir --baseline /tmp/gmir-dense-ref --rounds 5
```

For the historical dispatch and general tree comparisons below, use
`loweringIndex.run` and omit the theorem `LLVMToGMIR.inPlace_correct`,
which specializes the in-place driver to the dense tree.

To isolate root dispatch, temporarily remove `.toDense ⟨rootSlot, rootCode,
rootCode_slot⟩` from `loweringIndex` and `Many.Fused.toDense_eq` from
the proof of `compile_eq` in `Veir/Passes/LLVMToGMIR.lean`. Save that binary
with `Tools/benchmark-llvm-to-gmir --save /tmp/gmir-hash-ref --rounds 1`.
Restore the two lines, then run the paired comparison.

```sh
taskset -c 4 Tools/benchmark-llvm-to-gmir --baseline /tmp/gmir-hash-ref --rounds 8
taskset -c 12 Tools/benchmark-llvm-to-gmir --baseline /tmp/gmir-hash-ref --rounds 8
```

For a general tree baseline, start from the hash-based version and replace
`Many.compileFused` and `Many.fused_eq` in `Veir/Passes/LLVMToGMIR.lean`
with `Many.compileMany` and `Many.run_eq`. Run the benchmark with
`--save /tmp/gmir-tree-ref --rounds 1`. Restore the fused versions and
run with `--baseline /tmp/gmir-tree-ref --rounds 5`.

Copy `Tools/BenchLLVMToGMIR.lean` and `Tools/benchmark-llvm-to-gmir` to the
same paths in a checkout of `99dc9580`. From that checkout, save the binaries
to a new directory and measure compilation.

```sh
Tools/benchmark-llvm-to-gmir --save /tmp/llvm-to-gmir-reference --rounds 1
Tools/benchmark-llvm-to-gmir --compile
Tools/benchmark-llvm-to-gmir --compile --jobs 32
```

In the scoped checkout, use the saved binaries. The comparison runs both
versions on the scoped checkout's inputs, including the GEP regression test.

```sh
Tools/benchmark-llvm-to-gmir --baseline /tmp/llvm-to-gmir-reference --rounds 5
Tools/benchmark-llvm-to-gmir --compile
Tools/benchmark-llvm-to-gmir --compile --jobs 32
```

On Linux, prefix the runtime and single-thread commands with `taskset -c 4`
to use CPU 4 as in this run, or choose an available CPU.
