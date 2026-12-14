# RISC-V combine migration

> **Later work.** The pass now compiles all 193 alternatives into a shared decision graph. See the [multi-rule implementation and measurements](BenchScopedMany.md) for the current execution path, proof boundary and benchmarks. The material below records the preceding single-rule design.

The comparison uses Puddle at `f9902484f` as the baseline and the scoped Lean
`do` frontend with direct execution as the candidate. Both register the same
166 entries in the same order. Each run uses Lean 4.37.0-rc1 on an AMD EPYC
Linux VM. Timings are specific to this machine and workload.

## Initial migration, before sharing low-word proofs

| Stage | Original | Scoped |
| --- | ---: | ---: |
| Combine.lean, Lean | 16.71 s | 25.09 s |
| Combine.lean, native | 81.28 s | 90.03 s |
| Proofs.lean, Lean | 462.14 s | 220.27 s |
| Proofs.lean, native | 93.30 s | 86.20 s |
| Both modules, Lean | 478.85 s | 245.36 s |
| Both modules, Lean + native | 653.43 s | 421.58 s |
| Peak RSS | 3,626.77 MiB | 1,459.46 MiB |
| Proofs.olean.private size | 82.18 MiB | 23.95 MiB |

These are wall times from one fresh serial rebuild per version, with imported
dependencies cached. Each Lean invocation used `-j1 --tstack=400000` and emitted
olean, ilean and C files. The proof-module time includes imports, elaboration,
tactics, kernel checking and C generation. Native compilation used
`leanc -O3 -DNDEBUG -c`. Total time excludes linking and rebuilding imported
libraries. Peak RSS is the maximum for an individual compiler process.
Other independent builds ran on the VM during some of these measurements.

The rules cost more to compile. Concrete instances now include the check that
the reified rule is well scoped. This measurement includes all changes to
the definitions and does not isolate the check's cost.

### Where proof time goes

A separate single run timed the following declarations with Lean `#time`,
`Elab.async false` and imports excluded. The declarations ran in table order
in one fresh process per version. These numbers illustrate variation across
rules and should not be added to the module times.

| Declaration | Original | Scoped |
| --- | ---: | ---: |
| `matchLbu_byte` | — | 261 ms |
| `matchLi_facts` | — | 126 ms |
| `right_identity_zero_add_valid` | 2,908 ms | 534 ms |
| `add_li_to_addi_valid` | 2,383 ms | 2,164 ms |
| `add_li_to_addi_commuted_valid` | 1,871 ms | 690 ms |
| `packh_low_bytes_valid` | 7,666 ms | 1,252 ms |
| `packh_high_bytes_valid` | 13,527 ms | 9,379 ms |

### Sharing the low-word proofs

The current proof file uses one `WordConsumer.drop` simulation for all 66
cases. Two producer lemmas show that `zextw` and `sextw` preserve the low word.
Each of 22 consumers has one fact. For a binary instruction the fact covers
both operands. Each concrete rule still checks its structure and instantiates
the simulation. The separate registration check in `Combine.lean` is unchanged.

| Measurement | Individual scoped proofs | Shared scoped proofs |
| --- | ---: | ---: |
| 66 low-word cases, including supporting declarations | 75.18 s | 30.47 s |
| Entire Proofs.lean, Lean | 220.27 s | 186.66 s |
| Proofs.lean peak RSS | 1,459.46 MiB | 1,446.39 MiB |
| Proofs.olean.private size | 23.95 MiB | 21.36 MiB |

Run `Tools/benchmark-riscv-combines --word-proofs` to compare the same 66
statements in fresh processes. The separate version uses `proveCombineValid`
on each rule. The shared version includes the definitions, tactics and
supporting theorems. The benchmark sums Lean `#time` results with asynchronous
elaboration disabled. In one additional run, the three `zextw` second-operand
shift proofs took 452 ms, 442 ms and 436 ms for `sllw`, `srlw` and `sraw`
respectively, excluding the shared declarations.

The whole proof module took 15% less time to check than the initial
scoped version and 60% less than the original Puddle version. These are
single runs with the same Lean flags as above. No executable rule changed
during the proof optimization.

## Greedy pass runtime

Each time covers one complete `RISCV.Combine.run` over the indicated input
or corpus, with fresh IR. Parsing, verification, printing and process startup
are outside the timer. There is one warmup per process, then five trials.
Three rounds of original, scoped, scoped, original give 30 samples per version
per workload. The table reports median milliseconds and interquartile ranges.
Both binaries used the same CPU affinity.

| Workload | Original (ms) | Scoped (ms) | Speedup |
| --- | ---: | ---: | ---: |
| 31 test modules | 30.307 (30.118–30.643) | 25.056 (24.260–26.667) | 1.21× |
| 16 chained packs | 4.820 (4.778–4.878) | 4.243 (4.141–4.363) | 1.14× |
| 64 chained packs | 19.318 (14.598–20.875) | 16.834 (16.585–17.130) | 1.15× |
| 256 chained packs | 85.917 (84.347–91.606) | 75.593 (74.134–79.102) | 1.14× |

The corpus includes every file in `Test/Passes/RISCVCombines` that runs
`riscv-combine`. The remaining file tests a different pass. Each generated
chain stage uses two loads, two shifts and an OR. The result feeds both loads
in the next stage. Each successful rewrite creates a `packh` and a shift.
The largest case starts with 1,280 RISC-V operations. All outputs were
byte-identical under `veir-opt -p=riscv-combine` before DCE, with
`LEAN_ABORT_ON_NONLINEAR=1`. Each chain produced the expected number of packs.

The full-pass test caught a shared-context mutation that isolated matcher
benchmarks missed. When a rewrite creates operations, the direct executor
now resolves the required input projections before mutating the IR. This
adds work on successful creation. Forwarding skips that step.

## Reuse and proof scope

| Nonblank, non-comment lines | Original | Initial scoped | Shared scoped |
| --- | ---: | ---: | ---: |
| Combine.lean | 783 | 654 | 654 |
| Proofs.lean | 606 | 648 | 725 |
| Total | 1,389 | 1,302 | 1,379 |

There are still 23 pattern definitions and 187 named validity theorems.
Explicit `lbu` matcher bodies fell from four to one, and `li` bodies from four
to two. Add-zero needs a shared type constraint and retains its own zero match.
Sharing the low-word proofs adds 77 lines to the initial scoped proof file.

After proving the two `Accepted` lemmas, the file marks both matchers locally
irreducible. Five byte and four pack proofs use `matchLbu_byte`, and ten
immediate proofs use `matchLi_facts`. They do not unfold either matcher.
Ordinary builder combinators such as `register` and `matchBitwiseOperand`
still reduce during proof preparation.

`compile_eq` connects direct execution of each checked rule to its own
Puddle lowering, for which the proof states `CTree.Pattern.Valid`. The
old-to-new pass comparison is empirical. The six existing `x0` extension
rules still assume the zero-register invariant. An axiom audit found no
dependency on those six declarations or `sorryAx` in the 187 theorems.
The proofs retain the project's existing CTree and native decision procedure
dependencies. The separate verification preservation axiom in
`CTreeVerificationPreservation.lean` is unchanged.

## Reproducing the comparison

Use a checkout of the baseline with the two new benchmark files copied into
`Tools/`. Pick an unused directory for the saved executables.

```sh
Tools/benchmark-riscv-combines --compile
Tools/benchmark-riscv-combines --save /tmp/puddle-reference
```

In the migrated checkout, use the same toolchain and select an available
CPU for the runtime tests. CPU 14 was used here.

```sh
Tools/benchmark-riscv-combines --compile
taskset -c 14 Tools/benchmark-riscv-combines --baseline /tmp/puddle-reference
for n in 16 64 256; do
  taskset -c 14 Tools/benchmark-riscv-combines --baseline /tmp/puddle-reference --pack-chain "$n"
done
```
