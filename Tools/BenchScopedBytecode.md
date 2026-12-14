# Flat matching bytecode

The [bytecode compiler](../Veir/PatternRewriter/Puddle/Conversion/ScopedToBytecode.lean)
and [optimized tree](../Veir/PatternRewriter/Puddle/Execution/Optimized.lean)
are opt-in alternatives to [the production index](BenchScopedMany.md).
All three now have proofs of equality with the ordered Puddle interpreter.
The first two sets of measurements below describe earlier prototypes.
See [the verified implementation](#the-verified-implementation) for the
current proof boundary, implementation changes and measurements.

Choose a stage when preparing a reusable program.

```lean
open Veir.Puddle Veir.Puddle.Scoped

def prepareVM (ps : List PatternDef) :=
  Bytecode.compile ps { stage := .fused }
```

The resulting `Code` has `interpret`, `run` and `applyInContext` entry points.
Use `import all` on `Veir.PatternRewriter.Puddle.IR.Bytecode.Code` and
`Veir.PatternRewriter.Puddle.IR.Bytecode.Basic` to inspect `roots` and `instructions`. The compiler emits successors first. Index zero
is failure and each jump goes to a smaller index. The tail-recursive VM
trusts the compiler to maintain that invariant. Editing instructions by
hand can break termination, register bounds or matching semantics.

## What changed between the original stages

1. **Flat jumps** (`.flat`). A root opcode selects a program counter.
   A single-key test or multiway switch jumps to a more specific group.
   A probe runs the existing executable and jumps to an explicit failure
   address on rejection. Identical rule and continuation pairs share code.
2. **Shared registers** (`.registers`). Register zero contains the root.
   A successful switch saves a producer pointer and its immutable record.
   Subsequent switches start at the closest cached ancestor. A probe can
   reuse a producer without another IR lookup. It still checks the shape
   and builds a private capture array with the rule's original numbering.
3. **Compiled matching** (`.fused`). Each candidate is a basic block of
   checks with a failure target. Slot renumbering links value, type,
   operation and property reads directly to discriminator registers. This
   includes the projections that feed contextual checks and creation.
   A known producer needs no new lookup, result-index check, arity checks
   or capture copy. An opcode equality remains for the dependent property
   predicate. Unresolved loads and follows stay explicit structural steps
   in the block. There is no call to the original full matcher.
4. **Hybrid experiment** (`.hybrid`). If two rules in a root bucket have
   identical nonempty sequences of structural facts, use stage 3 for that
   bucket. Otherwise use the existing explicit tree. This simple heuristic
   chose the VM for 2 of 38 RISC-V buckets. It prepares rows to classify the
   rules and prepares the selected buckets again for the VM.

All three stages use the ordered tree's splitting policy, minimum of two
rows, depth eight and allowance of three extra leaf entries per input rule.
A rejected predicate or contextual check continues with the original
registers. Once the matcher succeeds, creation failure is fatal. Arbitrary
Lean predicates remain opaque. No attempt is made to compare closures
or assume equivalent guards across different rules.

In the RISC-V program the 103 switches yield 301 distinct flat probes.
The register stages need 329 candidate blocks because the same rule and
continuation may require different register layouts. Of the 103 switches,
24 read from an earlier producer. The fused blocks contain 308 uses of
cached producers and 1,186 other structural steps. These are static counts.

## Measurement

```sh
Tools/benchmark-scoped-bytecode --rounds 6 --overlap 1 8 32
```

The [driver](benchmark-scoped-bytecode) builds a single [native executable](BenchScopedBytecode.lean)
for all strategies. It compares generic printed IR byte for byte against
the production configuration before timing each workload. All variants
run with `LEAN_ABORT_ON_NONLINEAR=1`. Each timed application consumes a
freshly parsed input. Parsing, printing and index preparation are outside
the timer. The pass timer stops before the result is printed or discarded,
so use within-run comparisons with this harness. The previously published
separate-executable measurements used a different timing boundary.

Preparation is the median of 201 trials from closed rules. Pass times
are medians of 60 samples per cell on one pinned CPU, with a warmup per
process and rotating forward/reverse order. The suite uses the 193 rules
on 31 modules. Pack, extension hit and extension miss each use 256
repetitions with those same rules. The overlap workloads deliberately
replace the rule list. They repeat one four-producer rule with a failing
contextual guard N times before the real high-byte pack succeeds. They
measure repeated late rejection, not typical RISC-V rule frequencies.

## Original VM results

Pass times are in milliseconds. The production DAG uses a five-row cutoff.
Every other row uses two. Preparation time is in microseconds.

| Strategy | Suite | Pack | Extension hit | Extension miss | Prepare (µs) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Production DAG | 0.7536 | 1.7664 | 0.8624 | 0.1124 | 333 |
| DAG | 0.7219 | 1.7889 | 0.8539 | 0.1087 | 354 |
| Tree | 0.6977 | 1.7847 | 0.8268 | 0.0903 | 369 |
| Explicit tree | 0.6869 | 1.7652 | 0.8114 | 0.0835 | 380 |
| Shared tree | 0.6916 | 1.7636 | 0.8113 | 0.0847 | 492 |
| Flat jumps | 0.6968 | 1.7791 | 0.8354 | 0.0904 | 407 |
| Registers | 0.7142 | 1.7771 | 0.8496 | 0.0953 | 478 |
| Fused | 0.7108 | 1.7843 | 0.8158 | 0.0859 | 568 |
| Hybrid | 0.7087 | 1.7759 | 0.8214 | 0.0867 | 446 |

| Strategy | 1 rejection | 8 rejections | 32 rejections |
| --- | ---: | ---: | ---: |
| Production DAG | 1.7782 | 2.2175 | 3.4958 |
| DAG | 1.8216 | 2.2108 | 3.4879 |
| Tree | 1.8143 | 2.1949 | 3.4683 |
| Explicit tree | 1.7870 | 2.1648 | 3.4532 |
| Shared tree | 1.7925 | 2.1628 | 3.4517 |
| Flat jumps | 1.7993 | 2.1816 | 3.5011 |
| Registers | 1.7959 | 2.1405 | 3.3018 |
| Fused | 1.7785 | 2.0664 | 3.0104 |
| Hybrid | 1.7671 | 2.0691 | 3.0214 |

Relative to the explicit tree, stage 3 took 3.5% longer on the suite.
The suite interquartile ranges were 0.6797–0.6996 ms for the explicit
tree and 0.7058–0.7200 ms for stage 3. The flat VM was close to the
ordinary tree. Jump addresses by themselves gave little benefit.

Stage 3 saved 0.5%, 4.5% and 12.8% in the three overlap workloads.
With one rejection, the interquartile ranges overlap substantially.
With 32, they were 3.4383–3.4762 ms for the explicit tree and
2.9933–3.0347 ms for stage 3. The difference between the one- and
32-rejection medians estimates the incremental cost of each extra
failed candidate across 256 sites. It fell from roughly 210 ns per
candidate per site to 155 ns. That estimate assumes similar work
outside matching and approximately linear scaling between the endpoints.

The explicit tree is the stronger default for these RISC-V rules. The
fused blocks look useful for large groups of structurally indistinguishable
rules. The hybrid heuristic recovered most of that benefit, but added
setup and dispatch overhead to the suite.

## Checks and limits

The [unit tests](../UnitTest/Puddle/Conversion/ScopedToBytecode.lean) compare the four
experimental modes with the ordered Puddle interpreter for multiple
budgets, wildcard priority, contextual rejection, deep paths, creation
failure and multiple result indices. The pass benchmarks agreed on the
printed IR for every input. The later Lean proofs also cover inputs outside this suite.

The prototype originally returned the prepared contextual checker as a
bare function. Inspection of the generated C showed that Lean had moved
the checker construction into the per-match path. The `Finish` structure
keeps that work in preparation. Likewise the benchmark stores concrete
compiled programs in `Runner` to avoid accidentally rebuilding the index
on every module. Keep those boundaries when experimenting with inlining.

## Follow-up experiments on the merged matchers

The [optimized tree](../Veir/PatternRewriter/Puddle/Execution/Optimized.lean)
combines four independent changes to the explicit tree. To try it, import
`Veir.PatternRewriter.Puddle.Execution.Optimized` and prepare
`Optimized.compile ps` once in the namespace above. Use the returned
plan's `interpret`, `run` or `applyInContext`. To try precompiled creation
in the VM, use `Bytecode.compile ps {stage := .fused, precompileCreation := true}`.
The equivalence proofs for these paths are described below.

* [Creation](../Veir/PatternRewriter/Puddle/Execution/Optimized/Creation.lean)
  moves construction of the write sequence out of the successful match path.
  The usual `Execution.prepareBuild` calls `Fast.build` on every hit with
  nonempty creation. Here, preparation determines which old bindings the
  writes and replacement need, including outputs that may already be bound.
  On a hit we copy those inputs into a typed tuple so the old context can
  be released before mutation. Constant metadata and short operand vectors
  have direct readers. A final operation whose fresh results are returned
  in order can bypass intermediate bindings. Other operations use `Fast.write`.
  Very long creation programs deserve a separate scaling test. Deduplicating
  handle lists and resolving nested table projections can take quadratic
  time during preparation.
* [Application](../Veir/PatternRewriter/Puddle/Execution/Optimized/Apply.lean)
  keeps the old result count, compares the producer and result number to
  detect aliases, and replaces results directly. This avoids constructing
  the old result array and zipping the replacements with their indices.
  The single-result case also avoids the loop. The `@[noinline]` boundary
  matters. In an earlier version Lean delayed the read of the old count
  across the rewrite, retaining the original context during creation.
  The linearity check caught this. Passing the count to `commit` as an
  argument forces the read before the call.
* [Dispatch](../Veir/PatternRewriter/Puddle/Execution/Optimized/Dispatch.lean)
  indexes RISC-V opcodes by constructor number, checks arities, and tests
  small switches directly. Mixed dialects and ambiguous arities can use
  the generic shape table. The splitting policy and priority stay the same.
* [Scalar forwarding](../Veir/PatternRewriter/Puddle/Execution/Optimized/Forward.lean)
  skips capture arrays for 67 of the 193 rules. These have no contextual
  checks or creation, at most one producer, and a single existing SSA value
  as replacement. A producer test can run before independent type guards.
  This helped extension hits, with no clear gain on the suite in isolation.

We also tried changing split selection to reward paths that constrain
more rows per path step. It showed no consistent benefit and was dropped.

### Reproduction and measurements

```sh
taskset -c 20 Tools/benchmark-scoped-bytecode --rounds 6 \
  --plans production explicit dispatch creation commit scalar optimized fused fused-build \
  --overlap 8 32
```

Use an available CPU number on the host. The protocol is the same as
above. The table uses fresh baselines in the same binary. Times are
median milliseconds per workload except for preparation in microseconds.
The four rows between `explicit` and `optimized` each enable one change.
The last two rows isolate creation in the fused VM.

| Plan | Suite | Pack | Hit | Miss | 8 rejections | 32 rejections | Prepare (µs) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| production | 0.7646 | 1.8025 | 0.8824 | 0.1121 | 2.2623 | 3.5091 | 332.56 |
| explicit | 0.7008 | 1.8024 | 0.8272 | 0.0825 | 2.2093 | 3.4588 | 378.05 |
| dispatch | 0.6854 | 1.7869 | 0.7954 | 0.0769 | 2.2247 | 3.4688 | 370.83 |
| creation | 0.6310 | 1.5071 | 0.8194 | 0.0829 | 1.9165 | 3.1612 | 446.25 |
| commit | 0.6743 | 1.7537 | 0.7526 | 0.0821 | 2.1741 | 3.4095 | 376.07 |
| scalar | 0.7017 | 1.7899 | 0.7871 | 0.0818 | 2.2187 | 3.4716 | 376.53 |
| optimized | 0.5838 | 1.4361 | 0.6874 | 0.0730 | 1.8852 | 3.1210 | 442.81 |
| fused | 0.7241 | 1.8607 | 0.8181 | 0.0908 | 2.0935 | 3.0451 | 561.39 |
| fused-build | 0.6500 | 1.5168 | 0.8081 | 0.0884 | 1.8059 | 2.7458 | 686.56 |

The optimized tree used 16.7% less suite time than the explicit tree and
23.6% less than production. Suite interquartile ranges were 0.5778–0.5952 ms
for the optimized tree and 0.6965–0.7085 ms for the explicit tree. A second
run with 40 samples per cell for `explicit`, `optimized` and `fused-build`
gave suite medians of 0.7100, 0.5830 and 0.6531 ms. The fused VM with
precompiled creation remained fastest on 32 late rejections at 2.7494 ms.
All timed variants passed the printed IR comparison.

Preparing the optimized tree costs about 65 µs extra over the explicit
tree. That is recovered over one full suite pass, assuming the plan is
shared across modules. For one small input, preparation can dominate.
The overlap tests use different rule lists, so the preparation column
cannot be used to estimate their break-even point.

The five original optimization modules also had a one-time build cost. With warm
dependencies, one serial run of `lean -j1` emitting oleans and C took
1.98 s total. Compiling their C with `leanc -O3 -DNDEBUG -DLEAN_EXPORTING`
took another 0.95 s. The individual object files totaled 272 KiB. These
measurements include process startup. No rule definitions or validity
proofs were changed or re-timed for this experiment.

## The verified implementation

Import `Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode` and
`Veir.PatternRewriter.Puddle.Execution.Optimized` for the public theorems.
The proof statements share a common right-hand side with `Many`. For
example, a client can switch implementations for any list of rules.

```lean
open Veir Veir.Puddle Veir.Puddle.Scoped

example (ps : List PatternDef) (cfg : Bytecode.Config) (ctx : WfIRContext OpCode)
    (root : OperationPtr) (rounds : Nat) :
    (Bytecode.compile ps cfg).applyInContext ctx root rounds =
    (Optimized.compile ps).applyInContext ctx root rounds := by
  rw [Bytecode.apply_eq, Optimized.apply_eq]
```

Each of `Bytecode`, `Optimized`, `Optimized.Dispatch`, `Optimized.Creation`,
`Optimized.Forward` and `Optimized.Apply` exports three theorems.

* `interpret_eq` states equality with `Many.ordered (ps.map PatternDef.lower)`.
  It includes created operations, replacements, the resulting context and
  the difference between rejection and failure during creation.
* `run_eq` states equality with the greedy driver wrapping that interpreter.
  It includes the worklist and the previous action flag on a miss.
* `apply_eq` lifts this equality through the full pass. The VM and combined
  tree allow arbitrary round counts. The four isolated benchmark runners
  use their fixed ten rounds.

The VM theorem quantifies over every stage, split threshold, depth, copy
budget and creation option. The [benchmark module](BenchScopedBytecode.lean)
also instantiates the public results as `optimized_combine_eq` and
`bytecode_combine_eq` for `RISCV.Combine.run`. The 18 generic statements
were checked with `#print axioms`. Each depends only on `propext`,
`Classical.choice` and `Quot.sound`. Both concrete RISC-V instantiations
have exactly the same axiom set as `RISCV.Combine.run_eq`, including its
27 existing native `bv_decide` dependencies.

These are proofs about compilation and execution. Existing assumptions
and semantic obligations of the individual rules and the full IR
refinement argument remain unchanged. See the [production correctness
boundary](BenchScopedMany.md#correctness-boundary). A hand-edited bytecode
array is outside the theorem. The VM uses Lean's `partial_fixpoint`
equations. The proof reasons about execution from emitted entry points,
without claiming termination on arbitrary instruction arrays.

### How the proofs fit together

* [Dispatch](../Veir/PatternRewriter/Puddle/Execution/Optimized/Dispatch.lean)
  checks that each key round-trips through its RISC-V arity table before
  using direct indexing. [Forwarding](../Veir/PatternRewriter/Puddle/Execution/Optimized/Forward.lean)
  checks the slots touched by each predicate before moving a producer test.
  Its proof establishes both acceptance and the interpreted result because
  the specialized matcher changes the type of captures.
* [Creation](../Veir/PatternRewriter/Puddle/Execution/Optimized/Creation.lean)
  tracks agreement on the handles read or bound by remaining writes.
  The direct terminal case proves that binding and reading back fresh,
  distinct results in order returns exactly the enumerated result pointers,
  including for zero and multiple results.
  [Application](../Veir/PatternRewriter/Puddle/Execution/Optimized/Apply.lean)
  proves the alias check equivalent to membership in the old result array
  and the indexed replacement loop equivalent to the original zip.
* [Path](../Veir/PatternRewriter/Puddle/IR/Bytecode/Path.lean) tracks
  producer identity and shape. Both register modes can reuse a producer
  when both the path and the shape match. [Block](../Veir/PatternRewriter/Puddle/Conversion/ScopedToBytecode/Block.lean)
  simulates each logical slot with a physical register and checks slot bounds
  at preparation. If renumbering is inapplicable the private capture
  implementation remains available. [Post](../Veir/PatternRewriter/Puddle/Conversion/ScopedToBytecode/Post.lean)
  transfers agreement to contextual checks and both creation compilers.
  [Item](../Veir/PatternRewriter/Puddle/Conversion/ScopedToBytecode/Item.lean) combines
  these results for one candidate.
* [Jump](../Veir/PatternRewriter/Puddle/Conversion/ScopedToBytecode/Jump.lean) proves
  the behavior of each emitted suffix in every memory extending it.
  [Groups](../Veir/PatternRewriter/Puddle/Conversion/ScopedToBytecode/Groups.lean) and
  [Branch](../Veir/PatternRewriter/Puddle/Conversion/ScopedToBytecode/Branch.lean)
  prove that the selected bucket retains the first match. The top-level
  compiler combines root buckets, including the hybrid tree fallback.

### Measurements after verification

```sh
taskset -c 20 Tools/benchmark-scoped-bytecode --rounds 4 \
  --plans production explicit optimized flat registers fused hybrid fused-build \
  dispatch creation commit scalar --overlap 8 32
```

These are within-run medians of 40 samples in milliseconds, with separate
preparation medians in microseconds. The driver checked the printed IR of
all 12 variants against production before timing.

| Plan | Suite | Pack | Hit | Miss | 8 rejections | 32 rejections | Prepare (µs) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| production | 0.7638 | 1.7374 | 0.8667 | 0.1102 | 2.2009 | 3.4659 | 329.99 |
| explicit | 0.6953 | 1.7471 | 0.8177 | 0.0845 | 2.1547 | 3.4090 | 377.08 |
| optimized | 0.5740 | 1.3916 | 0.6635 | 0.0733 | 1.8340 | 3.0704 | 453.25 |
| flat | 0.7099 | 1.7748 | 0.8413 | 0.0866 | 2.1977 | 3.4964 | 421.24 |
| registers | 0.7285 | 1.7669 | 0.8405 | 0.0968 | 2.1325 | 3.2493 | 628.16 |
| fused | 0.7349 | 1.7832 | 0.8308 | 0.0897 | 2.0970 | 3.0826 | 781.31 |
| hybrid | 0.7154 | 1.7697 | 0.8280 | 0.0894 | 2.0989 | 3.0990 | 450.26 |
| fused-build | 0.6599 | 1.4602 | 0.8156 | 0.0911 | 1.7908 | 2.7848 | 990.36 |
| dispatch | 0.6788 | 1.7416 | 0.8023 | 0.0767 | 2.1809 | 3.4378 | 377.11 |
| creation | 0.6231 | 1.4417 | 0.8081 | 0.0806 | 1.8589 | 3.0984 | 452.37 |
| commit | 0.6660 | 1.7031 | 0.7449 | 0.0812 | 2.1067 | 3.3500 | 376.35 |
| scalar | 0.6848 | 1.7455 | 0.7620 | 0.0886 | 2.1610 | 3.3983 | 382.28 |

The verified tree used 24.9% less suite time than production and 17.4%
less than the explicit tree. It costs about 76 µs more to prepare than
the explicit tree. The faster fused creation path still wins on repeated
late failures. It also has the highest setup cost. The verified assembler
uses the full register layout when sharing a suffix, whereas the earlier
prototype compared only the referenced slots and live depth. This
increased the RISC-V register and fused programs from 329 to 409 candidate
blocks. There are still 103 switches, including 24 using cached ancestors.

One intermediate version rebuilt the prepared continuation after each
successful structural match. Inspecting the generated C showed a call to
`postForPlan` inside the matcher. The non-inlined `mkAttempt` now takes
the prepared continuation as an argument. This restored the intended
execution cost without changing its logical behavior.
