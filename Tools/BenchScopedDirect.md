# Direct compilation of scoped checks and creation

Import [Execution.Rewrite](../Veir/PatternRewriter/Puddle/Execution/Rewrite.lean)
to use `p.compile.run`. The reference semantics are `p.lower.interpret`.
`Scoped.Pattern.compile_eq` and `PatternDef.compile_eq` establish equality of the
full rewrites for all scoped rules.

## Design

The [direct compiler](../Veir/PatternRewriter/Puddle/Execution/Direct.lean)
lowers just the graph and uses the optimized structural instructions.
A typed environment tracks the matched graph, inspection
outputs and newly created results. A graph subtree keeps its original handles
until a reference selects a leaf. Eagerly expanding all exported bindings made
preparation expensive even when a rule needed just one value.

* `checks` follows the scoped syntax in source order. An inspection extends the
  captures. A guard reuses them. `Back` distinguishes these two cases so that
  a guard does not wrap every existing reader in another closure.
* `build` resolves operands, metadata and replacement references at preparation
  time. Each `Arg` describes what to save from a match and how to combine it
  with earlier creation results. The matcher extracts those inputs before the
  first IR mutation. The writer never receives the old matching context.
  A repeated input can be saved more than once.
* Missing graph origins reject a candidate. Failure of a native function
  during creation remains a rewrite failure. The existing `Executable.run`
  handles insertion, use lists, worklist updates and erasure.

## Correctness

[Execution.DirectProof](../Veir/PatternRewriter/Puddle/Execution/DirectProof.lean)
compares the compiled readers with the reference assignment after each
binding. A successful graph match supplies all exported bindings and leaves
the remaining handles fresh. Consequently a missing reader can only reject
a rule that would also fail to match in the reference interpreter. The proof
requires no connectivity assumption.

```lean
example (p : PatternDef) :
    p.compile.run = RewritePattern.fromLocalRewrite p.lower.interpret :=
  p.compile_eq
```

The later single-rule optimizations specialize forwarding and creation
before selecting the general executor. Scoped rules use the direct compiler
for the general case. Raw Puddle and shared matching retain the declaration
compiler.

## Reproduction

```sh
lake test
lake build bench-scoped-direct
.lake/build/bin/bench-scoped-direct 8
```

[Execution.Direct](../UnitTest/Puddle/Execution/Direct.lean) compares the public compiler
with the lowered interpreter on the same candidates. It checks failure, the action
flag, the worklist stack and the representation of the resulting raw IR.

[The compiler benchmark](BenchScopedDirect.lean) runs both general executors
in one release binary. The [test adapters](../UnitTest/Puddle/Execution/Baseline.lean)
select the declaration compiler and the direct compiler explicitly, keeping
the later specialized forwarding and in-place paths out of this comparison.

The timings below are historical measurements from the direct compiler
prototype. Each case warms up both versions, then runs baseline, direct,
direct, baseline per round. Each data point below is a median of 16 batches
on one pinned CPU. A repeat used 12 batches on a second CPU. The percentages
are geometric means of per-case direct/baseline median ratios minus one.
Each case has equal weight. Negative values indicate less time.

| Metric | First run | Repeat |
| --- | ---: | ---: |
| Prepare 14 rule cases | −13.5% | −12.8% |
| Run 12 successful cases | +0.9% | +0.8% |
| Run two rejected cases | −8.4% | −7.6% |
| Run a chain of 1,000 checked rewrites | +2.1% | +2.1% |

The isolated cases reuse a small immutable input. The chain consumes a fresh
module per trial and verifies all 1,000 resulting opcodes outside the timer.
Parsing is excluded. These are single-rule measurements. They do not measure
the later multi-rule compiler or production passes.

### First-run medians in nanoseconds

| Case | Prepare baseline | Prepare direct | Run baseline | Run direct |
| --- | ---: | ---: | ---: | ---: |
| forward | 1,056.4 | 1,021.0 | 1,034.2 | 1,024.5 |
| native | 2,307.8 | 1,837.7 | 2,346.4 | 2,365.4 |
| copyLi | 1,168.0 | 850.6 | 2,180.9 | 2,237.5 |
| copyAdd | 2,671.6 | 1,666.8 | 3,033.4 | 3,039.2 |
| guard | 1,586.3 | 1,580.7 | 1,090.4 | 1,068.1 |
| inspect | 2,474.5 | 2,217.4 | 2,413.3 | 2,440.4 |
| guardMiss | 2,492.0 | 2,230.0 | 321.2 | 297.4 |
| inspectMiss | 2,462.7 | 2,212.4 | 368.5 | 333.9 |
| tuple | 1,947.1 | 1,667.3 | 1,795.0 | 1,794.2 |
| helper | 2,604.5 | 2,373.9 | 2,415.7 | 2,452.3 |
| packLow | 3,540.7 | 3,035.3 | 2,344.5 | 2,407.1 |
| packHigh | 4,906.9 | 3,888.1 | 3,040.4 | 3,045.0 |
| dagHelper | 111,344.6 | 111,175.1 | 4,942.0 | 5,088.7 |
| dagInline | 109,251.1 | 107,462.9 | 5,134.0 | 5,254.8 |
| ownedChain | — | — | 2,450.7 | 2,501.3 |

The chain reports time per rewritten operation.
