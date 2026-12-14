# Scoped Puddle in VeIR — handoff for a future Astra session

**Current entry points.** Write rules with [ordinary Lean `do`](Veir/PatternRewriter/Puddle/Frontend/Builders.lean). For a single rule, import [Execution.Rewrite](Veir/PatternRewriter/Puddle/Execution/Rewrite.lean), prepare `p.compile` once and use its `.run`. The theorem `p.compile_eq` relates the result to `RewritePattern.fromLocalRewrite p.lower.interpret`. Use `p.lower.interpret` for the reference semantics. The general single-rule compiler lowers the graph and compiles checks and creation directly from scoped syntax. The later optimizations specialize forwarding and creation when possible. See the [design and benchmark](Tools/BenchScopedDirect.md).

The RISC-V pass compiles all 193 alternatives into a shared decision graph. See the [multi-rule implementation and measurements](Tools/BenchScopedMany.md) for the current execution path and benchmarks. The original measurements and development history below refer to the earlier checkout.

**Snapshot of 15 December 2026.** This is a record of the design, implementation, experiments, and proof status in the shared VeIR checkout. It describes the state at handoff. Check the current tree before assuming that a later branch has the same files or theorems.

## Start here

The user wanted to write reusable graph-building matchers in ordinary Lean, reason about their results without unfolding their implementations, inspect and transform the resulting rules in Lean, and keep both proof checking and execution fast. The chosen implementation uses standard Lean `do`, a typed first-order rule representation, relational matcher facts, and an indexed direct executor. The RISC-V combine pass exercises this design in production.

**The design was frozen by request.** The last proof optimization shared semantic reasoning across 66 rules. A further proposal to prove a whole parameterized pattern valid once was explicitly deferred. The most recent investigation concerned the gap between local validity and whole-module refinement. No port of the global proof was requested or started.

| Question | Answer at handoff |
| --- | --- |
| What should I use to write a new rule? | `Veir.Puddle.Frontend`, typically `pattern do` or a `MatchM Rewrite` family. |
| Where can Lean inspect it? | `PatternDef.rule` after reification, before compilation. |
| Can a proof hide a large helper? | Yes. Use `matcher do`, `useMatcher` and `Accepted` or `AcceptedWith`. Prove useful consequences by hand. |
| Is the proof about the existing Puddle semantics? | Yes. `Scoped.Pattern.lower_valid_iff` characterizes `Puddle.CTree.Pattern.Valid r.lower`. Scoped validity also requires connectivity. |
| Does the specialized executor do the same thing? | Yes. `Scoped.Pattern.compile_eq` proves equality of the rewrite functions for every scoped rule. |
| Is the current greedy pass proved correct end to end? | **No.** The global proof lives on a different branch with different semantics and driver conditions. There are also trusted assumptions. |
| How much faster? | The full proof module went from 462.14 s to 220.27 s to 186.66 s. The whole pass on 31 modules went from 30.31 ms to 25.06 ms median. See [measurements](#measurements-and-their-limits). |

### Reading paths

* **Resume the project** — [Checkout](#recover-the-right-checkout-first) · [Design history](#why-the-design-changed) · [Possible next investigations](#suggested-starting-points-if-the-user-resumes-this-work)
* **Write or change a rule** — [Representation](#how-a-rule-becomes-executable-and-provable) · [Checked example](#a-complete-small-example) · [Matcher proofs](#matcher-abstraction-and-proof-workflow) · [RISC-V port](#the-risc-v-combine-port)
* **Investigate correctness** — [Proof boundary](#the-local-to-global-proof-boundary) · [Related branches](#prior-proofs-worth-reading) · [Assumptions](#trust-and-outstanding-assumptions)
* **Investigate speed** — [Execution choices](#execution-choices-and-what-made-them-fast) · [Results](#measurements-and-their-limits) · [Commands and tests](#running-checks-and-experiments)

### Recover the right checkout first

At handoff `HEAD` was detached at `f9902484fd83219d4201612af846ae4f77fb1a10`. **Checking out that commit alone does not recover the final work.** It contains the scoped infrastructure and generic execution proof, while the following nine files held additional uncommitted work. Preserve it when moving to another session. If the files have since been committed, locate their new revision.

| Files | What the later work contains |
| --- | --- |
| [Combine.lean](Veir/Passes/RISCVCombines/Combine.lean), [Proofs.lean](Veir/Passes/RISCVCombines/Proofs.lean) | The production port, direct compilation, matcher lemmas, shared low-word proofs. |
| [Execution/Basic.lean](Veir/PatternRewriter/Puddle/Execution/Basic.lean), [Execution/Projections.lean](Veir/PatternRewriter/Puddle/Execution/Projections.lean) | The IR ownership fix and updated simulation proof. |
| [BenchRISCVCombines.lean](Tools/BenchRISCVCombines.lean), [benchmark-riscv-combines](Tools/benchmark-riscv-combines), [BenchRISCVCombines.md](Tools/BenchRISCVCombines.md) | Whole-pass harness, comparison and compilation tool, recorded results. These were new files. |
| [benchmark-scoped-ir](Tools/benchmark-scoped-ir) | Native single-rule benchmarks. The old comparison harness has since been retired. |

From the repository root, these read-only checks distinguish the original commit from the later working tree.

```sh
git status --short --branch
git rev-parse HEAD
git diff --stat HEAD
rg -n 'def matchLbu|theorem compile_eq|def combinePatterns' Veir/Passes/RISCVCombines/Combine.lean
rg -n 'theorem WordConsumer.drop|macro "dropWord"' Veir/Passes/RISCVCombines/Proofs.lean
rg -n 'theorem Pattern.compile_eq' Veir/PatternRewriter/Puddle/Execution/Rewrite.lean
```

If the new code is missing, recover the working tree, patch, or later commit before trying to reproduce the results. The document and the baseline commit alone cannot reconstruct those changes. The repository pins Lean in [lean-toolchain](lean-toolchain). The measurements used Lean 4.37.0-rc1. No temporary experiment directory or cached executable is required to understand this document.

## Why the design changed

The original Puddle builder emitted a graph of handle-based declarations. Calling a Lean function such as `matchLbu` while building a pattern inserted its declarations into that graph. The validity proof then reduced the expanded program. A caller interested only in the fact that a loaded byte lies in the low eight bits could end up reasoning about the load, address, register types, and internal handles again at every call site.

The user wanted the proof to look like “for any result accepted by this matcher, the following fact holds.” They preferred handwritten facts that cooperate with `simp`, with no separate generated specification language. They also wanted good Lean IDE support, symbolic variables in proofs, structural safety, and the ability to write Lean programs that modify a rule's implementation after elaboration.

* **Use ordinary Lean `do` for production.** The monadic builder supports ordinary Lean bindings, helpers and IDE tooling. The separate syntax experiment was retired.
* **Keep a first-order object after authoring.** A builder is convenient to write. The reified graph is what an optimizer or analysis can traverse. A compiled closure is a poor starting point for introspection.
* **Expose a relation for helpers.** A caller can leave a matcher opaque, use a one-way consequence, or deliberately expand an exact characterization. The implementation has no requirement to synthesize a complete user-facing spec.
* **Use existing Puddle as the semantic reference.** Prove the connection to the CTree validity predicate and reuse the existing rewrite machinery. An independent proof of the full interpreter and driver would duplicate substantial work.
* **Select execution separately from proof presentation.** The fast backend exploits the known structure of scoped rules. Its equality theorem allows the slower reference implementation to remain the proof target.

### History and prototypes

These are local Git revisions. Use `git show --stat <revision>` for the detailed changes.

| Revision | Milestone |
| --- | --- |
| `84be457bb` | First-order scopes, a small matcher experiment, fixed-type IR, symbolic program, lowering and local validity proofs. |
| `ee155bd52` | Monadic and direct syntax prototypes, contextual checks, reusable matchers and frontend tests. |
| `96a28f7e6` | Simplified goals, matcher preparation, creation tests, proof scaling benchmarks, indexed handle lookup for the checker. |
| `42d42726f` | Initial direct execution backend. |
| `8cac1572d` | Faster compiler for ordinary Puddle declarations, with a generic equivalence proof. |
| `f9902484f` | Indexed scoped execution and its generic equivalence proof, including substantial single-result DAG benchmarks. |
| Working tree at handoff | Production migration, ownership fix, full-pass measurements and proof sharing. |

The current scoped IR lives in [IR/Scoped/Basic.lean](Veir/PatternRewriter/Puddle/IR/Scoped/Basic.lean). The natural-number experiment and the earlier exact-type prototype have been retired.

## Module layout

Use the following paths under `Veir.PatternRewriter.Puddle`. The Lean namespaces omit the folder names `IR` and `Conversion`. The original handle-based representation still lives in `Definitions`.

| Module | Purpose |
|---|---|
| `IR.Scoped.Basic` | Defines `Veir.Puddle.Scoped.Pattern`, `PatternDef` and `Matcher`. |
| `Frontend.Builders` | Open `Veir.Puddle.Frontend` for `pattern do` and `matcher do`. |
| `Conversion.ScopedToFlat` | Lowers a scoped rule to `Veir.Puddle.Pattern` for the reference interpreter. |
| `Execution.Rewrite` | Compiles a single rule and proves equivalence to the reference rewrite. |
| `IR.Scoped.Validity` and `Tactic.Prepare` | Define the validity obligations and provide `prepare_scoped`. |
| `IR.Bytecode.Code` | Defines the bytecode and its execution in `Veir.Puddle.Bytecode`. |
| `Conversion.ScopedToBytecode` | Compiles ordered rules to bytecode and proves correctness. |

## How a rule becomes executable and provable

```text
pattern do  →  resolve scope and arity    →  PatternDef
                                               │
                                   p.rule : Scoped.Pattern Γ Δ
                                   ┌───────────┴───────────┐
                                p.lower                 p.compile
                                   │                       │
                            Puddle.Pattern          CompiledPattern
                            ┌──────┴──────┐                │
                      CTree validity   interpret           run
                            ▲             │                │
                  Scoped.Pattern.valid    └── compile_eq ──┘
                            │             (fromLocalRewrite)
                 checkStatic + Preserves
```

The two proof results meet at the **same lowering**. Validity is a proposition about the reference pattern. Equality transfers properties of its executable behavior. The separate theorem lifting valid reference patterns to module refinement is discussed [below](#the-local-to-global-proof-boundary).

### Representation and safety boundaries

See [IR/Scoped/Basic.lean](Veir/PatternRewriter/Puddle/IR/Scoped/Basic.lean), [Frontend/Builders.lean](Veir/PatternRewriter/Puddle/Frontend/Builders.lean) and [Conversion/ScopedToFlat.lean](Veir/PatternRewriter/Puddle/Conversion/ScopedToFlat.lean).

1. A `Shape` describes a unit, type, opcode-specific property, operation, SSA value or pair. Lowering interprets the shape as Puddle handles (`.H`) and validity proofs interpret it as symbolic data (`.V`). The executor uses indexed captures directly. A symbolic SSA value is a `RuntimeValue × TypeAttr`. A symbolic operation identity is `Unit`. A concrete operation pointer can be used for inspection at runtime.
2. A `Ref Γ α` projects an existing binding from a scope. Binding extends the scope with a pair. `.fst .input` selects the new binding and `Ref.weaken` redirects old references through the second projection. The monadic builder keeps levels and delays resolution into these typed paths. Frames hold pending binds so appending a declaration need not copy the preceding program.
3. A `Scoped.Pattern Γ Δ` stores a structural `graph`, a `root`, deferred `checks` and a `create` program. `PatternDef` packages the inferred scopes with the rule. The root exposes its identity and properties to later phases. Its own SSA results never enter the replacement scope.
4. `MatchProg .structural` binds types, free operand values and producers. It is written in dependency order. Matching starts at the root and walks the graph backwards. Reusing a variable constrains identity. Two separate variables of the same shape do not automatically denote the same SSA value or type.
5. `MatchProg .deferred` runs guards and inspections after structural matching, in source order. An inspection can return metadata to later checks and creation. It cannot supply an SSA operand to the earlier graph. `BuildProg` can return existing values, construct types or properties, call native metadata computations and create multiple operations.
6. `many n` indexes a bundle by result count. Use `op.res i` for a matched result and `created.get i` for a created result. The result count of `create` must match the root's arity. `replace []` supports zero-result roots. Multiple results and repeated uses of one producer are supported.
7. `reify` returns an `Option PatternDef`. It can fail to resolve a reference or finish the result bundle. `pattern` requires evidence of successful reification. A disconnected graph can be represented and compiled, but matching cannot discover its disconnected bindings.
8. [IR/Scoped/Validity.lean](Veir/PatternRewriter/Puddle/IR/Scoped/Validity.lean) checks reachability from the root operands and result types. Each matched producer must have a discovered result. `Scoped.Pattern.checkStatic` combines this requirement with opcode support and the lowered Puddle structure check.

Typed scope excludes arbitrary SSA references. Availability in a **real module** also depends on verification and SSA dominance of the region. Neither a successfully reified pattern nor an arity-correct replacement alone proves preservation of all dialect verifier requirements.

### Introspection and transformations

For a closed definition `p : PatternDef`, inspect `p.rule.graph`, `p.rule.root`, `p.rule.checks` and `p.rule.create`. Traverse `MatchProg.bind`, `MatchProg.scope`, `BuildProg.bind` and the primitive constructors. `p.lower` exposes the reference handle declarations. For a production `q : CombineRule`, first form `pattern q h` using a `Ready q` witness. The compiled `combinePatterns` array is downstream of this point.

The graph is inspectable even if a helper is irreducible in consumer proofs. Predicates, contextual inspectors and native metadata functions remain Lean functions inside nodes. Their bodies are not a separate fully reified expression language. A transformation that changes bindings must rebuild the corresponding typed references, restore connectivity, and justify semantics for the new rule. The existing executor equality does not justify arbitrary transformations between two different rules.

## A complete small example

This standalone Lean example was checked with the pinned toolchain. It uses a simplified add-zero rule to illustrate the proof boundary. Production's add-zero rule also constrains register allocation and shares a result type. The final `example` is the generic way to transport an executable property.

```lean
import Veir.PatternRewriter.Puddle.Frontend.Builders
import Veir.PatternRewriter.Puddle.Tactic.Prepare
import Veir.PatternRewriter.Puddle.Execution.Rewrite
import Veir.PatternRewriter.Puddle.CTreeValidityTactics
import Veir.Dialects.RISCV.InterpreterLemmas

open Veir Veir.Puddle Veir.Puddle.Scoped
namespace Handoff
open Veir.Puddle.Frontend

attribute [local puddle] OperationResult.isRefinedBy Veir.interpretOp'
  Veir.CTree.interpretOp' Puddle.CTree.CanInterpretTo Riscv.interpretOp'
  Riscv.interpretOpCTree RuntimeValue.isRefinedBy

def matchZero : Matcher .unit .value := matcher do
  let ty ← typeOf RegisterType
  let li ← operation (.riscv .li) [] [ty]
  matchNative li.properties (fun p => p.value == 0)
  return li.res 0

theorem matchZero_value {z : Shape.value.V} (h : matchZero.Accepted z) :
    z.1 = .reg ⟨0#64⟩ := by
  prepare_scoped at h
  simp [puddle_match, puddle, Data.RISCV.li]

attribute [local irreducible] matchZero

def addZero := pattern do
  let z ← useMatcher matchZero
  let ty ← typeOf RegisterType
  let x ← value ty
  let add := root (.riscv .add) [x, z] [ty]
  rewriteRoot add do replace [x]

theorem addZero_valid : Puddle.CTree.Pattern.Valid addZero.lower := by
  refine addZero.rule.valid ?_
  prepare_scoped
  simp only [puddle_match, RuntimeValue.Conforms.registerType]
  rintro z hz t _ _ ⟨x, rfl⟩
  simp [puddle, Data.RISCV.add, matchZero_value hz]

example (p : PatternDef) (P : RewritePattern OpCode → Prop)
    (h : P (RewritePattern.fromLocalRewrite p.lower.interpret)) : P p.compile.run := by
  rw [p.compile_eq]
  exact h

end Handoff
```

In a file using Lean's `module` system, mirror the imports in [Combine.lean](Veir/Passes/RISCVCombines/Combine.lean) and [Proofs.lean](Veir/Passes/RISCVCombines/Proofs.lean). In particular, `import all Veir.OpCode` makes the definitions needed to compare property types accessible. The [Puddle umbrella module](Veir/PatternRewriter/Puddle.lean) does not import every frontend, tactic or executor. Some production definitions are private to their module and require `import all` for experiments or axiom audits.

## Matcher abstraction and proof workflow

[IR/Scoped/MatcherValidity.lean](Veir/PatternRewriter/Puddle/IR/Scoped/MatcherValidity.lean) explains why both `Models` and `Accepted` exist. `Models` is a continuation-based semantics for composing matches. `Accepted` is the result predicate a caller wants to see. Their relationship is exact for the symbolic semantics.

```text
m.Models args k     ↔ ∀ a,   m.Accepted a args       → k a
m.ModelsWith args k ↔ ∀ a b, m.AcceptedWith a b args → k a b
m.AcceptedWith a b args = ∃ w, m.Started args (a, w) ∧ m.Checked w b
```

The same private witness `w` connects structural matching and deferred checks. A proof must not mix a structural result from one match with metadata from another. These are possible **symbolic** results. In particular, symbolic inspections overapproximate concrete success. The exact correspondence above does not assert that every symbolic result occurs in a real module.

| Need | API |
| --- | --- |
| A closed helper with private bindings | `matcher do` returning `Matcher .unit α`, called with `useMatcher m`. |
| A helper that reads caller bindings | `matcherWith fun x => do ...` returning `Matcher ι α β`, called with `useMatcher m x`. |
| Two outputs available during graph matching | Return `x.pair y`. This is one structural binding with a product shape. |
| A structural output and deferred metadata | Return `(x, md)`, bind `let (x, md) ← useMatcher m`, reason with `AcceptedWith`. |
| A structural-only graph with an explicit input environment | `MatchProg .structural Γ α`, `useGraph` and `q.Accepted env x`. |
| Inspect the IR, possibly rejecting a match | `inspectOperation`. A unit-valued inspection disappears from the prepared proof. |
| Relate inspected metadata to matched properties | `matchNative`. A successful guard supplies its predicate as a premise. |
| Compute metadata while creating the replacement | `native` in the rewrite body. Its failure after a match is a rewrite failure. |

For example, [Frontend/Matchers.lean](UnitTest/Puddle/Frontend/Matchers.lean) deliberately tests an inspector that can return a wrong immediate. An explicit guard relates the returned metadata to the matched `li`. Prove semantic facts from the guard. Assuming that arbitrary inspection code always returns the desired value would make the proof unsound. A closed matcher also cannot inspect its caller's root through a hidden reference.

### What an author sees

For a closed pattern `p`, start the validity proof with these tactics.

```lean
refine p.rule.valid ?_
prepare_scoped
simp only [puddle_match, RuntimeValue.Conforms.registerType]
```

* [Tactic/Prepare.lean](Veir/PatternRewriter/Puddle/Tactic/Prepare.lean) normalizes the program once, memoizes repeated expressions, projects references and regroups helper checks with their graph outputs. It reorders independent proof binders while preserving the executable schedule.
* `puddle_match` resolves graph, root, creation and result plumbing. The goal should now contain public matcher hypotheses and symbolic CTree operations. [Frontend/Creation.lean](UnitTest/Puddle/Frontend/Creation.lean) has a `guard_ctree_goal` regression check that rejects residual `Ref`, `BuildProg`, `OperationPattern` and result plumbing before interpreter simplification.
* Use `prepare_scoped at h` in the helper's own lemma. State a consequence for an accepted output, or an iff if a complete characterization is useful. Nested helpers can remain opaque. A caller can pass the fact to `simp` or destruct it with `obtain`. There is no automatic generation of helper-specific semantic facts.
* Apply `simp [puddle, riscv_combine, …]` and, where appropriate, `veir_bv_decide` after supplying the useful facts. Keep the distinction between preparing a rule and evaluating the operation semantics. A broad early `simp` can hide a proof-interface regression and repeat expensive interpreter reductions.
* `attribute [local irreducible]` is a useful regression check on client proofs. Ordinary functions that merely emit builder actions, such as `register` and `matchBitwiseOperand`, still reduce during construction or preparation. A Lean function call alone does not create a relational proof boundary.

### The motivating `matchLbu` example

The production matcher exports a value and its type so clients can enforce type equality without a second load match. The definitions below come from [Combine.lean](Veir/Passes/RISCVCombines/Combine.lean) and [Proofs.lean](Veir/Passes/RISCVCombines/Proofs.lean). They rely on those modules' imports and simp attributes.

```lean
def matchLbu : Matcher .unit (.pair .value .type) := matcher do
  let addr ← register
  let ty ← typeOf RegisterType
  let load ← operation (.riscv .lbu) [addr] [ty]
  return (load.res 0).pair ty

theorem matchLbu_byte {b : (Shape.pair .value .type).V} (h : matchLbu.Accepted b) :
    ∃ v : BitVec 8, b.1.1 = .reg ⟨v.setWidth 64⟩ := by
  prepare_scoped at h
  simp [puddle_match, puddle, riscv_combine]
  exact fun _ _ _ _ _ _ x _ => ⟨x, rfl⟩
```

Here `b.1` is the symbolic SSA value and type pair, `b.1.1` is its runtime value, and `b.2` is the explicitly exported type. The lemma provides the low-byte fact without specifying the load address or private graph. The rewrite reuses the load results. It makes no claim that a separate memory access can be moved or repeated.

```lean
def packh_low_bytes_pattern (commuted : Bool) :
    CombineRule := do
  let lo ← useMatcher matchLbu
  let hi ← useMatcher matchLbu
  let shift ← operation (.riscv .slli) [hi.fst] [← typeOf RegisterType] (fun p => p.value == 8)
  let ty ← typeOf RegisterType
  let combine := root (.riscv .or) (ordered commuted lo.fst (shift.res 0)) [ty]
  rewriteRoot combine do
    let pack ← createOp (.riscv .packh) [lo.fst, hi.fst] [ty]
    replace [pack.get 0]
```

The corresponding `provePackValid` tactic introduces two accepted results, applies `matchLbu_byte` twice, and simplifies with the two equalities. The high-byte variant creates both a pack and a shift. `matchLi test` exports the value and the `li` property. `matchLi_facts` yields the test result and the value equality. Both helpers are marked locally irreducible after those lemmas. Five byte proofs and four pack proofs use the load fact. Ten immediate proofs use the constant fact.

## Execution choices and what made them fast

The single-rule and multi-rule compilers share the indexed graph matcher. The general scoped compiler resolves checks and creation through typed references. Raw Puddle patterns and the multi-rule compiler still use declaration lists.

| Path | Entry points and implementation | Reason to keep it |
| --- | --- | --- |
| Reference semantics | [Execution.lean](Veir/PatternRewriter/Puddle/Execution.lean), `Pattern.interpret` | Defines the local rewrite used in the equivalence proofs and by passes that require local rewrites. |
| Single rule | [Execution/Rewrite.lean](Veir/PatternRewriter/Puddle/Execution/Rewrite.lean), `p.compile.run` | Specializes forwarding and creation and handles general replacements. Root-first rules from the original builder also use this compiler. Raw patterns that lack a leading root constraint or resume structural matching after a contextual check use the reference interpreter. |
| Ordered rules | [Execution.Many](Veir/PatternRewriter/Puddle/Execution/Many.lean), [Conversion.ScopedToBytecode](Veir/PatternRewriter/Puddle/Conversion/ScopedToBytecode.lean), [Execution.Optimized](Veir/PatternRewriter/Puddle/Execution/Optimized.lean) | Preserve priority and share work across candidates. The RISC-V pass uses `Many.compileMany`. |

[Execution.Direct](Veir/PatternRewriter/Puddle/Execution/Direct.lean) reads graph origins directly and saves the inputs needed for creation before changing the IR. For declaration lists, [Execution.Projections](Veir/PatternRewriter/Puddle/Execution/Projections.lean) provides handle projections and binding checks. `Projections.Agrees` and `Projections.Works` connect captures and binding failure to reference assignments.

In the scoped executor, `Execution.recipe` retains the split between structural declarations and checks. It uses handles during preparation and reconstructs the same pattern as `Scoped.Pattern.lower` for the proof. The execution loop first rejects a wrong root opcode. It stores operation pointers together with the immutable operation records already fetched, resolves values by capture and port index, and tests arities, properties, type and value equalities. The optimizer can fuse a producer load with the result-index check. See `optimize_eq`, `Correct.walk`, `Recipe.match_ok` and `Recipe.interpret_eq`. Indexed structural reads avoid traversing the capture history. This is a property of the implementation, rather than an automatic speedup from dependent types or first-class function calls.

Three outcomes of local execution must remain distinct.

| Local result | Meaning |
| --- | --- |
| `some (ctx, none)` | Match rejected. The input remains unchanged. |
| `none` | Fatal failure after a match, for example during creation. |
| `some (newCtx, some (ops, values))` | Successful creation or forwarding. The surrounding rewriter applies the replacement. |

### A production-only failure worth remembering

The direct matcher originally retained the input `IRContext` in its captures while the creator mutated the IR. Lean had to copy a map marked linear. The real pass triggered an internal panic under `LEAN_ABORT_ON_NONLINEAR=1` even though earlier microbenchmarks and the functional equality proof passed.

* `snapshot` and `snapshotTable` resolve the projections needed by creation. `prepareBuild` uses them on the creation path and keeps forwarding cheap. `snapshot_agrees` and `prepareBuild_eq` reconnect this path to the generic proof.
* `Projections.Build.cons` captures the executable `load` and `check` projections separately. Capturing the whole write could retain its lookup table, and through it the old context, across the mutation.
* The tradeoff is additional work on successful creation. Test the native pass on freshly parsed IR with the linearity check enabled after changing closures, inlining or creation. Equality in Lean cannot detect an avoidable implementation-level copy.

## The RISC-V combine port

The migration preserved the 23 named pattern definitions and all 166 ordered entries in `combinePatterns`. Some entries are ordered groups of alternatives, so entry count, individual rule count and theorem count differ. The named validity proofs cover 187 cases, with six further `x0` declarations left as axioms. The registered set still contains those six rewrites.

* `CombineRule` abbreviates `MatchM Rewrite`. `Ready q` means `(reify q).isSome = true`. `compile` closes the rule with a proof of readiness.
* `AllReady` and `compileGroup` preserve alternative order. The pass compiles the flattened list once into `combineIndex`. `RISCV.compile_eq` connects the driver to the ordered local semantics.
* Rule families with variable arity or parameters can carry explicit readiness evidence. Let the kernel decide closed instances. Avoid trying to enumerate an arbitrary `BitVec 64` shift parameter. The selected `zextw_slliw_lbu` instances use 8, 16 and 24.
* `IsSignExtendingOpW` and `ReadsLowWord` remain checks at registration. The raw pattern definitions no longer require the corresponding semantic proof arguments. In `Proofs.lean`, `Valid q h` abbreviates `Puddle.CTree.Pattern.Valid (pattern q h).lower`. The RISC-V tactics unwrap this abbreviation, prove the scoped obligation, then use the relevant semantics.
* The pass includes identities, immediates, shift amounts, boolean and extension simplification, byte-load packing, bitwise rules, zero-result stores, register reads and operand bypass. Keep the ordering, shared type constraints, property guards and operand order when changing an implementation. An equivalent arithmetic expression need not match the same IR.

### Sharing a proof across the low-word family

The user's motivating examples were `drop_zextw_sllw_rs2_valid`, `drop_zextw_srlw_rs2_valid` and `drop_zextw_sraw_rs2_valid`. Repeating a tactic script still made Lean reconstruct the semantic proof each time. The solution shares a theorem.

1. `PreservesLowWord ext` relates a matched producer result to its source by equality after `zextw`. `zextw_low` and `sextw_low` prove this once each.
2. `WordConsumer dst args` fixes the other operands, requires a single register result with unchanged memory and no control-flow action, and states insensitivity to zero-extending the selected input. `BinaryWordConsumer` packages both positions. There is one fact for each of 22 consumers.
3. `WordConsumer.drop` uses the common zero-extended input to show the two runs agree and justifies projecting the created result. `dropWord` applies this simulation after `prepareCombine`, selecting the appropriate operand position. Each concrete application retains its own structural and static checks.

```lean
theorem drop_zextw_sllw_rs2_valid :
    Valid (drop_unary_operand_pattern .zextw .sllw 2 1) := by
  dropWord zextw_low sllw_word
```

The same `sllw_word` fact serves both input positions and both extensions. The registration predicate `ReadsLowWord` concerns the basic interpreter. The proof uses a stronger CTree result fact. Sharing semantic theorems was also possible in principle with the old frontend.

**Deferred idea.** Prove validity of an entire parameterized pattern before specializing the opcode. This would also share proof preparation and possibly structural reasoning. A direct attempt stalled on symbolic slot/opcode equality during variable lookup and on static checks for unknown opcodes. A general theorem would need appropriate evidence for readiness and opcode support or a separate symbolic proof of those checks. No such theorem has been established. The user explicitly asked to leave this idea aside.

## The local-to-global proof boundary

This is the most important distinction to preserve in future work. A local semantic statement, the adequacy of an executor, a module-level rewrite step, and a whole greedy pass are four different claims.

### What is proved here

[IR/Scoped/Validity.lean](Veir/PatternRewriter/Puddle/IR/Scoped/Validity.lean) defines `Scoped.Pattern.Preserves`. Under the symbolic graph, root and check hypotheses, for every memory, the target creation computation simulates the source root via `CTree.Sim` and `OperationResult.isRefinedBy`. [CTreeValidity.lean](Veir/PatternRewriter/Puddle/CTreeValidity.lean) defines the corresponding handle-based predicate. `CTree.Pattern.Valid` packages opcode support, a constrained root, structural well-formedness and semantic refinement. Use the CTree namespace explicitly because [Validity.lean](Veir/PatternRewriter/Puddle/Validity.lean) also contains a different validity predicate.

The following statements use abbreviated names inside `Veir.Puddle.Scoped`.

```lean
theorem Pattern.lower_valid_iff (r : Pattern Γ Δ) :
    CTree.Pattern.Valid r.lower ↔ checkLowered r.lower = true ∧ r.Preserves

theorem Pattern.valid_iff (r : Pattern Γ Δ) :
    r.Valid ↔ r.checkStatic = true ∧ r.Preserves

theorem Pattern.compile_eq (r : Pattern Γ Δ) :
    r.compile.run = RewritePattern.fromLocalRewrite r.lower.interpret
```

`Scoped.Pattern.Valid` pairs `Scoped.Pattern.Connected` with validity of the lowered pattern. `Scoped.Pattern.valid` discharges both from `Preserves` and the combined static check, then returns the reference validity proof used by passes. `Scoped.Pattern.compile_eq` and `PatternDef.compile_eq` cover the full rewriter state, including failure and rejection. See the [generic transfer example](UnitTest/Puddle/Execution/Direct.lean) and the checked snippet above.

For a theorem about the wrapped local rewrite, rewrite the compiled goal with `r.compile_eq` and apply the theorem. This equality concerns a rule and its own lowering. The migration from handwritten old patterns to newly authored rules was checked by tests and comparison, with separate validity proofs for the new rules.

### What remains missing here

The current tree has no theorem taking `Puddle.CTree.Pattern.Valid` through the current driver to `RISCV.Combine.run` module refinement. [Semantics.lean](Veir/PatternRewriter/Semantics.lean) lists obligations for local rewrites. An explanatory comment that a valid pattern should imply a sound rewrite is not the missing proof.

For a successful run from a verified module, the desired conclusion has this form.

```lean
moduleOp.isModuleRefinedByCTree before moduleOp after ∧
after.Verified moduleOp
```

In [Refinement/Basic.lean](Veir/Interpreter/Refinement/Basic.lean), module refinement quantifies over source top-level named functions and asks for refining target functions with the same names. Extra target functions are allowed. This is a semantic refinement claim conditional on success. It does not establish termination, success on every input or syntactic equality.

A driver proof has to justify the real match and replacement in the surrounding IR, then show that subsequent worklist visits remain in scope. It also has to account for no-action cases, nested greedy choices, automatic dead-code erasure, and repeated rounds. Finally, the concrete pass needs evidence for every entry, including groups. A collection of named rule theorems does not itself prove that the registered array is covered.

### Prior proofs worth reading

The following are pinned snapshots of remote-tracking branches inspected in this checkout. They were read for comparison, not built against the new scoped code. Their branch heads can move.

| Revision | What to inspect |
| --- | --- |
| `origin/math-fehr/end-to-end-puddle` at `b827367aea6b63873a28c5199ae8df180fc17735` | [CTreeValidityProofs.lean](https://github.com/opencompl/veir/blob/b827367aea6b63873a28c5199ae8df180fc17735/Veir/PatternRewriter/Puddle/CTreeValidityProofs.lean) exposes `Pattern.Valid.compile_correctStepInModule`, `compile_correctInModule`, `applyInModule_moduleRefinement`, `GreedyRewritePattern_correctStep` and `GreedyRewritePattern_applyInContext_moduleRefinement`. Read [CTreeStepCorrectness.lean](https://github.com/opencompl/veir/blob/b827367aea6b63873a28c5199ae8df180fc17735/Veir/PatternRewriter/CTreeStepCorrectness.lean) for the worklist invariant. |
| `origin/luisa/pldi-big-branch` at `2427ae57de7cf8e5ab9f249b7156b22a2141e7ab` | [RISCVCombines/Validity/Pass.lean](https://github.com/opencompl/veir/blob/2427ae57de7cf8e5ab9f249b7156b22a2141e7ab/Veir/Passes/RISCVCombines/Validity/Pass.lean) proves `Combine.run_sound` by covering entries and composing greedy choices. [CheckedDriver.lean](https://github.com/opencompl/veir/blob/2427ae57de7cf8e5ab9f249b7156b22a2141e7ab/Veir/Passes/CheckedDriver.lean) checks the module and uses a filtered driver. That registration list omits the six extension-of-`x0` rules present here. |
| `origin/codex/puddle-integrated` at `def72ccca` | Another integration of checked and filtered driver lemmas, with `CTreeGreedyDriverSoundness.lean` directly under `Veir/PatternRewriter/Puddle`. Useful for tracing changes in file layout. |

Two concrete differences block a mechanical reuse of the first branch's theorem.

1. The CTree interpreter and associated proofs differ. The current validity definitions use `FunctionTree` where the end-to-end branch uses `Tree`. Compare the interpreter, root semantics, creation semantics and refinement definitions before deciding how much proof can be ported. The reference `Puddle/Execution.lean` matched between those two snapshots.
2. That branch's [worklist step](https://github.com/opencompl/veir/blob/b827367aea6b63873a28c5199ae8df180fc17735/Veir/PatternRewriter/Basic.lean#L468) skips operations with regions and operations outside an SSA-dominance region. The [current driver](Veir/PatternRewriter/Basic.lean) does not perform those two eligibility checks at dispatch. The step theorem also uses module verification, rootedness, and a worklist invariant. Prove the relevant preconditions or deliberately align the driver and recheck observable behavior. Equating two executors does not establish these hypotheses.

The proof route for a future port is short **after** those compatibility issues are resolved. Obtain `(r.valid h static).compile_correctStepInModule` for the lowered rule, transport it by `r.compile_eq`, compose grouped rules, establish coverage of `combinePatterns` and apply the driver theorem to a verified, appropriately rooted module. The first expression depends on the other branch's theorem and does not compile in this checkout today.

These read-only commands compare the sources if the referenced Git objects are available.

```sh
b=b827367aea6b63873a28c5199ae8df180fc17735
git show "$b":Veir/PatternRewriter/Puddle/CTreeValidityProofs.lean
git show "$b":Veir/PatternRewriter/CTreeStepCorrectness.lean
git diff "$b" HEAD -- Veir/Interpreter/CTreeInterpreter.lean Veir/PatternRewriter/Basic.lean
git diff "$b" HEAD -- Veir/PatternRewriter/Puddle/CTreeValidity.lean
git show 2427ae57de7cf8e5ab9f249b7156b22a2141e7ab:Veir/Passes/RISCVCombines/Validity/Pass.lean
```

### Trust and outstanding assumptions

* [CTreeVerificationPreservation.lean](Veir/PatternRewriter/Puddle/CTreeVerificationPreservation.lean) assumes `Pattern.Valid.interpret_preservesVerified` for the reference semantics under explicit eligibility and successful-run premises. The theorem `Pattern.Valid.compile_preservesVerified` transfers that assumption through `Pattern.compile_eq`. This concerns verifier preservation. It alone does not imply semantic refinement.
* [CTreeDeadCode.lean](Veir/PatternRewriter/CTreeDeadCode.lean) declares `verifiedDeadCodeErasure` as an axiom for trivially dead, nonallocating operations. The end-to-end branch's driver proof relies on it. The exclusion of allocations matters because addresses are observable.
* [Proofs.lean](Veir/Passes/RISCVCombines/Proofs.lean) declares `zextw_x0_valid`, `sextw_x0_valid`, `zextb_x0_valid`, `zexth_x0_valid`, `sextb_x0_valid` and `sexth_x0_valid` as axioms. The current `RuntimeValue.Conforms` does not guarantee that every value with the `x0` register type is zero. The verifier allows other operations to produce such results. The separately proved `li_zero_to_x0_valid` is a different case.
* After sharing the low-word proofs, `#print axioms` was checked for 214 theorems in the proof file, including all 187 named validity theorems. None depended on `sorryAx` or the six `x0` axioms. Dependencies included the project's CTree simulation primitives, Lean foundational axioms and native decision procedure declarations. The audit of individual theorems does not remove the six assumptions from the registered pass.
* `Scoped.Pattern.compile_eq` and `RISCV.compile_eq` reported only `propext`, `Classical.choice` and `Quot.sound`. `Scoped.Pattern.valid_iff` additionally reported `CTree.Sim`. These are separate dependency checks. The global proof on the other branch should be audited independently if ported.

## Measurements and their limits

[Tools/BenchRISCVCombines.md](Tools/BenchRISCVCombines.md) is the detailed record, including interquartile ranges and the exact baseline procedure. The production comparison is against the **old Puddle RISC-V pass** at `f9902484f`. It does not measure an unrelated handwritten Lean `RewritePattern` implementation. Measurements used an AMD EPYC Linux VM.

| Measurement | Original Puddle | Initial scoped migration | Scoped with shared proofs |
| --- | ---: | ---: | ---: |
| `Proofs.lean`, Lean | 462.14 s | 220.27 s | 186.66 s |
| Proof compiler peak RSS | 3,626.77 MiB | 1,459.46 MiB | 1,446.39 MiB |
| `Proofs.olean.private` | 82.18 MiB | 23.95 MiB | 21.36 MiB |
| Both pass modules, Lean and native | 653.43 s | 421.58 s | No full native retiming |
| 66 low-word cases, isolated `#time` comparison | — | 75.18 s | 30.47 s |

The full proof module used about 60% less elapsed time than the original, a 2.48× speedup. The isolated 66-case benchmark compares identical statements with `proveCombineValid` versus shared proofs, including the new supporting definitions, facts and tactics. Its 2.47× speedup is for this family alone. Per-declaration measurements and whole-module timings have different environments and cannot simply be added or subtracted.

There is a cost. `Combine.lean` alone went from about 98 s to 115 s for Lean plus native compilation. The initial migration removed 129 nonblank, non-comment lines from the rule definitions and added 42 to the proof module. Sharing added another 77 proof lines. Totals for the two files were 1,389 → 1,302 → 1,379. The final benefit is mostly less repeated proof checking and clearer proof boundaries.

The compiler measurements were single fresh serial runs with dependencies cached, `lean -j1 --tstack=400000` and C generation. Lean time includes imports, elaboration, tactics and kernel checking. Native compilation used `leanc -O3 -DNDEBUG -c`. Linking and dependency builds were excluded. Some other builds ran on the VM. Rebenchmark before drawing conclusions about small differences.

| Whole greedy pass workload | Original median | Direct scoped median | Speedup |
| --- | ---: | ---: | ---: |
| 31 modules running `riscv-combine` | 30.307 ms | 25.056 ms | 1.21× |
| 16 chained high-byte packs | 4.820 ms | 4.243 ms | 1.14× |
| 64 chained high-byte packs | 19.318 ms | 16.834 ms | 1.15× |
| 256 chained high-byte packs | 85.917 ms | 75.593 ms | 1.14× |

Each version had 30 samples per workload, one discarded warmup per process and five timed trials per process in three ABBA rounds on the same CPU. Time covers `RISCV.Combine.run` on fresh IR, excluding parsing, verification, printing and startup. The largest generated function starts with 1,280 RISC-V operations. Both versions produced byte-identical output before DCE on the corpus and chains. Each chain produced the expected count of `packh` operations. The later semantic proof sharing did not change executable rule definitions.

### Scaling experiments and their interpretation

A particularly useful stress test has a single `li` leaf followed by diamonds of `add`, `xor` and `or`. Both branches use the previous value and the original leaf. Only the final value escapes. This tests both helper opacity and the cost of accessing distant captures. The proof tool's size is the number of diamonds. The runtime tool prints the number of graph operations, `3n + 1`, excluding the root.

* In one exploratory monadic proof run with 16 diamonds, the inline proof took 12.76 s and the opaque-helper caller proof took 3.48 s. The helper definition itself took 3.59 s and the caller definition 1.41 s, versus 4.96 s for the inline definition. Opacity saves repeated client work. The definition cost and static checks remain, and the curves were still superlinear.
* In one migration-era native microbenchmark at 193 graph operations with the single-result helper, a successful match took about 117 µs with reference Puddle, 183 µs with generic fast Puddle and 14 µs with the indexed scoped executor. An entire successful rewrite took roughly 108, 205 and 24 µs respectively. Match and rewrite are separate noisy timings. Do not infer creation time by subtracting them. These are illustrative single-run figures, separate from the 30-sample pass benchmark.
* Compilation cost is paid up front. In the DAG benchmark the reference and fast paths start with an already lowered pattern, while direct preparation includes lowering the fragments. Compile once and reuse the executable. Avoid claiming that helper opacity, the type indices, or the direct backend make all proof checking or preparation linear.
* Experiments also covered wide live sets, chains, inlining, blocks of opaque helpers, late failures and opcode misses. The checker moved from repeated list lookups to a persistent index with shared reductions, proved equivalent to list lookup in [Validity.lean](Veir/PatternRewriter/Puddle/Validity.lean). A `csimp` theorem selects list lookup for compiled callers. Proof preparation memoizes normalization, projects references directly and regroups helper checks. These optimizations address different costs.

## Running checks and experiments

Run from the repository root. Lake uses the pinned Lean toolchain. The integration command below assumes the project's Python test environment is installed in `.venv`. Consult [README.md](README.md) for environment setup. The Lit configuration can trigger a full build and checks for optional external tools.

```sh
lake build Veir.Passes.RISCVCombines.Proofs
lake test --iofail
PATH="$PWD/.venv/bin:$PATH" .venv/bin/lit -j4 -sv Test/Passes/RISCVCombines
git diff --check
```

The migration passed the Lean unit tests and all 32 tests in that Lit directory. One of the 32 targets a different pass, which explains the 31-module timing corpus. The Lit run reported unavailable optional external checks including QEMU RISC-V execution. These results do not establish execution equivalence on hardware. The later low-word change was verified by rebuilding the full Lean proof module, auditing dependencies and rerunning the proof comparison.

After a build, this command checks a sample of the dependencies.

```sh
lake env lean --stdin <<'EOF'
module
import all Veir.PatternRewriter.Puddle.IR.Scoped.Validity
import all Veir.PatternRewriter.Puddle.Execution.Rewrite
import all Veir.Passes.RISCVCombines.Combine
import all Veir.Passes.RISCVCombines.Proofs
#print axioms Veir.Puddle.Scoped.Pattern.valid_iff
#print axioms Veir.Puddle.Scoped.Pattern.compile_eq
#print axioms Veir.RISCV.compile_eq
#print axioms Veir.RISCV.CTreeProofs.packh_low_bytes_valid
#print axioms Veir.RISCV.CTreeProofs.WordConsumer.drop
#print axioms Veir.RISCV.CTreeProofs.drop_zextw_sllw_rs2_valid
EOF
```

### Test map

Run `lake build UnitTest.Puddle` to check the [Puddle suite](UnitTest/Puddle.lean) or build an individual module such as `UnitTest.Puddle.Frontend.Matchers`. The shared MLIR examples live in [Inputs.lean](UnitTest/Puddle/Inputs.lean).

| File | What it exercises |
| --- | --- |
| [IR/Flat/Basic.lean](UnitTest/Puddle/IR/Flat/Basic.lean) | Handle-based builders, validity and execution. |
| [IR/Flat/CTreeValidity.lean](UnitTest/Puddle/IR/Flat/CTreeValidity.lean) | CTree validity, stateful operations and match purity. |
| [IR/Scoped/Basic.lean](UnitTest/Puddle/IR/Scoped/Basic.lean) | References, a matcher with an input and a complete scoped rewrite. |
| [IR/Scoped/Examples.lean](UnitTest/Puddle/IR/Scoped/Examples.lean) | Shared patterns for inspection, native creation and operations with multiple results. |
| [IR/Scoped/Validity.lean](UnitTest/Puddle/IR/Scoped/Validity.lean) | Validity, operand commutation and connectivity. |
| [Conversion/ScopedToFlat.lean](UnitTest/Puddle/Conversion/ScopedToFlat.lean) | Lowering, inspections and native creation in the reference interpreter. |
| [Frontend/Builders.lean](UnitTest/Puddle/Frontend/Builders.lean) | Monadic rules, ordinary tuple bindings, rejection of malformed replacements and a disconnected rule that fails scoped validity. |
| [Frontend/Checks.lean](UnitTest/Puddle/Frontend/Checks.lean) | Contextual inspection and guard order, root properties, failed checks, metadata used in creation. |
| [Frontend/Matchers.lean](UnitTest/Puddle/Frontend/Matchers.lean) | `Accepted`, `AcceptedWith`, nested helpers, exact iff lemmas, interleaved checks and negative tests. |
| [Frontend/Creation.lean](UnitTest/Puddle/Frontend/Creation.lean) | Proof goal cleanliness, multiple created operations, multi-result bundles and properties. |
| [Execution/Direct.lean](UnitTest/Puddle/Execution/Direct.lean) | Differential execution, sibling results, diamonds and failures. |
| [Execution/Many.lean](UnitTest/Puddle/Execution/Many.lean) | Ordered selection, shared decisions and in-place rewrites. |
| [Execution/Baseline.lean](UnitTest/Puddle/Execution/Baseline.lean) | Equivalence proofs for the compiler variants used in benchmarks. |
| [Conversion/ScopedToBytecode.lean](UnitTest/Puddle/Conversion/ScopedToBytecode.lean) | Bytecode stages and optimized execution against the ordered interpreter. |
| [Test/Passes/RISCVCombines](Test/Passes/RISCVCombines) | Real pass behavior on MLIR, including interactions with the driver and DCE. |

### Benchmark map

* [Tools/benchmark-riscv-combines](Tools/benchmark-riscv-combines) measures pass performance by default. `--compile` rebuilds the two modules separately and reports peak memory. `--word-proofs` reconstructs both proof strategies in separate processes. For a historical comparison, use a separate baseline checkout of `f9902484f` with only `Tools/BenchRISCVCombines.lean` and `Tools/benchmark-riscv-combines` copied in. Run `--save` there using a new directory, then `--baseline` in the migrated tree. See the [recorded procedure](Tools/BenchRISCVCombines.md#reproducing-the-comparison). Do not benchmark a second copy of the migrated binary as the original.
* [Tools/benchmark-scoped-ir](Tools/benchmark-scoped-ir) measures native preparation and execution of six scoped rules. Use `--dag` to compare helper and inline graphs.
* [Tools/benchmark-scoped-matchers](Tools/benchmark-scoped-matchers) generates proof-scaling experiments. Compare `--frontend Monadic` and `--frontend Ordinary`.
* Some timing tools extract named declarations and section headings from Lean source. If a proof or header moves, check the extraction code before interpreting a result. Confirm that the expected number of rules was checked and inspect errors before trusting timings.

These commands range from smoke tests to longer runs.

```sh
Tools/benchmark-scoped-ir --runs 1
Tools/benchmark-scoped-ir --dag --runs 1
Tools/benchmark-scoped-matchers --frontend Monadic --sizes 1 4 8 --runs 1 --proof-size
Tools/benchmark-scoped-matchers --dag --sizes 1 4 8 16 --runs 1
Tools/benchmark-scoped-matchers --dag --inline --sizes 1 4 8 16 --runs 1
Tools/benchmark-riscv-combines --word-proofs
Tools/benchmark-riscv-combines --compile
Tools/benchmark-riscv-combines
Tools/benchmark-riscv-combines --pack-chain 256
```

## Suggested starting points if the user resumes this work

These are options for a future request. They are not pending implementation instructions.

**For global correctness**, first decide which interpreter and driver the theorem is meant to cover. Compare the pinned proof branches to the current definitions. Inventory differences in CTree effects, interpreter and refinement, eligibility, dead-code erasure and the pass wrapper. A useful first milestone would be a theorem for one successful eligible rewrite with the current semantics, followed by the worklist theorem and explicit coverage of the registered pass. Keep verification assumptions and the six `x0` cases visible. A theorem for a filtered pass or a reduced rule set would need to be labeled accordingly.

**For proof performance**, measure preparation, semantic simplification and kernel checking separately. The `sextw_signExtendingOpW` family is a candidate for semantic reuse. The fully symbolic validity theorem remains deferred. Keep a benchmark with substantial opaque helpers and a small concrete rule so an optimization does not quietly move costs to definition checking.

**For execution performance**, preserve the generic simulation and rerun both equivalence tests and the real marked-IR pass. Creation-heavy hits still pay for the ownership-safe snapshot. Inspect preparation separately from steady-state execution. Test long-distance repeated references, late rejection, wrong result indices and repeated captures, as well as the cheap wrong-opcode path.

**For new rules**, begin with a monadic example, choose explicit helper boundaries, and add a local CTree validity proof. Add successful and rejected matches and test creation failure where relevant. Record whether the new rule is covered by any future pass-level registration proof. When making claims about correctness, say exactly which level has been proved.
