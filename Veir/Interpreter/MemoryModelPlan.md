# A logical memory model for LLVM optimisations

VeIR currently uses a shared concrete memory model to interpret LLVM, GMIR and RISC-V operations. Pointers contain numerical addresses, and memory consists of bytes with poison information and a list of allocated objects recording their base addresses and sizes. The allocator deterministically chooses where each new object goes. LLVM optimisation proofs therefore inherit the same allocation and address semantics used by the backend.

The proposal is to add a separate logical memory semantics for LLVM optimisations while keeping this concrete model unchanged. The logical semantics would record which allocation a pointer may access and allow different valid placements of allocations. We would prove mem2reg against this semantics, then prove a refinement theorem connecting it to the existing concrete semantics so that we can compose the optimisation result with the existing lowering proofs. Alive2's LLVM memory model [^1] and its separate treatment of assembly-level memory [^2] provide references for this design.

For mem2reg, checking that an allocation's pointer does not escape is insufficient under the current semantics, because an unrelated numerical pointer can still access its storage. Removing the allocation can also change the addresses of later objects and the final memory compared by the refinement relation. The logical semantics would need to justify allocation isolation and permit differences in private storage while preserving the program's observable behaviour.

## Compatibility with existing work

We could instead extend the existing concrete model directly. The concern is that some of these changes affect properties that existing proofs rely on. In particular, `MemoryState.isRefinedBy` currently requires equal allocation-object arrays, including their bases and sizes. This lets related memories agree on access validity, but cannot directly relate memories in which allocations have disappeared or moved. A separate logical layer would let us retain `MemoryState`, `Pointer`, the concrete memory operations and their refinement relation with their current meanings.

This matters beyond the RISC-V proofs. The LLVM and GMIR interpreters, including their CTree versions, share the concrete memory state and operations. The generic local-rewrite and Puddle soundness contracts also use the existing memory and operation-result refinement relations. Keeping these definitions unchanged preserves those contracts and their existing proof clients. It does not automatically make those proofs apply to the logical semantics. We would need to establish that connection separately.

## Logical memory semantics

The logical layer would introduce a memory state and LLVM memory operations, reusing the existing integer encoding and byte and poison machinery where possible. We could start with allocation IDs and offsets, as in Alive2 [^1], so that provenance, bounds and allocation correspondence do not depend on physical placement. Under a fixed valid layout, a live in-bounds logical location has a corresponding numerical address. The logical pointer also retains the provenance that determines whether an access is permitted. Alternatively, we could retain numerical addresses and track provenance separately, as Vellvm does [^3].

We would need to define how provenance survives storing and reloading pointers, including permitted type punning. Reusing numerical bytes alone would lose that information. We also need explicit rules for pointer-integer casts and address exposure before supporting them in the logical semantics. The 2021 Alive2 paper [^1] excludes integer-to-pointer casts, so it provides a starting point.

Logical allocation would permit different valid placements rather than call the current deterministic allocator. We would also introduce stack lifetimes and a refinement relation that permits differences in private allocations while preserving returned values, caller-visible memory and relevant external effects. Vellvm's infinite/finite model [^3] provides a reference for allocation elimination and resource limits. CompCert's memory injections [^4] and CompCertMC [^5] provide techniques for relating surviving allocations and reasoning about stack memory.

## Connecting the semantics

The connection to the concrete model would relate memory states and runtime values using a layout mapping from logical allocation identities to concrete addresses. Writing L and C for the logical and existing concrete semantics, P for the original LLVM program, P' for the optimised program and R for the lowered program, the intended theorem chain is

```text
L(P') <= L(P)     LLVM optimisation correctness
C(P') <= L(P')    Connecting refinement theorem
C(R)  <= C(P')    Existing lowering correctness
```

Here <= means refines. This would give C(R) <= L(P), provided the input and observation relations compose. The concrete allocator can select a placement permitted by the logical semantics. The connecting proof must also cover execution, including provenance, initial memory and observable effects. Correspondence between individual memory operations is only part of that proof.

The connecting theorem is a substantial part of the work and needs further thought. Parameterising the interpreter over memory operations, and possibly the runtime-value representation, could let us share the control-flow semantics and concentrate the proof on the differences between the memory models. I think this semantics and proof architecture could also form the basis of a paper, depending on what we develop beyond the existing approaches.

Allocation failure needs an explicit decision. Vellvm's infinite-to-finite refinement permits the finite execution to stop with out-of-memory [^3]. VeIR's current `Interp.isRefinedBy` does not allow a failing target to refine a successful source. We would therefore need an out-of-memory policy in the new connecting relation, or restrict the theorem to executions with sufficient memory. We can leave the existing refinement relation unchanged, but cannot assume that it already provides Vellvm's guarantee.

The resulting compiler theorem would relate the lowered code to the original program's logical semantics. It would not claim that mem2reg preserves the original program's deterministic concrete semantics, which need not hold. Existing concrete lowering theorems would retain their statements and guarantees, and the new connecting theorem would let us use them after a logically verified LLVM optimisation.

This would give later LLVM memory optimisations the same provenance and allocation-correspondence laws to build on. The separate layer is an architectural choice. Whether it costs less than extending the existing model directly depends on the connecting proofs. We will develop these in lock-step with mem2reg verification, proving the memory laws needed for forwarding first and adding the lifetime and allocation reasoning needed for cleanup alongside their concrete connection.

## References

[^1]: [An SMT Encoding of LLVM's Memory Model for Bounded Translation Validation](https://link.springer.com/chapter/10.1007/978-3-030-81688-9_35), CAV 2021.
[^2]: [Translation Validation for LLVM's AArch64 Backend](https://web.ist.utl.pt/nuno.lopes/pubs.php?id=armtv-oopsla25), OOPSLA 2025, Section 2.8.
[^3]: [A Two-Phase Infinite/Finite Low-Level Memory Model](https://doi.org/10.1145/3674652), ICFP 2024, particularly Sections 3.4-3.5.
[^4]: [CompCert memory-model implementation and laws](https://compcert.org/doc/html/compcert.common.Memory.html), including memory injections.
[^5]: [An Abstract Stack Based Approach to Verified Compositional Compilation to Machine Code](https://doi.org/10.1145/3290375), POPL 2019.

## Existing VeIR definitions

- [Memory and function-result refinement](https://github.com/opencompl/veir/blob/main/Veir/Interpreter/Refinement/Basic.lean).
- [Local-rewrite soundness](https://github.com/opencompl/veir/blob/main/Veir/PatternRewriter/Semantics.lean).
- [Puddle CTree soundness](https://github.com/opencompl/veir/blob/main/Veir/PatternRewriter/Puddle/CTreeValidity.lean).
- The [LLVM](https://github.com/opencompl/veir/blob/main/Veir/Dialects/LLVM/Interpreter.lean) and [GMIR](https://github.com/opencompl/veir/blob/main/Veir/Dialects/GMIR/Interpreter.lean) CTree interpreters, which share the concrete memory semantics.
