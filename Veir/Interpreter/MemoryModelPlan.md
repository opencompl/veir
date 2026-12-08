# A logical memory model for LLVM optimisations

VeIR's LLVM, GMIR and RISC-V interpreters currently share a concrete memory model. Pointers contain numerical addresses. Memory holds bytes with poison information, together with a list of allocated objects and their base addresses and sizes. The allocator chooses each new object's placement deterministically, so LLVM optimisation proofs use the same allocation and address semantics as the backend.

I propose adding logical memory semantics for LLVM optimisations alongside this model. It would record which allocation a pointer may access and permit different valid placements of objects. We would prove mem2reg using the logical semantics, then connect it to the concrete semantics through a refinement theorem so that we can reuse the existing lowering proofs. Alive2 makes a similar distinction between its LLVM memory model [^1] and the assembly-level model used by its AArch64 validator [^2].

Under the current semantics, another numerical pointer can access an allocation even if that allocation's own pointer never escapes. Removing the allocation can also change the addresses of later objects and the final memory that the refinement relation compares. For mem2reg, we need to establish allocation isolation and allow differences in private storage while preserving observable behaviour.

## Compatibility with existing work

Extending the concrete model directly would change properties that existing proofs rely on. For example, `MemoryState.isRefinedBy` requires equal allocation-object arrays, including their bases and sizes. Related memories therefore agree on access validity, but this relation cannot directly accommodate allocations that have moved or disappeared. With a separate logical layer, we could keep `MemoryState`, `Pointer`, the concrete operations and their refinement relation as they are.

The compatibility question extends beyond RISC-V. LLVM and GMIR's CTree interpreters also use the shared concrete memory operations, and the local-rewrite and Puddle soundness contracts use the existing memory and operation-result refinement relations. Leaving these definitions unchanged would preserve their contracts and existing proof clients. Applying those proofs to the logical semantics would still require a separate connection.

## Logical memory semantics

The new layer would need its own memory state and LLVM memory operations. We should reuse the existing integer encoding and byte and poison machinery where possible. Allocation IDs with offsets, as in Alive2 [^1], would let us state provenance, bounds and allocation correspondence independently of physical placement. Under a fixed valid layout, a live in-bounds logical location has a corresponding numerical address, while the logical pointer retains the provenance that determines whether an access is allowed. Numerical addresses with separate provenance information, as used by Vellvm [^3], are another option.

We need rules for storing and reloading pointers, including permitted type punning, that account for provenance. Numerical bytes alone do not record it. Pointer-integer casts and address exposure also need explicit semantics before we support them in the logical model. The 2021 Alive2 paper [^1] excludes integer-to-pointer casts, so it only gives us a starting point.

The logical allocator would specify valid placements without committing to the current allocator's deterministic choice. Stack lifetimes and the new refinement relation would let private allocations differ between source and target while preserving returned values, caller-visible memory and relevant external effects. Vellvm's infinite/finite model [^3] addresses allocation elimination and resource limits. We can draw on CompCert's memory injections [^4] and CompCertMC [^5] to relate surviving allocations and reason about stack memory.

## Connecting the semantics

We would relate logical and concrete memory states and runtime values through a layout mapping from allocation identities to numerical addresses. Let L be the logical semantics and C the existing concrete semantics. For an original LLVM program P, its optimised version P' and the lowered program R, we want

```text
L(P') <= L(P)     LLVM optimisation correctness
C(P') <= L(P')    Connecting refinement theorem
C(R)  <= C(P')    Existing lowering correctness
```

Here <= means refines. This would give C(R) <= L(P), provided the input and observation relations compose. The concrete allocator can choose one of the placements permitted by the logical semantics. Proving the connection requires an execution-level argument covering provenance, initial memory and observable effects. Showing that individual memory operations correspond will only get us some of the way there.

This connecting theorem needs substantial work. Parameterising the interpreter over memory operations, and possibly the runtime-value representation, could let us reuse the control-flow semantics and focus the proof on the differences between the memory models. I think there may also be a paper in this semantics and proof architecture, depending on what we contribute beyond the existing approaches.

We also need to decide how to handle allocation failure. Vellvm's infinite-to-finite refinement permits the finite execution to stop with out-of-memory [^3], whereas VeIR's current `Interp.isRefinedBy` does not allow a failing target to refine a successful source. The new connecting relation would need an out-of-memory policy, or we would have to restrict the theorem to executions with sufficient memory. Keeping the existing relation unchanged preserves its guarantees, but does not give us Vellvm's treatment of allocation failure.

The final compiler theorem would relate the lowered code to the original program's logical semantics. Mem2reg need not preserve that program's old deterministic concrete semantics. The existing concrete lowering theorems would keep their statements and guarantees, and we would use the connecting theorem to compose them with the LLVM optimisation proof.

Later LLVM memory optimisations could reuse the same provenance and allocation-correspondence laws. Whether a separate layer is cheaper than extending the concrete model directly depends on the connecting proofs. We will develop these in lock-step with mem2reg verification, starting with the memory laws needed for forwarding, then adding lifetime and allocation reasoning for cleanup alongside the corresponding concrete connection.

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
