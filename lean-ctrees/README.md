# lean-ctrees (tentative name)

A WIP Lean 4 implementation of a [*Choice Trees*](https://doi.org/10.1017/S0956796825100105)-like data structure,
to represent and reason about the semantics of nondeterministic programs.

`CTree/Code.lean` runs CTree programs fast on an abstract machine: [docs/machine.md](docs/machine.md)
shows how it runs, [docs/proof.md](docs/proof.md) why it is right.

### License

This project is made available under the Apache 2.0 license with LLVM exception.
Parts of this project reuse code from [Coinductive](https://github.com/ISTA-PLV/coinductive/) and from [EffectSSA](https://github.com/opencompl/EffectSSA/) with permission.
