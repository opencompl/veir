# Why the machine is right

[machine.md](machine.md) shows how the machine moves the stack. This page shows why its result is
the CTree's result: the part of [`CTree/Code.lean`](../CTree/Code.lean) after `St.adm`, on the same
run, states ①–⑭.

## 1. A state stands for a tree: `St.sem`

![](img/p-sem.svg)

```lean
def St.sem (st : St T C t) : CTree T C t := st.r.sem (st.s.sem st.c.den)
```

Put the stack back around the code and you get a tree: the part of the program the state still has
to run. `Seg.sem` puts frames back after a tree, `Handler.sem` puts a handler around it, `Rest.sem`
does both, block by block. Each takes a tree and gives a tree: a frame or a handler means nothing
until something is put inside it.

The start state `⟨c, .nil, .nil⟩` stands for `c.den`.

## 2. What we want to prove

```lean
theorem Code.run_den : c.run fh onRet onVis = CTree.run fh onRet onVis c.den
```

The machine runs by steps. A step either moves the stack (`.inr st'`) or shows something (`.inl o`):

```lean
inductive Out
  | ret  (v : t)                     -- the run is over, with v
  | tau  (i : …) (k : … → St)        -- a silent step or a choice; k gives the next state of each branch
  | vis  (i : TIn) (k : T i → St)    -- an event nobody handled; k gives the next state of each answer
  | skip (st : St)                   -- nothing to show; st is the next state
```

An output carries the next state, and `runSt` goes on from it. So a run is a few outputs with many
`.inr` steps between them:

![](img/p-path.svg)

What we want: **the outputs spell out the tree `c.den`**, node by node. Then the machine and
`CTree.run` see the same nodes and give the same result.

## 3. What an output says about the tree: `Out.Denotes`

Three things share the name `vis` (and `ret`, `tau`); this page always writes them in full:

| name | what it is | its `k` gives, for each answer |
|---|---|---|
| `Code.vis i k` | a line of the program that asks `i` | the code to run next |
| `Out.vis i k` | an output of the machine | the machine's next state |
| `CTree.vis i K` | a node of the tree | the subtree |

`Out.Denotes o x` says that the output `o` matches the tree `x`: `o` is the first node of `x`, and
`o`'s next states stand for the subtrees below it. One line per output:

```lean
def Out.Denotes : Out T C t → CTree T C t → Prop
  | .ret v, x    => x = CTree.ret v
  | .tau i k, x  => ∃ m, x = CTree.tauG i (fun y => taus m (k y).sem)
  | .vis i k, x  => x = CTree.vis i (fun y => (k y).sem)
  | .skip st', x => ∃ m, x = taus (m + 1) st'.sem
```

Here `.ret`, `.tau`, `.vis`, `.skip` are `Out.ret`, `Out.tau`, `Out.vis`, `Out.skip`. Lean also lets
you write `Out.Denotes o x` as `o.Denotes x`, which §4 does.

The τ-nodes: `CTree.tauG i K` is a τ-node, where `i` is either the silent step (one branch) or a
choice (one branch per option). `CTree.tau1 x` is the silent one in front of `x`, and `taus m x` is
`m` of them.

**`Out.vis`, on a small program.** With no handler around it,

```lean
Code.vis Read (fun n => Code.ret (n + 1))     -- read n, return n + 1
```

stands for the tree with the node `CTree.vis Read`, and below it, for each answer `a`, the subtree
`CTree.ret (a + 1)`. The machine shows

```lean
Out.vis Read k      where  k a = ⟨Code.ret (a + 1), .nil, .nil⟩
```

`k a` is the state the machine goes on from after the answer `a`, and `(k a).sem` is
`CTree.ret (a + 1)`. So `Out.Denotes` says the tree is `CTree.vis Read (fun a => CTree.ret (a + 1))`:
the event the machine shows is the root, and the state after each answer stands for that answer's
subtree.

**`Out.skip` and `Out.ret`, on the run.** The τ-nodes that `taus m` counts come from handlers: a handler turns one τ into two (§5), and the machine does not show the extra
ones. The run of machine.md stands for `c.den = τ τ τ CTree.ret 5009`, and each state for the part
of it not yet shown:

```
c.den :   τ ── τ ── τ ── CTree.ret 5009
          ├────────────────────────────┤   St.sem ① … ⑧    (.inr steps keep the tree)
               ├───────────────────────┤   St.sem ⑨        ⑧ showed Out.skip ⑨: one τ
                         ├─────────────┤   St.sem ⑩ … ⑭    ⑨ showed Out.skip ⑩: two τs
                                            then Out.ret 5009
```

`CTree.run` skips τ-nodes, so they change no result (`run_taus`).

## 4. Every step is honest: `adm_sound`

```lean
theorem adm_sound : (st : St T C t) →
    match st.adm with
    | .inl o => o.Denotes st.sem      -- an output is the tree's first node
    | .inr st' => st.sem = st'.sem    -- moving the stack keeps the tree
```

Its proof has one arm per arm of `St.adm`. On the run: ② → ③ moves the stack, and putting the stack
back gives the same tree letter for letter, so its arm is `rfl`. ⑥ → ⑦ also moves the stack, but the
two trees are written differently, so its arm rewrites one into the other with the equations of §5.
⑧ → ⑨ shows `Out.skip ⑨`, and its arm proves `St.sem ⑧ = taus 1 (St.sem ⑨)`.

<details><summary>The arms on the run, one figure each</summary>

Each figure: both states, the tree each stands for (orange: what differs), why they are equal, and
the arms of `St.adm` and `adm_sound`.

![](img/p-enter.svg)
![](img/p-bind.svg)
![](img/p-event.svg)
![](img/p-leave.svg)
![](img/p-answer.svg)

</details>

## 5. Three equations do all the work

The arms of `adm_sound` that are not `rfl` rewrite one tree into another. Below, `s` is a Seg, `d` a
handler, `r` a Rest, `x` a tree and `K` the subtrees of a node. Three facts are all they need.

**Frames do not touch the first node.** A frame waits for the value, so what the tree does first
happens before the frame:

```lean
Seg.sem_vis : s.sem (CTree.vis i K) = CTree.vis i (fun x => s.sem (K x))     -- also Seg.sem_tauG, Seg.sem_bind
```

**A handler turns one τ into two.**

```lean
Handler.sem_tau1 : d.sem (CTree.tau1 x) = CTree.tau1 (CTree.tau1 (d.sem x))
Rest.sem_tau1    : r.sem (CTree.tau1 x) = taus (r.extraTaus + 1) (r.sem x)
```

Through the `n` handlers of a Rest, one τ becomes `2^n`; `Rest.extraTaus r` is the `2^n - 1` extra ones.

**A handler replaces an event by its own program, and passes a result through.**

```lean
Handler.sem_vis : (Handler.interp h).sem (CTree.vis i K)
                    = (h i).den >>= fun o => CTree.tau1 ((Handler.interp h).sem (K o))
Handler.sem_ret : d.sem (CTree.ret v) = CTree.ret v
```

`Handler.sem_vis_inl` / `_inr` are the same for `interp_mrec`.

## 6. The `.inr` steps stop: `adm_wf`

`St.step` takes `.inr` steps until an output, by recursion:

```lean
def St.step (st : St T C t) : Out T C t :=
  match h : st.adm with
  | .inl o => o
  | .inr st' => St.step st'
termination_by st
decreasing_by exact h
```

Lean accepts it only with a proof that no state starts an endless run of `.inr` steps. In
`Code.lean`, `Adm st' st` says `st` takes an `.inr` step to `st'`, and `Acc Adm st` (Lean's
accessibility) says every run of such steps from `st` stops. `adm_wf` is `Acc Adm st` for every `st`.

No single measure shrinks at every `.inr` step: `bind` makes the code smaller but the stack bigger,
popping a frame makes the stack smaller but runs new code `f v`, and an event runs the handler's own
program, which is not part of the code at all. So there are three inductions, one per thing that
shrinks:

| lemma | induction on | covers |
|---|---|---|
| `acc_code` | the code | `bind`, `interp`, `iter`, `lift` |
| `acc_ret` | the size of the stack | `ret` popping frames and leaving handlers |
| `visAcc_all` | the handlers in the Rest | an event, which runs the handler's program with one handler fewer below it |

They call each other, always on something smaller. `acc_code` does not call the other two: it
assumes what they prove, as `StackAcc s r` ("a value handed to `s`, and an event raised above `r`,
both reach an output"), which breaks the cycle.

What makes this work: everything that could loop passes through an output. Another round of `iter`
is a τ (`iterK`), a handler's answer is `.skip`, `interp_mrec` calling itself is `.skip`.

## 7. The whole run

![](img/p-chain.svg)

* `step_sound : st.step.Denotes st.sem`: `adm_sound` along the `.inr` steps, finitely many by `adm_wf`.
* `run_sem : CTree.run … st.sem = runSt … st`: the first nodes agree, and each output's next state
  stands for the matching subtree, so the runs agree node by node. A run need not stop, so
  `CTree.run` and `runSt` are least fixpoints into a type of results ordered by `⊑` ("is less
  defined than"); `run_sem` is a fixpoint induction on each, one `⊑` each way.
* `run_den`: `run_sem` at the start state `⟨c, .nil, .nil⟩`, whose `St.sem` is `c.den`.
