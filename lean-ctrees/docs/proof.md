# Why the machine is right

[machine.md](machine.md) shows how the machine moves the stack. This page shows why the result is
the CTree's result: the part of [`CTree/Code.lean`](../CTree/Code.lean) after `St.adm`. It uses the same run
and the same states ①–⑭.

![](img/p-chain.svg)

Two facts about single steps, `adm_sound` and `adm_wf`, give the whole theorem. The rest of this page
is those two facts.

## 1. A state stands for a tree: `St.sem`

![](img/p-sem.svg)

```lean
def St.sem (st : St T C t) : CTree T C t := st.r.sem (st.s.sem st.c.den)
```

`Seg.sem` puts frames back after a tree, `Handler.sem` puts a handler around it, `Rest.sem` does
both, block by block. Each takes a tree and gives a tree, because a frame or a handler means
nothing until something is put inside it.

## 2. Every step is honest: `adm_sound`

A step either returns the next state (`.inr`) or shows something (`.inl`). For each, Lean checks a
claim about `St.sem`:

| step | claim |
|---|---|
| `.inr st'` | `st.sem = st'.sem` |
| `.inl (.ret v)` | `st.sem = ret v` |
| `.inl (.vis i k)` | `st.sem = vis i (fun a => (k a).sem)` |
| `.inl (.tau i k)` | `st.sem = tauG i (fun y => taus m (k y).sem)` for some `m` |
| `.inl (.skip st')` | `st.sem = taus (m + 1) st'.sem` for some `m` |

This table is `Out.Denotes`. One figure per kind of step; orange is what differs.

![](img/p-enter.svg)
![](img/p-bind.svg)
![](img/p-event.svg)
![](img/p-leave.svg)
![](img/p-answer.svg)

## 3. Three equations do all the work

Every "=" above is one of three facts, each a few lemmas in `Code.lean`:

**Frames do not touch the head node.** A frame waits for the value, so whatever the tree does first
(an event, a choice) happens before the frame:

```lean
Seg.sem_vis : s.sem (vis i K) = vis i (fun x => s.sem (K x))       -- also Seg.sem_tauG, Seg.sem_bind
```

**A handler turns one τ into two.**

```lean
Handler.sem_tau1 : d.sem (tau1 x) = tau1 (tau1 (d.sem x))
Rest.sem_tau1    : r.sem (tau1 x) = taus (r.extraTaus + 1) (r.sem x)   -- 2^(handlers) τ in all
```

**A handler replaces an event by its own program, and passes a result through.**

```lean
Handler.sem_vis : (interp h).sem (vis i K) = (h i).den >>= fun o => tau1 ((interp h).sem (K o))
Handler.sem_ret : d.sem (ret v) = ret v
```

`Handler.sem_vis_inl` / `_inr` are the same for `interp_mrec`.

## 4. The `.inr` steps stop: `adm_wf`

`St.step` skips `.inr` steps until an `.inl`, so it needs that no state starts an endless run of
`.inr` steps. Look at what each `.inr` step does:

| `.inr` step | why it cannot repeat forever |
|---|---|
| `bind`, `interp`, `iter` | the code gets smaller: they run a piece of it |
| `ret` pops a `bind` frame | runs `f v`, a new piece of code, but the Seg is one frame shorter |
| `ret` leaves a handler | the Rest is one block shorter |
| an event goes to a handler | runs the handler's program, but **one handler fewer** is below it |

Everything that could loop passes through an `.inl`: going round an `iter` is a τ (`iterK`), the
answer of a handler is `.skip`, `interp_mrec` calling itself is `.skip`. So between two `.inl`
steps the machine only takes things apart.

In `Code.lean` this is three inductions:

| lemma | induction on | covers |
|---|---|---|
| `acc_code` | the code | `bind`, `interp`, `iter`, `lift` |
| `acc_ret` | the size of the stack | `ret` popping frames and blocks |
| `visAcc_all` | the handlers in the Rest | an event running a handler's program |

`adm_wf` puts them together.

## 5. The whole run

```lean
theorem step_sound (st : St T C t) : st.step.Denotes st.sem
theorem run_sem    (st : St T C t) : run fh onRet onVis st.sem = runSt fh onRet onVis st
theorem run_den    (c : Code C T t) : c.run fh onRet onVis = CTree.run fh onRet onVis c.den
```

* `step_sound`: `adm_sound` along the `.inr` steps, which `adm_wf` says are finitely many.
* `run_sem`: `runSt` and `CTree.run` agree, output by output; a `.skip` or a `taus` is skipped by
  both (`run_taus`). Proved as two `⊑` by fixpoint induction.
* `run_den`: `run_sem` at the start state `⟨c, .nil, .nil⟩`, whose `St.sem` is `c.den`.
