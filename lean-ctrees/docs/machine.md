# How the machine runs `Code`

The machine in [`CTree/Code.lean`](../CTree/Code.lean). [proof.md](proof.md) shows why it computes what the CTree does. A state is the code being run and a stack.
The stack is cut at the innermost handler: above the cut is the **Seg**, below it the **Rest**.
Orange is what moved in this step.

Each box is tagged with its Lean constructor:

| box | constructor | fields |
|---|---|---|
| `f = inc` | `Seg.bind f k` | `k` is the frames below it |
| `Seg.resume` box | `Seg.resume kont s d k` | `s` is the saved Seg drawn inside, `d` the saved handler, `k` the frames below the box |
| purple row and the frames under it | `Rest.cons d s k` | `d` the handler, `s` the frames under it, `k` the blocks below |
| `empty` | `Seg.nil` / `Rest.nil` | every list ends in `.nil`, drawn only when the list is empty |

## 1. `ret` and `bind`

```lean
(ret 1 >>= inc) >>= times10        -- inc n = ret (n + 1), times10 z = ret (10 * z)
```

![](img/m-bind-push.svg)

Once more for `inc`, then:

![](img/m-bind-pop.svg)

## 2. Two handlers

```lean
interp answerLookup (
    interp answerAsk (vis Ask ret >>= inc >>= double >>= add5)
    >>= add100 >>= triple)
>>= times10 >>= sub1

answerAsk    Ask    = vis Lookup ret      -- asks the next handler out
answerLookup Lookup = ret 30
```

30 → 31 → 62 → 67 → 167 → 501 → 5010 → **5009**.

### Building the Rest

![](img/m-enter-1.svg)
![](img/m-enter-2.svg)

③ → ④: two binds push `add100`, `triple`, as in ① → ②.

![](img/m-enter-3.svg)
![](img/m-enter-4.svg)

### An event

![](img/m-event-1.svg)
![](img/m-event-2.svg)

### The answer

![](img/m-answer-1.svg)
![](img/m-answer-2.svg)

The answer is `.skip`, not `.inr`: `CTree.interp` has a `tau1` after each answer
(`interp h (vis i k) = h i >>= fun o => tau1 (interp h (k o))`), and the machine does not take it.

⑩ → ⑪: `inc`, `double`, `add5` pop as in §1: 30 → 67.

### Leaving

![](img/m-leave-1.svg)

⑫ → ⑬: `add100`, `triple`: 67 → 501.

![](img/m-leave-2.svg)

⑭: `times10`, `sub1`: 5009.
