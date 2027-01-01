# Accounting for hidden work

[Lean](../Proof/SplitWork.lean) · [FIFO observations](order-mail.md) · [Proof map](../correspondence.md)

A publication can start work that overlaps later publications. Requiring the next public step to wait for a full drain can hide useful executions. Counting only public steps can hide a host that works forever and never answers. A natural number at each host state handles both problems.

## Judgment

Take a source transition relation L over states S and labels A. Let T be the host state, M its modes, R a relation from T to S, D the residual work in a host state and P the charge of a public event. The judgment is `Refines L host R D P`. Its premises hold at every related pair and in every mode.

| Transition | Obligation |
|---|---|
| Internal | Keep the source state and decrease D by exactly one |
| Publish a | Match one L-step, preserve R at the new states and increase D by P(a) |
| D positive | Some internal transition is enabled |
| D zero | Every L-step is available with the same label and related destination |

The trace observer erases only internal transitions. A policy has an arbitrary history type H. It chooses a mode from the history and present host state, then updates H after seeing the transition. This permits state-dependent replacement after any individual operation. The mode changes themselves consume no transition. Policy choice does not determine which enabled action runs.

## Exact cost and behavior

For every finite host run of k transitions from t to u with visible word w, `balance` gives a matching source path and

```text
k + D(u) = D(t) + Σ[a in w] (1 + P(a)).
```

Each visible event pays for its own step and its internal work. No assumption of quiescence appears on either side. In particular a segment with no public event has length at most its initial D. An infinite silent suffix is impossible.

Conversely `drain` chooses an enabled hidden transition at each positive debt and reaches zero in exactly D steps, with the policy updated at each transition. Induct on the source trace, draining before each offer and once at the end. This constructs `realize` and the reverse direction of `exact` for *the same* policy, including histories that depend on intermediate host states. Thus the sets of finite public futures coincide from every related pair. At deadlock D is zero and the source is stuck, and conversely (`stuck`).

## Composition and replacement

In `Both` each side can do its own hidden work. A common public event synchronizes them. The new relation is componentwise. Residual potentials add and the price of a public action is the sum of its two prices. The visible step is counted once. The proof of `compose` needs neither an interleaving bound nor a fixed ratio of internal rates. The sides have separate hidden steps. A shared buffer needs its own progress argument if it blocks those steps.

`replace` permits distinct state spaces, modes, history types and costs on the two sides. If both states represent the same source state, the sets of public continuations agree. Installation must actually produce a related target state. The theorem supplies neither a state copier nor cancellation of external effects.

These are semantic results for arbitrary types. They do not establish per-action fairness under infinite public activity, an effective scheduler for an arbitrary relation, wall-clock time or machine instruction cost. The work units must be justified by a separate implementation argument.
