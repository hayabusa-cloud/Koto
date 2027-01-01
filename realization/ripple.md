# Addressing an exchange under partial information

[Realization](INDEX.md) · [Lean audit](../examples/ripple-check.lean) · [Local home choice](ebb.md)

A site can reuse a cell while other sites are still working on old waves. The question is which **local reads are unavoidable before a particular remote write**. The answer determines the storage budget for an entire family of architectures.

[Static chain storage](chain-mail.md) takes a justified precedence relation as input. Here the communication dependencies supply that relation, and incomplete route information can force two waves apart even when they never coexist on the selected history.

## Local language

Let `A` range over sites, `V` over private state, `W` over messages and `R` over receipts. A [program](../examples/RipplePorts.lean) gives an initial value at each site and the following operations at each wave `r` and site `i`.

| Operand | Meaning |
|---|---|
| `send r i : V → W` | Produce a word from the old local value |
| `apply r i : V → W → V × R` | Install a result and return a receipt |
| `src r i` | Site supplying the other operand |
| `dst r` | Inverse of `src r`, supplied with both inverse laws |

The value at `r+1,i` and the receipt at `r,i` are the two projections of

    apply r i (value r i) (send r j (value r j))     j = src r i.

The functions may change every wave. The routes are fixed within a control history. The machine has an additional certified lower bound on inevitable reads. This field is a compiler input. It has no role in the value equation.

## Which messages can coexist?

A post `P(r,i)` needs only `T(r−1,i)` when `r > 0`. A take `T(r,i)` needs its local post and `P(r,src r i)`. Prefixes are finite downward closed sets in these dependencies. [Completion](../examples/RippleCut.lean) uses a decreasing rank to find an enabled event and the finite set of missing events to terminate. An exhaustive roster is needed to realize whole waves.

Fix a receiver `d`. Compute the following component of a logical clock at compile time.

    C(0,i)   = 0
    C(r+1,i) = r+1                               if i = d
             = max(C(r,i), C(r,src r i))         otherwise
    L(r)     = C(r,src r d)

At `k` completed takes at `d`, wave `r` can be pending exactly when `L(r) ≤ k ≤ r`. In fact **all** those messages can be pending together. The witness includes every post with `C(r,i) ≤ k` and every take with `C(r+1,i) ≤ k` in the horizon. [RippleClock](../examples/RippleClock.lean) proves closure, realization and completion of that cut. For two waves `i < j` a shared address is unsafe exactly when `L(j) ≤ i`. This deals with a future post reaching a receiver before its earlier post has even arrived.

## Whose information selects the address?

A history `c` fixes a route stream. At wave `r` let `o(c,r)` be the shared observation available to the address selector. It has perfect recall. Equality at `r` implies equality at every earlier wave. No order on the set of histories is assumed. Define

    B(c,r) = min { L(b,r) | o(b,r) = o(c,r) }.

[Envelope](../examples/RipplePolicy.lean) requires a lower bound and a compatible history attaining it. `finite` computes it from an enumerated observation class. `informed` gives `B = L` when the observation determines the current source function. For infinite families use a symbolic certificate. The view itself can be derived from independent local observations.

For any selector constant on observations, safety on all histories is equivalent to separating the intervals `[B(c,r), r]` on each history. To see necessity, pick a history attaining `B(c,j)`. The decisions at both `j` and any earlier `i` are unchanged there, by recall. The cut witnessing the collision lives in that history. Sufficiency follows from `B ≤ L`. The enlarged intervals need not all coexist in any single execution.

## Can endpoints do this separately?

Yes, under a precise recall assumption. Each role can have its own observation type. At each wave, connect histories if any role has the same local view in both. Take the transitive closure. Two histories in one component must receive the same address, because each edge preserves some role's deterministic choice and the roles have to agree within a history. Conversely any function constant on components factors through **each** role's local view. Components refine over time when each role remembers its earlier views.

[RippleViews](../examples/RippleViews.lean) proves that this component is exactly the shared observation required above. `attainable` establishes existence of the envelope for arbitrary history spaces. `exact` quantifies only over local decoders and asks for agreement through the horizon. Extend them by address zero after the horizon to use the uniform budget theorem.

With exhaustive lists of histories and roles and decidable equality, `via` evaluates the Warshall recurrence, `compute` minimizes the clock over the resulting component, and `table` selects any representative consistent with a local view. `synthesis` proves these particular tables work within a proposed bound iff any local functions can. The proof is uniform in the covers, roster and horizon. The recurrence is a reference implementation without memoization. Its computation is an offline expense. A producer role whose physical identity changes must still meet the recall premise for that role.

## Exact budget and online construction

A bank stores one timestamp per cell, zero for unused and `i+1` after use by wave `i`. At each wave choose the largest timestamp at most `B(c,r)`, breaking ties by lowest address. Set its timestamp to `r+1`. This is [Broniek's Nearest-Fit rule as presented by Bosek et al., theorem 4.3](https://www.dfki.de/fileadmin/user_upload/import/6562_survey.pdf#page=14) on represented intervals in right endpoint order. [RippleBank](../examples/RippleBank.lean) proves separation and compact numbering. [RippleWidth](../examples/RippleWidth.lean) proves a suffix invariant. For every `k`, the number of timestamps above `k` is bounded by the overlap at *some* `u ≥ k`. When a timestamp crosses `k`, maximality leaves a gap up to the new left endpoint. Moving the witness across this gap permits the induction.

For every finite horizon `n` and cell limit `q`, `RipplePolicy.budget` proves the equivalence

    some observable selector is safe for all histories below q
    ⇔ for every c,k, #{r < n | B(c,r) ≤ k ≤ r} ≤ q.

The proof factors through the number of used cells. `tight` attains it and `lower` bounds every overlap. `causal` shows that the same online selector works for every prefix. Under full route information, [injective waves](../examples/RippleLine.lean) need at most the roster size for any horizon. Transport distinct identities along source edges. An identity returning to the same receiver certifies a previous read. A first traversal without a return saturates the bound. Unrestricted fan-out can defeat it even for a constant route.

## One decision late

Take any function `f` with `f d ≠ d`. History `t` uses the identity except at wave `t`, when it uses `f`. One may take `f` to be a permutation. Knowing whether the exceptional wave has arrived suffices for two cells, one reserved for the exception. If only previous decisions are visible, at each wave of the history with no change yet the exception could be happening now. Its sender has learned nothing of `d`'s reads. Every such wave needs a different address. `delay` proves feasibility exactly when `n ≤ q`. Each actual execution still has at most two live messages at that receiver. The price is for choosing the address before learning the route.

## Target and cost

[The target](../examples/RipplePorts.lean) has a private counter, a private value and single-word cells. It posts without a vacancy test and reads by occupancy alone. `freeAt` and `readAt` establish that these operations neither overwrite nor misidentify an outstanding message. `specialize` installs the observable selector and preserves the entire sequence of results. [RippleExec](../examples/RippleExec.lean) lowers and reflects effective steps, preserves receipt order, and completes every reachable prefix within the horizon. A complete run executes exactly `2 × waves × sites` effective steps and drains all cells.

This counts logical posts, takes and cells. Address provisioning, routing information, progress of a blocked host, polling, physical storage, failures and communication needed to obtain the view are outside the metric. A queue with internal tags, a scheduler allowed to throttle posts or a selector observing actual completions changes the problem.
