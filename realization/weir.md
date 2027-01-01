# Replacing a receiver with unread messages

[Realization](INDEX.md) · [Exchange language](ripple.md) · [Proof audit](../examples/weir-check.lean)

A receiver may change its execution site after a post and before its matching take. Which parts of the old installation have to survive? A useful answer needs two budgets. The first counts distinct cells. The second counts possible reports from the old role. The first admits a greedy optimum. The second can express every finite graph coloring problem even on a single permutation stream.

## Local meaning and target actions

Keep the source [exchange](../examples/RipplePorts.lean) with arbitrary private state, messages and receipts. It has no command for changing an address. The compiler takes a bijective source map per wave, its inverse, and a sound lower bound `lo r` on forced reads before the incoming post. A binding now supplies a function and a separation proof. The canonical choice remains `pick`. At a given receiver the following rule describes separation.

    i < j  ∧  lo j ≤ i     implies     addr i ≠ addr j.

The [target](../examples/WeirRun.lean) takes effective steps under the current binding. Between steps it may change bindings, keeping every pending wave at its actual address. Pending means the remote post has occurred and the local take has yet to occur. A change preserves the physical store, registers and counters literally. The [invariant](../examples/WeirMachine.lean) ties this store to the dependency prefix. For distinguishable pending words, the same invariant forces the address agreement in reverse. If several words coincide this particular converse needs its discrimination hypothesis.

`erase` reflects every finite live prefix to legal events. `resume` executes any legal continuation after a compatible change. `continueAt` constructs a completion under a finite enumeration of the sites. `equivalence` gives both directions for completed executions with specified initial and final bindings, trace, replies and final state. The reverse direction may install the original assignment at entry and the requested final assignment at exit. Resume provides the stronger intermediate-state guarantee. A sequence of silent changes alone gives no fairness guarantee.

## Exact suffix compilation

At read count `k` retain waves in `[k,n)`. Wave `r` occupies the closed interval `[lo r,r]` of possible read counts. When `lo` is the exact clock, [sharp](../examples/WeirBind.lean) proves that precisely the waves covering `k` require agreement for all reachable prefixes at that count. A greatest prefix realizes them together. A smaller bound can reserve more waves than a particular route requires.

Let `tail(lo,j,i)` count the addresses whose last use before `j` has wave number at least `i` in the original greedy run. It is the minimum number of distinct addresses for `[i,j)`. The [lower bound](../examples/WeirWindow.lean) uses an overlapping set inside that window. A single assignment achieves all the window minima simultaneously. Each window can name its own set of cells. It need not use the smallest numerical labels.

A pin `(r,u)` requires wave `r` at address `u`. A legal pin lies in the suffix, covers `k` and names an address below the budget `q`. For any list of legal pins the exact admission rule is

    tail(lo,n,k) ≤ q
    for every two pins (r,u),(s,v),   r = s  iff  u = v.

Necessity follows because pinned intervals meet at `k`. For sufficiency [compact](../examples/WeirWindow.lean) indexes the used labels densely and [rebuild](../examples/WeirRepair.lean) extends the prescribed partial injection by swaps of labels. No payload travels during a swap. The resulting map remains optimal on every subwindow. `installOne` extends this finite solution to a total binding using fresh names outside the horizon. `switch` lets a receiver reserve the entire frontier without inspecting any messages.

## What must cross the handoff

A history `h` determines a sender observation `s h`, a receiver observation `v h`, a pin list and an interrupted reaction `act h : X → Y`. A report depends only on `s h`. A decoder sees `v h` and the report and chooses one assignment and one function for all histories it cannot distinguish. The contract observes every future input in `X`. Connect two sender observations if there are histories with those observations and the same receiver observation such that either

* two pins violate the equality rule, or
* an input yields different observable reactions.

A loop rules out every report. Otherwise the report must separate adjacent observations. For addresses alone [spectrum](../examples/WeirReport.lean) gives an equivalence for arbitrary inhabited history spaces. Its existence proof uses classical membership over a finite grid. The key sufficiency step is that **pairwise agreement permits a common assignment for a whole report class**. General relations with multiple allowed answers need not have this property.

[Joint synthesis](../examples/WeirLaw.lean) uses a finite presentation. Every history has a representative with the same two observations, the same action on every input and at least its pins. Supply a decidable key whose equality characterizes action equality, plus decidable observation equality. [Search](../examples/WeirSwitch.lean) tries functions on distinct represented sender observations, checks both constraints and rejects insufficient capacity. `output` builds a decoder with optimal windows for any hit. `complete` forces a hit from *any* correct bounded implementation. A fallback reaction handles unreachable observations. The proof permits infinite histories and inputs. Search can be exponential in the number of sender observations. Neither the cover nor the key is inferred for an arbitrary function.

## Why the report can be hard

[One stream](../examples/WeirCut.lean) swaps a hub with a fresh spoke at each wave. Each selected spoke can execute its own earlier exchanges and then post to the hub. The hub has taken nothing. Every subset occurs at a legal, completable prefix. Given `m` loop-free edges, use `2m` waves and addresses. In the history for a vertex, expose wave `2i` only for incident edges. Pin it at `2i` for the first endpoint and `2i+1` for the other. [The construction](../examples/WeirGraph.lean) supplies a valid old assignment for each history. With the vertex visible to the sender and no side information at the receiver, the feasible report sizes are exactly the feasible color counts.

The old binding and pending subset may vary with the history. One fixed public old binding would let all histories reuse that binding. The lower bound concerns a one-way report followed by a fixed assignment, with no further inspection, copying, waiting or negotiation. It counts symbols and cells separately from payload bytes and installation work.
