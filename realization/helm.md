# Which work does a local result require?

[Realization laws](INDEX.md) · [Standalone proof audit](../examples/helm-check.lean) · [Ordered receivers](furl.md)

A request names the next publication at a site. A repeated name asks for another publication there. The list order gives a scheduling preference. The specification observes a prefix at each site. It can compare the prefixes, but does not observe the order of two different sites’ steps.

## Local syntax and transitions

[HelmCell](../examples/HelmCell.lean) takes a function for each actor from its private state to a head instruction. Each wire is a triple of writer, reader and channel name. Its fixed capacity is a natural number. Its contents are an ordered list, initially any supplied residual. On a successful step only the actor’s register and its selected wire can change.

| Head | Successful step | Otherwise |
|---|---|---|
| `send j p x r` | Append x to (self,j,p) and continue in r | Wait for j if full |
| `read j p k` | Remove the front x of (j,self,p) and continue in k(x) | Wait for j if empty |
| `give y r` | Publish y and continue in r | Always enabled |
| `halt` | None | Permanent stop |

An empty zero-capacity queue blocks both actions. A supplied nonempty residual can still drain even if its length exceeds the configured capacity. There is no implicit rendezvous. Read continuations may choose arbitrary later destinations and instructions. No bound on the number of sites, local state space, program length or recursion depth enters the scheduling theorem. Local functions must produce a head.

[The abstract machine](../examples/HelmHead.lean) requires three laws. Distinct enabled sites preserve one another’s labels and reach the same state in either order. A blocked head is unchanged by every site except its named owner. A stopped head remains stopped. The compiler proves these obligations for the syntax above. Two writes to a single FIFO would have the same actor, as would two reads. With simultaneous read and write on one wire, its old list is nonempty and has room. The read returns the old head in both orders. Branching on an empty probe or racing unrelated queues would require a different argument.

## Extract a least execution

`pull` follows the owner chain from the first pending request until a ready instruction appears. Execute the instruction, discharge one matching request if its label is marked, and repeat. The budget bounds successful steps. At each iteration it also bounds how far to search that iteration’s chain. Failure at budget b means no completion within b successful steps. Infinite impossibility does not follow from a single failure.

The strict inequality in [before](../examples/HelmHead.lean) is the key. Any execution reaching a blocked actor contains an earlier step at the named site. Truncate there and recurse. Thus even an infinite population needs no precomputed rank. If a solution fits b, the chain reaches a required ready head within b inspections. By [front](../examples/HelmTrace.lean) move its first occurrence to the front of any successful trace. Both its label and its continuation are preserved.

For the output x of [solve](../examples/HelmSolve.lean) and any other covering execution y there is a residual r such that

    y ≡ x ++ r                 by swaps at distinct sites
    view(i,y) = view(i,x) ++ view(i,r)
    final(y) = execute(final(x),r)

The last equation means the residual is executable and reaches that state. All successful labels, including internal reads, are retained. Every additive nonnegative price on these labels is minimized at once. This comparison fixes the program, state and capacities.

## Compose demand before executing it

For two attainable requests g and h at the **same cut**, let their join request the larger multiplicity at each site. [HelmShare.merge](../examples/HelmShare.lean) proves the exact law

    work(g ∨ h,i) = max(work(g,i), work(h,i)).

Work is the length of the entire local trace at i. [Join](../examples/HelmJoin.lean) aligns any two executions. A common step is performed once. A step absent from the other schedule commutes past it. The constructed union attains the maximum. Factorization gives the matching lower bound. A sum of demands at the same site asks for later results and obeys a different rule.

This is exact sharing even for private actions. In a fresh matched pair, the sender’s next publication needs its send and its publication. The receiver’s needs that send, a read and a publication. Both together need four actions. The common send contributes once.

## Observation and replacement

[HelmContract](../examples/HelmContract.lean) lets a projection return either a visible value or no value. Take exactly the requested number of visible values at each site. Every covering execution gives the same window, so one run decides any predicate on that window when the bound suffices. The result excludes timing, intermediate queue inspection and global completion order.

At the end of a finite interval, subtract publications from the outstanding request. Run the old solver on this residual. Use the returned length as the new solver’s budget. A successful recheck establishes work nonincrease. Compare the two residual windows to establish safety. [check and compose](../examples/HelmContract.lean) justify this test through any finite sequence of certified changes reaching the goal. A change may replace local state, pending words and the rest of the code. A common logical interface and carrier types are required. Explicit sums can encode alternative private representations. The certificate protects only the requested window. It does not implement a state converter.

[HelmChange.criterion](../examples/HelmChange.lean) gives the exact progress condition for an infinite sequence of such nonincreasing intervals starting with a feasible demand. From every pending checkpoint some later interval must actually execute the ready site found by following the then-current first request. Any interval preserves the remaining upper bound. A serving interval decreases it by at least one. Conversely, the interval paying the final outstanding request must have served its requisite head. Reinstalling indefinitely while skipping that step can prevent progress. On a fixed machine [weak fairness](../examples/HelmLive.lean) suffices for every reachable finite, extension-stable, shuffle-invariant test.

## A compiler with no extra successful actions

[HelmPair](../examples/HelmPair.lean) lowers changing pairs to local producers and consumers. A sender computes one value and uses it locally as well. A receiver applies its continuation to the value it reads. Both publish. The next wave may change the pairing and direction. [HelmRound.minimal](../examples/HelmRound.lean) charges exactly four actions per pair for all results of a drained wave. The last publication at every site rules out leftover work in the canonical witness.

[HelmSeries](../examples/HelmSeries.lean) constructs the witness by filtering a complete duplicate-free roster for senders. An involutive matching, opposite roles and positive capacity on used wires suffice. Each pair drains its wire. The witness iterates for arbitrary state and wave count. Joining with an arbitrary prefix proves safety despite overlap. Weak fairness gives one checkpoint covering all participants for every finite horizon.

The solver and its trace can be erased for this fragment. Workers consult local state and their generated role, perform one wire operation, publish and advance. The equality counts successful source and target actions. It excludes search, protocol comparison, failed probes, queue storage, controller traffic, system calls, scheduling, crashes and elapsed time. No optimality over every possible implementation or an unrestricted session calculus is implied.
