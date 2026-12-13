# When can a role change?

A referee starts a round only if both tables vote yes. A revised referee always postpones the round. Both implementations read the same ballots, publish the verdict twice and release the same buffer. Once either table has queued a no, every remaining experiment gives the same result. Waiting for both tables would needlessly delay the switch.

A change request can leave the choice of evidence to the linker.

```json
{
  "format": "koto/role-change/1",
  "role": "referee",
  "source": "postpone.koto",
  "cut": "entry.json",
  "derive": true
}
```

Try this request on the [split room](../examples/lobby/split.json) from the repository root. The second table votes no. Its third commitment sends the ballot. In a room where **both** tables vote no, either third commitment suffices. The [native session example](../examples/lobby/README.md#when-either-table-can-authorize-the-change) runs both installation orders.

```sh
cd examples/lobby
koto link -replace testdata/revision/guard.json split.json
koto link -replace testdata/revision/player-change.json split.json
```

For a decision that skips irrelevant reports as it runs, add `"branches": true`. See [compiling a change into branches](role-branches.md) for an example and the exact cost of this alternative.

## Reading the decision

The JSON envelope contains a proof identity and a `koto/role-guard/1` decision. The cut locates the old and new machines and supplies one concrete snapshot. The linker also computes a condition for every cut at the **same position of the changing role**.

- `accepted` compares the roles with all inputs queued at the supplied snapshot. A successful decision gives the new `resume_pc`. A refusal gives a distinguishing port sequence. The empty sequence means their current offers or returns already differ.
- `requirements` lists clauses. Meet at least one threshold in **each** clause using committed counts from this installation. Unknown counts are zero. An empty list accepts immediately. An empty clause makes acceptance impossible while the role stays here.
- `on_pass_pc` is the address to use **only after the guard passes**. It is null exactly when no reachable cut at this position can pass. The example starts with all counts at zero. Its `accepted` flag is false and `resume_pc` is null. The host can prepare the new code immediately and use `on_pass_pc` when a report justifies the change.
- `current_publishers` gives the smallest set of participants whose **current** counts decide the condition at every reachable cut. Counts from other participants may still certify an individual installation.

For example, table 3 sends the verdict to player 1 before sending it to player 2. The player change gives this result.

```json
{
  "requirements": [[
    {"role": "table3", "position": 5},
    {"role": "player2", "position": 2}
  ]],
  "current_publishers": ["table3"]
}
```

Player 2's report suffices once it has read the verdict. Immediately after table 3 sends to player 1, player 2 can still be waiting. Only table 3's count distinguishes that cut from the preceding one.

To check a specific disclosure policy, omit `derive` and supply [`reports`](linking.md#replacing-a-role-when-some-inputs-are-already-queued). That mode checks the named FIFO prefixes. The two modes are exclusive.

## Meaning of the guard

Fix the installed finite endpoints, peer bindings, initial empty queues, capacities and changing role $r$. A stopped reference execution fixes each participant's local word. Hold $r$ after its committed past $p$. Let $a,b$ be the original and revised residuals after replay of $p$. Write $x_i$ for the number of commitments of participant $i$ and $K(x)$ for the inbox reconstructed from those counts. For each sender, take the first $x_i$ actions of its word, keep sends to $r$ and drop the entries already consumed in $p$.

For any credible vector $l$ of lower reports, the compiled guard satisfies

$$
G(l) \iff \forall x \text{ reachable with } x_r=|p|,\quad
l\le x \implies a \equiv_{K(x)} b .
$$

The equivalence observes the offer or return, peer, resources and session after every permitted future sequence of port actions. An unknown suffix allows any future input admitted by the endpoint. Failure identifies a reachable cut and an open experiment at which the roles differ. The installed peers may never perform that experiment.

At fixed $p$, advancing a sender only extends the known FIFO prefix. Consequently agreement persists. The clause form divides the count ranges at individual commitments. Agreement at the lower corner covers the entire range, even if that corner is unreachable. Otherwise a checked execution runs to a stop under the upper limits. It dominates every run within the limits. If it misses the lower bounds, the range is empty. If it reaches them and fails the comparison, it contributes a counterexample. Search can always finish by subdividing a finite range. Worst-case search and output can be exponential.

Retain just the maximal failing points $B$. A report excludes $y\in B$ when some participant has progressed past $y_i$. With $h$ the greatest reachable point while the role is held, the resulting test is

$$
G(l) = \bigwedge_{y\in B}\ \bigvee_{i:\, y_i<h_i} (l_i\ge y_i+1).
$$

Each retained point is necessary in this representation. For publisher selection, inspect the immediate successors of each $y$. If $y+e_i$ is reachable, crossing that edge changes the answer while every count except $i$ stays fixed. Conversely, any safe point beyond $y$ must advance some participant enabled at $y$. Otherwise $y$ would already be maximal under the pointwise maximum of the two vectors. This proves that the union of these participants suffices, even with all other counts set to zero.

## Composition and cost

The linker checks one replacement per request. At a common cut, independently checked roles can change together. Every finite schedule still has the same ordered queues and the same local observations in both directions. A simultaneous change of FIFO slots is then valid exactly when the [original room's depth and backpressure conditions](linking.md#changing-roles-or-queue-sizes-during-execution) hold. A separate resize check establishes those conditions.

The proof lowers the clauses to direct conditional branches. Every run performs exactly the same count reads and threshold comparisons in the same short-circuit order as a direct test. This cost model covers the decision alone. Search, report transport, parsing, deployment, physical time and host resource transfers are outside the bound.

A live installer must match the checked files and queue configuration, hold the role exclusively at the agreed position and keep custody of its host resources. Reports may arrive at different times if they are authentic lower bounds from this same execution. A stale report can delay the decision. Counts from a previous incarnation are invalid. A successful comparison never consumes a message or settles a pending I/O operation.

[Guard and compilation](../Proof/RoleGuard.lean) · [Publisher selection](../Proof/RolePublishers.lean) · [Simultaneous changes](../Proof/RolePlacement.lean) · [Certificate templates](../internal/link/guard.lean.txt)
