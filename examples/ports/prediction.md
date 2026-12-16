# Which scoreboard report can replace another?

A worker changes hosts while the scoreboards are waiting for I/O. It remembers whether the first player is ready. The second player's report may have been lost. Can the host send the team report instead?

Take three instances of the [scoreboard](testdata/score.koto). Each has played Red and released its board. The clock can still hide the final ready bit. Write `p` and `q` for the players' bits and `r` for the team bit. A grant makes one report available for prediction. Each scoreboard keeps its own requests and buffers.

| Known rule | Given `p` and `r`, recover `q` | Smallest repairs when only `p` is acknowledged |
|---|---|---|
| The team bit means the players differ | `p XOR r` | Send `q` or send `r` |
| The team bit means the players agree | `NOT (p XOR r)` | Send `q` or send `r` |
| Either rule can apply and the worker cannot tell which | Impossible | Send both `q` and `r` |

The worker must be able to predict all three reports. In the first two rows it can also reconstruct `r` from `p` and `q`. In the last row, `(p,q,r) = (0,0,0)` and `(0,1,0)` have the same `p` and `r`. Any decoder that sees only those bits has to give the same answer on both turns.

Both groups pass the same checks in isolation. When combining groups, check pairs of turns across the boundary as well. [Prediction.merge](testdata/Prediction.lean) shows how to reuse the checks within each group. Keeping the rule visible to the worker also resolves the ambiguity.

## One bit, two choices

Under the first rule, one bit suffices and zero bits cannot work. Yet there is no least set of reports to resend. The two singleton repairs have empty intersection.

Even allowing the sender to invent a new encoding leaves a limit. Any message computed from `q` alone agrees on the turns `(p,q) = (0,0)` and `(1,0)`. Any message computed from `r` alone agrees on `(1,0)` and `(0,1)`. A message computable both ways therefore agrees on `(0,0)` and `(0,1)`. The worker knows the same `p` on both turns and needs different answers. [Choices.no_common](testdata/Choices.lean) covers any deterministic message alphabet.

The same issue arises beyond parity. Fix any alphabet large enough for a correct message and allow the sender to inspect the full turn. A least informative correct message exists exactly when the worker's prior view is constant or already determines the target. Otherwise the sender can swap two symbols for just one prior value. The worker can undo that swap. Across different prior values, any two turns can therefore share a symbol in some valid encoding. A message recoverable from every encoding would have to be constant. [Payload.classification](testdata/Prediction.lean) proves this even for the smallest feasible alphabet.


## Check a proposed repair

Fix the participants, their possible joint turns, the observations the worker may receive and the point where each participant stopped. The host knows the issued grants `I` and the acknowledged subset `A`. Reports may arrive again, in any order. A repair `B` can repeat any subset of `I`. It must work even if the worker has received only `A`.

For each pair of turns, list the ways to distinguish them. A single endpoint contributes the grants required to reach its first differing answer, including a refusal. When a worker sees both endpoints, either can distinguish the pair. Keep both lists of alternatives.

For each way `u` to distinguish the pair, imagine that just the missing grants `u ∖ I` arrive later. The worker must be able to distinguish the pair using some way contained in `A ∪ B ∪ (u ∖ I)`. This test is necessary because those exact grants can arrive. It suffices because every future delivery that completes `u` contains them. [Prediction.residual and Prediction.worst](testdata/Prediction.lean) justify this finite check.

Testing only today's answers can miss a failure. With two requests borrowing the board, granting the first alone leaves the move hidden. Once the second grant arrives, a worker that missed the first may still be unable to predict the move. The [mixed example](testdata/Choices.lean) also lets a second scoreboard reveal that same distinction through a single clock grant.

A least repair exists for every acknowledged and issued pair exactly when two still unpredictable reports can never each make the other predictable. This condition is called anti-exchange. For one particular repair, try deleting each issued grant from the full batch in turn. Keep the ones whose deletion fails. If those grants together pass the test, they are the least repair. Otherwise there are several incomparable minimal repairs. [Prediction.uniform and Prediction.least_iff](testdata/Prediction.lean)

## Reproduce the check

From the Koto checkout with the [client prerequisites](../../realization/ports.md) installed, run the client tests and optionally replay the proof export.

```sh
sh examples/ports/clients.sh ports.export
lake check --from-export ports.export --paranoid
```

The [client test](testdata/clients/predictions.mjs) compares the Lean decisions with the generated TypeScript client's offer traces for every mask, future grant set and possible prior delivery in these examples. [Alternatives.single](testdata/Alternatives.lean) recovers the [one-endpoint repair](testdata/Repair.lean). The other examples concern a worker allowed to combine several reports. They assume a known population, truthful acknowledgments and intact messages. The host still enforces who may observe each report and when each resource can be released. No inference about a ready bit authorizes a release.
