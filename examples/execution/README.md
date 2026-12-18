# When a buffer can be released

Request 7 borrows `payload`. The host issues request 8 to cancel it. Even when the cancellation finishes first, the buffer stays on loan until the final completion of request 7.

[Endpoint](release.koto) · [Input events](release.json) · [Worker retries](#handing-off-the-last-retry) · [Buffer ownership](#moving-an-owned-buffer) · [Lost replies](#losing-a-worker-reply) · [Grant delivery](#issued-and-delivered-grants)

## Replay the cancellation

With Go 1.27 or newer and the pinned Lean toolchain installed, run the trace from the repository root.

```sh
GOWORK=off go run ./cmd/koto trace -events examples/execution/release.json examples/execution/release.koto
```

Follow the `cqe` events by token. Request 8 finishes first. The next completion belongs to request 7 and carries `"more": true`, so the first attempt to release the buffer reports `wouldBlock`. Once request 7 completes with `"more": false`, the next attempt succeeds.

The endpoint can return before all of the host’s requests have finished. The `execution` report tracks these two events separately. To see the difference, remove one completion at a time from a copy of the [trace](release.json) and replay it.

| Completion removed | Effect on the release | Result |
| --- | --- | --- |
| None | The second attempt succeeds. | `source_done` and `requests_drained` are both `true`. |
| Final `cqe` for token 7 | Request 7 still borrows `payload`. | Koto rejects the successful release in the trace. |
| Only `cqe` for token 8 | Request 7 still finishes. The cancellation holds no loans. | `source_done` is `true` and `requests_drained` is `false`. |

In the original trace, `position` is `1` and `retired_resources` contains only `payload`. No live requests, resources or open sessions remain. With `max_noncommitting` set to `1`, Lean checks two polls, one of which had to wait. Under `execution.poll_budget`, `attempt_bound` is `"2"`, `remaining_credit` is `1` and `remaining_attempt_bound` is `"0"`. Setting the limit to zero rules out the first poll. A host completion adds no retry credit. [Polling contract](../../realization/progress.md)

### Distinguish two reads with the same token

Token 7 can also identify two successive reads. Suppose the I/O owner changes workers after admitting the second read. A completion for the first read is already in the polling slab. Processing it leaves the second read’s loan intact until that read reaches its own final completion. Replay this sequence against the same endpoint. [Copied completion trace](copied.json)

```sh
GOWORK=off go run ./cmd/koto trace -events examples/execution/copied.json examples/execution/release.koto
```

These examples supply model events. Applying the result to a live I/O run requires evidence that the host reported the corresponding events. The standalone validator replays the examples. [Execution contract](../../realization/execution.md) · [Validation](../../validation.md)

## Handing off the last retry

A request still borrows `payload` when the first worker polls its release and gets `wouldBlock`. That spends its only retry. A new worker takes over, a delayed poll arrives with the old ticket, and an attempted release is refused. The certificate puts the successor at ticket 2 with zero credit and the original borrower still live. [Capture](retry-cut.json) · [Endpoint](release.koto)

```sh
koto trace -events examples/execution/retry-cut.json \
  -retry-policy examples/execution/worker-policy.json -proof /tmp/RetryCut.lean \
  examples/execution/release.koto
```

The [policy](worker-policy.json) proposes entry 1. Its only move transfers control back to itself without spending credit. The report gives `{"entry":1,"fits":true,"max_additional_waits":0}`. Change just `entry` to check a different worker against the same capture.

| Worker entry | Maximum additional waits | Fits the zero credit at this cut |
| --- | --- | --- |
| 0 | 1, then transfer to state 1 | No |
| 1 | 0, however many transfers occur | Yes |
| 2 | Unbounded (`null`), by repeatedly waiting | No |

For entry 0, `counterexample.path` is `[[1,1]]`. The worker can spend one wait by moving to state 1. For entry 2 the report gives `{"prefix":[],"cycle":[[1,2]],"repetitions":"1"}`. One trip around this cycle exceeds the credit at this cut. Given more credit, Koto reports how many trips would exceed it.

Replay the saved certificate against the original policy from the repository root.

```sh
lake env lean --run /tmp/RetryCut.lean examples/execution/worker-policy.json
```

The worker example compares carrying spent credit with giving the peer a fresh retry. Either direction of refill by itself permits at most two waits from any state. Enable both directions and each round admits two more waits on the same pending action and loan ledger. Run `lake env lean examples/execution/retry-policy.lean` to replay the proof for any number of rounds. [Two-worker proof](retry-policy.lean) · [Polling contract](../../realization/progress.md#retry-credit-at-a-worker-handoff)

## Moving an owned buffer

The cleanup owns two buffers. `pending` takes ownership of `held`, and `available` takes ownership of `spare`. A release of `available` can commit while the request still borrows `held`. Renaming `pending` to `final` keeps that same borrower attached to the physical buffer. The second release waits for its keyed terminal completion. [Endpoint](owned.koto) · [Host trace](owned.json)

```bash
koto ir -o /tmp/owned.kir examples/execution/owned.koto
koto trace -events examples/execution/owned.json /tmp/owned.kir
lake env lean examples/execution/ownership.lean
```

The portable graph contains release 1, release 0, and return Unit. Running the same event log with the releases reversed rejects the first successful poll. The [Lean example](ownership.lean) also returns a pair of buffers in reverse order while a descriptor stays in the caller’s residual row. With distinct incoming handles, filtering out the returned buffers reconstructs that row. Returning the pair in the other order changes the caller’s result even when neither program releases a buffer.

The same example runs a host experiment that counts successful polls with one handle held on loan. Holding `held` allows one commit when `spare` goes first, and zero in the reverse order. The [general result](../../Proof/LoanObservation.lean) proves this family of tests distinguishes every unequal pair of well-formed release sequences.

## Pending loans at a handoff

One request borrows both the home and away buffers. A received vote chooses their release order. The [trace](handoff.json) records a result, cancellation, a separate control completion and an intermediate report before the away-first vote commits. [Endpoint](handoff.koto)

```bash
koto trace -events examples/execution/handoff.json examples/execution/handoff.koto
```

The report shows one live key, `(7,1)`, with `slots: [1]` in its release table. The successor may close the session. Its release of `away` must wait for the target's own terminal report. Once that arrives, both buffers can be released. Replaying the prefix immediately before the vote yields `[0,1]` because either arm can still run. The physical borrower retains both buffers across the cut. [Execution contract](../../realization/execution.md#release-decisions-after-a-handoff)

In the finite model, a sequential cleanup of `m` distinct buffers gives a single request `m+1` possible outcomes. It can first block at any buffer or allow every release. With `n` known independently completable requests, all `(m+1)^n` combinations are reachable using distinct positive request tokens. Every handoff encoding that preserves future acceptance must distinguish them. Recording one of the `m+1` possibilities per key attains this count. Run `lake env lean examples/execution/handoff.lean` to check reachability and injectivity of any sufficient encoding. [Proof](handoff.lean)

## Changing the referee while a vote is outstanding

After one table votes, the original referee still requires both votes. The revision lets the first table decide. A negative first vote permits the change for every remaining host history, including waits and reports about the borrowed ballot. After a positive first vote, receiving a negative second vote exposes different next sends. The runnable proof checks this boundary and reads the shipped 13-instruction referee image. [Referee proof](referee-cut.lean) · [Multiplayer revision](../lobby/README.md#revise-the-referee-during-a-round)

```sh
lake env lean examples/execution/referee-cut.lean
```

## Losing a worker reply

The same endpoint can release both buffers when workers retry. One request borrows both buffers. After its terminal arrives, a fresh request borrows the home buffer before its release. The custodian refuses the release twice, records a waiting poll, later accepts the release, and suppresses its duplicate after a worker change. The nine physical events finish with both buffers retired. The checked schedule contains three grants, four stale proposals and two refusals. [Trace input](cutover.json) · [Worker retry contract](../../realization/execution.md#worker-retries-at-a-surviving-custodian)

```sh
koto trace -events examples/execution/cutover.json examples/execution/handoff.koto
```

The first `take` keeps the original I/O owner reachable while request 7 holds both buffers. The `take-drained` after event 6 can leave that owner because both requests have settled. Changing the first grant to `take-drained` makes Koto reject the move at row 3 and identify request 7, generation 1.

A capture can end before the requested release ever succeeds. In the short prefix the worker has received the vote and closed the session. Address 2 offers release of the home buffer, but request 7 still borrows it. The final inline proposal records one refusal. The live request and ticket 2 both survive. [Three-event capture](blocked.json)

With `n` independent live requests, `m ≥ 1` distinct buffers and zero through `b` identical observable waiting polls, exactly `(m+1)^n (b+1)` recovery descriptions are needed on the single-loan family above. Every combination reaches the same source and the same ledger. A stored pair of the loan assignment and the wait count attains that size. For two requests, two buffers and at most two waits, that is 27 descriptions. Run `lake env lean examples/execution/handoff.lean` to check joint reachability and the lower bound. [Example proof](handoff.lean) · [General characterization](../../Proof/CutoverEquivalence.lean)

### Saving before a callback

One outstanding request borrows one of eight buffers. The endpoint releases the buffers in order. A callback will name two candidates and guarantees that one of them is the borrowed buffer. If the writer saves before learning the pair and every pair is possible, it needs eight distinguishable messages, or three fixed-width bits. Any two borrowers can be told apart by polling releases through the earlier buffer. If the writer also knows the pair when it saves, one bit identifying the first or second candidate suffices. The comparison excludes the pair supplied by the callback and the physical backing kept by the custodian. [Reachable program and proof for any number of buffers](handoff.lean)

## Outstanding permissions

Run the one-buffer endpoint with a [two-site admission contract](admission.json) and its [grant and seal messages](permissions.json).

```sh
GOWORK=off go run ./cmd/koto trace -admission examples/execution/admission.json \
  -events examples/execution/permissions.json examples/execution/release.koto
```

East and West report different generations of token 7. The release succeeds with both grants outstanding. Changing both West messages to generation 1 makes release fail even with zero admitted requests. The report identifies the request that can still use both permissions. [Semantics and proof](../../realization/admission.md)

## Issued and delivered grants

The archiver writes the payload while East's grant has arrived and West's is still in transit. Both sites have issued the same key. The first release poll waits. The issuer receives East's grant, writes the protected slice and returns its buffer to the caller to retain through completion. After the terminal is reported, the endpoint releases the payload and the marker writes an independent byte. [Go issuer](testdata/issuer.go) · [Physical events](issued.json)

```sh
GOWORK=off go run ./cmd/koto trace -issuer examples/execution/testdata/issuer.go \
  -events examples/execution/issued.json -proof /tmp/issuer.lean examples/execution/release.koto
```

The derived binding contains one borrowing route, `Archive` with `["east"]`. Delivering West to the same key before the recorded admission makes the issuer refuse that call. At the release boundary, the potential write still depends only on the issued East grant. [Source fragment and delivery semantics](../../realization/admission.md#deriving-routes-from-a-go-issuer)

## Choosing exclusions

`Archive` holds ranges 0 and 1. The independent `Mark` holds ranges 0 and 2. Both can use the same destination file. To decide whether a holder could still borrow `payload`, the owner needs just range 1. [Host layout](exclusion.json) · [Issuer bodies](testdata/issuer.go)

```sh
GOWORK=off go run ./cmd/koto refine -layout examples/execution/exclusion.json \
  -o /tmp/exclusion.lean issuer examples/execution/testdata/issuer.go
lake env lean --run /tmp/exclusion.lean /tmp/exclusion.json
```

Both runs produce a report with `"minimum":[1]` and a composable interface with `"masked":[0,2]` and `"requirements":[[1]]`. Giving `Mark` range 1 as well makes `minimum` and `interface` null and lists `Archive` in `masked_entries`. With zero borrowing entries the minimum is an empty list. Additional Go files after `issuer` account for versions that could still have outstanding holders. The certificate includes the layout and source digests. [Model and host premises](../../realization/admission.md#reuse-after-the-issuer-exits)

When the host acquires ranges one at a time, use `acquisition.minimum` and `acquisition.order`. The input lists `Archive`'s range set as `[1,0]`. The computed order is `[0,1]`. An issuer paused after acquiring 0 can still lose the race to an owner reserving 1. After 1 is acquired, the borrower can proceed and the owner must wait. [Serial acquisition semantics](../../realization/admission.md#taking-one-range-at-a-time)
