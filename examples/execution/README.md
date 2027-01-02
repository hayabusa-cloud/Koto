# When a buffer can be released

Request 7 borrows the buffer `payload`. The host issues request 8 to cancel it. Which request has to finish before the host can release the buffer? Only request 7 holds the loan. Once its final completion arrives, the endpoint can release `payload` even if request 8 is still pending.

[Endpoint](release.koto) · [Input events](release.json) · [Worker retries](#handing-off-the-last-retry) · [Buffer ownership](#moving-an-owned-buffer) · [Lost replies](#losing-a-worker-reply) · [Grant delivery](#issued-and-delivered-grants)

## Replay the cancellation

With Go 1.27 or newer and the pinned Lean toolchain installed, run the trace from the repository root.

```sh
GOWORK=off go run ./cmd/koto trace -events examples/execution/release.json examples/execution/release.koto
```

Read each completion (`cqe`) together with its token. In this trace, request 8 finishes first. The next completion belongs to request 7 and carries `"more": true`, so the first attempt to release `payload` reports `wouldBlock`. Once request 7 completes with `"more": false`, the next attempt succeeds.

The `execution` report records whether the endpoint has returned (`source_done`) and whether every request has finished (`requests_drained`). To see how the two can differ, remove one completion at a time from a copy of the [trace](release.json) and replay it.

| Completion removed | Effect on the release | Result |
| --- | --- | --- |
| None | The second attempt succeeds. | `source_done` and `requests_drained` are both `true`. |
| Final `cqe` for token 7 | Request 7 still borrows `payload`. | Koto rejects the successful release in the trace. |
| Only `cqe` for token 8 | Request 7 still finishes. The cancellation holds no loans. | `source_done` is `true` and `requests_drained` is `false`. |

In the original trace, `position` is `1` and `retired_resources` contains only `payload`. No live requests, resources or open sessions remain. With `max_noncommitting` set to `1`, Lean checks two polls, one of which had to wait. Under `execution.poll_budget`, `attempt_bound` is `"2"`, `remaining_credit` is `1` and `remaining_attempt_bound` is `"0"`. Setting the limit to zero rules out the first poll. A host completion adds no retry credit. [Polling contract](../../realization/progress.md)

## A loan across rounds

In [Round](round.koto), a player can ask to play again. The first round sends `true`, and every later round sends `false`. The player asks for one more round and then stops. Meanwhile, request 7 still borrows the banner buffer from the first round.

```sh
GOWORK=off go run ./cmd/koto trace -events examples/execution/round.json examples/execution/round.koto
```

Follow the [recording](round.json) alongside `execution.offers`. The two adjacent `7` tags are attempts to receive the same answer. Only the second attempt succeeds. The role starts the next round, sends `false` and closes the session when the player declines another round.

At position 8 the next action is a release (`next_offer` is `9`). The host has reported a result and an intermediate completion. The buffer is still in `owned`, and `blocked_by` names token 7, generation 1. Changing the last poll to `ok` would release the buffer early. Koto rejects that recording.

To finish the round, keep the pending poll and append these two entries to `events` in a copy of the file. Append one more `9` to `offers` for the retry.

```json
{"kind": "cqe", "token": 7, "generation": 1, "more": false},
{"kind": "poll", "progress": 0, "control": "ok"}
```

Now the banner appears in `retired_resources`, `source_done` is true and `live_requests` is empty. [Role trace fields and offer tags](../../realization/execution.md#recurring-roles)

The player's reply determines how long the game runs. Koto checks [one program](../../Proof/RoleProgram.lean) containing both continuations. On `true`, the server starts another turn. On `false`, it starts cleanup. Either way, the server still owns the banner. The [kernel proof](../../Proof/RoleKernel.lean) keeps the same outstanding loan through a worker change. You can also [check each turn separately](Segments.lean).

### How much work can a turn hide?

The recording includes a retry, but only the committed reply starts a new turn. Check the largest number of consecutive internal reductions the role can take across any number of rounds.

```sh
koto check -max-silent 3 examples/execution/round.koto
```

After receiving `true`, the role binds the reply, tests it and calls `Play`. That gives three internal reductions before the next offer. On `false`, closing and releasing the banner each require a visible poll. [Lower the limit to two](../../realization/roles.md#bound-internal-work) and Koto finds the same `true` reply from the role alone. The [independent source check](Checked.lean) relates the limit to the same file used to check the polling table.

For two players, the answer can depend on which updates the referee allows together. Suppose the first player needs three steps after a win and the second needs five. With one winner, five steps cover both choices. If both can win the same round, eight are necessary. A tick that reaches neither player leaves any pending steps intact.

[Broadcast.lean](Broadcast.lean) proves both cases for arbitrary step counts and arbitrarily many rounds. It also gives the [general rule](../../metatheory/realization.md#a-recurring-role) for a router with its own state.

[Residual.lean](Residual.lean) runs a different test on the generated recording. How much work could still be pending after just the events you supply? A blocked receive leaves zero steps. Receiving before sending is impossible. After a committed `true`, three steps can remain even if a final I/O completion has arrived. The completion changes what the owner holds while the player’s next turn is still pending.

Run both checks from the repository root. The first proves the composition rule. The second reads the generated declarations for Round and checks the answers against kernel execution.

```sh
out=$(mktemp -d)
koto trace -events examples/execution/independent.json -proof "$out/History.lean" examples/execution/round.koto
lake build Proof.Audit
(
  export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
  lake env lean -DwarningAsError=true -o "$out/Broadcast.olean" examples/execution/Broadcast.lean
  lake env lean -DwarningAsError=true --root="$out" -o "$out/History.olean" "$out/History.lean"
  lake env lean -DwarningAsError=true examples/execution/Residual.lean
)
```

### Record the worker and owner separately

Suppose the game moves to a new worker while the I/O owner still holds the banner. The worker can record its polls and the owner can record its completions. They need to agree on when the banner changes hands. Neither needs the other's clock.

```sh
koto trace -events examples/execution/independent.json -proof History.lean examples/execution/round.koto
```

In [this one-round game](independent.json), the first attempt to release the banner blocks. Only the successful retry has a matching `{"kind":"release","resource":"banner"}` in `owner_events`. Move that marker before the terminal completion and the owner refuses the release. Move the completion across a private poll without crossing the marker and the result stays the same.

Four polls and four owner events can proceed independently. The release takes one joint step. The report gives `service_span` as five units, and the proof covers every ordering that preserves the two local histories. To relate the reported completions to the runtime, the sender can also supply a provider counter.

To check the role's source as well, run the [independent reader](../../Proof/RoleText.lean) against the same recording.

```sh
sh examples/execution/check-role.sh examples/execution/round.koto examples/execution/independent.json
```

The [script](check-role.sh) asks Koto for a certificate and replays it against both input files. [Lean checks](Checked.lean) that the source yields the declarations and resource names used in the certificate. Then it compares the source with the [switch arms](../../Proof/EndpointGo.lean) for every finite sequence of polls. You can reuse the script with other [Boolean state roles](../../correspondence.md#from-role-text-to-a-host-call) and their traces. An unsupported source form fails the independent check.

One result, `unnamed`, replays the owner history after erasing the name on every release marker. The owner knows which buffer comes next because a checked role [releases resources in declaration order](Retirement.lean). It still needs the marker in the right place relative to the final completion. Keep the resource names in the JSON so the reader can check them against the declarations.

### Change the worker while a ballot is pending

In [this Lean example](Migration.lean), a worker saves a question and the code that will use its answer. Its successor stores a vote as a number and an inverted bit. The number is private. Any number gives the same decision, but changing the bit selects a different branch. An answer for an older ticket still fails.

While the ballot is waiting, the owner records a result for request 7. Try the two values of `more` in `settleVote`. The worker can reach the release in both cases. The owner accepts it only after the last completion. The [general proof](../../correspondence.md#independent-execution-and-representation-changes) also shows why two layout changes before the next command can be combined.

Run from the repository root with the pinned Lean toolchain.

```sh
lake build Proof.KernelFusion
lake env lean -DwarningAsError=true examples/execution/Migration.lean
```

### Recover loans from busy buffers

Suppose the provider can tell you which buffers are busy, but two requests overlap. Can you tell which request is holding up a release?

```sh
koto trace -events examples/execution/busy.json examples/execution/round.koto
```

In [this round](busy.json), `banner` becomes busy when request 7 starts. Request 8 starts and finishes while 7 is still live. The buffer stays busy throughout. Look at `execution.inventory.rows`.

| Request | Possible loans | Required loans | Evidence |
| --- | --- | --- | --- |
| 7 | `banner` | `banner` | Only 7 was live at the first busy reading. |
| 8 | `banner` | None | The readings are the same whether 8 also used the buffer or left it alone. |

The server asked to cancel 7. It still needs a terminal completion, so `blocked_by` contains 7. Try replacing the last busy reading with `[]` while keeping the events unchanged. Koto rejects the recording because 7 would have to stop borrowing the buffer before its terminal completion. See [how Koto infers loans](../../realization/execution.md#inferring-loans-from-busy-resources) for the observation contract.

### Check a frame against the provider

A correct list of loans protects a buffer, but a missing admission can make that list look empty. With one dedicated frame slot, the sender can give Koto a second way to recover the loans. Record how many backing blocks the provider has returned before each poll and once more at the end.

```sh
koto trace -events examples/execution/frame.json examples/execution/round.koto
```

In [this recording](frame.json) the first send borrows two blocks. The player declines another round, and the server closes its output. All five readings are zero. Koto reconstructs one admission, no terminal, and a pending release of `banner`. Removing the admission now fails even though the remaining polls still follow the role.

To record settlement in a copy, change only the last reading to `2` and append the following event to `events`.

```json
{"kind": "cqe", "token": 7, "generation": 1, "more": false}
```

The program is still at the release instruction. This time `blocked_by` is empty. The [live TCP example](../framed/README.md#two-rounds-share-one-frame-slot) takes these readings from `urex`. See the [single-slot contract](../../realization/execution.md#one-measured-frame-slot) before using the check with another provider.

## Which sites must observe a claim?

Three sites each watch a different pair of players. At least one site sees both attempts if two players claim the same prize. But each site misses one possible winner. Who can tell whether the round ended empty?

The [observation test](Observers.lean) asks the compiler to choose a route. Site 1 sends a single bit to site 0 on each attempt to close the round. In the first round, site 0 needs this bit to recognize a win it missed. In the next round, site 0 sees the winner directly. The example checks that an empty round cannot close and a second claim cannot succeed.

```sh
lake build Proof.RoundCoordination
lake env lean -DwarningAsError=true examples/execution/Observers.lean
```

The [round theorems](../../metatheory/realization.md#one-prize-per-round) apply to any number of players and sites. The last example in [Observers.lean](Observers.lean) uses the [general search](../../metatheory/realization.md#computing-the-tables) for a different rule. A player must join once before taking turns. Only one of three sites sees these events. The search chooses a starting state that accepts a join, then switches to a state that accepts only turns.

## Distinguish two reads with the same token

The [next trace](copied.json) uses token 7 twice. The I/O owner has already copied a completion for generation 1 when it admits generation 2 and a new worker takes over. Only generation 2 borrows `payload`. Processing the earlier completion leaves the loan intact. Replay the trace to see which completion permits the release.

```sh
GOWORK=off go run ./cmd/koto trace -events examples/execution/copied.json examples/execution/release.koto
```

These examples supply model events. Applying the result to a live I/O run requires evidence that the host reported the corresponding events. The standalone validator replays the examples. [Execution contract](../../realization/execution.md) · [Validation](../../validation.md)

## Handing off the last retry

In this [recording](retry-cut.json), request 7 still borrows `payload` when the first worker tries to [release it](release.koto). The poll returns `wouldBlock`, spending the only retry. A new worker takes over. The owner ignores a late poll from the old worker and refuses the new worker’s attempt to release the buffer early.

How much retry credit does the new worker need at ticket 2? From the repository root, check its [policy](worker-policy.json) and save the proof. These examples use `jq` to select fields from the report.

```sh
out=$(mktemp -d)
case_dir=examples/execution
GOWORK=off go build -o "$out/koto" ./cmd/koto
"$out/koto" trace -events "$case_dir/retry-cut.json" \
  -retry-policy "$case_dir/worker-policy.json" -proof "$out/RetryCut.lean" \
  "$case_dir/release.koto" > "$out/policy.json"
jq '{credit: .execution.poll_budget.remaining_credit, retry_policy}' "$out/policy.json"
```

The report shows zero credit and `retry_policy.fits = true`. Each edge in the policy is a pair `[cost, target]`. A wait costs one credit. A transfer costs zero. The worker starts in state 1, whose only edge is `[0,1]`. It can keep transferring control without spending credit. The budget gives no deadline for request 7 to finish.

| Worker entry | Maximum additional waits | Fits the zero credit at this cut |
| --- | --- | --- |
| 0 | 1, then transfer to state 1 | No |
| 1 | 0, however many transfers occur | Yes |
| 2 | Unbounded (`null`), by repeatedly waiting | No |

For entry 0, `counterexample.path` is `[[1,1]]`. The worker can spend one wait by moving to state 1. For entry 2 the report gives `{"prefix":[],"cycle":[[1,2]],"repetitions":"1"}`. One trip around this cycle exceeds the credit at this cut. Given more credit, Koto reports how many trips would exceed it.

Replay the saved certificate against the original policy.

```sh
lake build Proof.Audit
lake env lean --run "$out/RetryCut.lean" "$case_dir/worker-policy.json"
```

The worker example compares carrying spent credit with giving the peer a fresh retry. Either direction of refill by itself permits at most two waits from any state. Enable both directions and each round admits two more waits on the same pending action and loan ledger. Run `lake env lean examples/execution/retry-policy.lean` to replay the proof for any number of rounds. [Two-worker proof](retry-policy.lean) · [Polling contract](../../realization/progress.md#retry-credit-at-a-worker-handoff)

### Check the code and the policy together

Suppose the replacement worker keeps the pending release but might wait once more. Give Koto the statements that remain at the handoff and a copy of the policy starting in state 0.

```sh
printf 'release payload;\nreturn ();\n' > "$out/finish.koto"
jq '.entry = 0' "$case_dir/worker-policy.json" > "$out/one-wait.json"
"$out/koto" trace -events "$case_dir/retry-cut.json" \
  -edit "$out/finish.koto" -retry-policy "$out/one-wait.json" \
  -proof "$out/Combined.lean" "$case_dir/release.koto" > "$out/report.json"
jq '{edit, retry_policy}' "$out/report.json"
```

The code preserves the pending release, so `edit.accepted` is true. The path `[[1,1]]` spends one more credit, so `retry_policy.fits` is false. Replacing the worker neither restores credit nor ends the loan.

To check both decisions independently, give Lean the body and policy in that order, followed by a fresh output path. The comparison prints `true` when both fields match the original report.

```sh
lake env lean --run "$out/Combined.lean" "$out/finish.koto" \
  "$out/one-wait.json" "$out/decision.json"
jq -e --slurpfile replay "$out/decision.json" \
  '{edit, retry_policy} == $replay[0]' "$out/report.json"
```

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

Request 7 borrows both buffers. After its final completion, request 8 borrows `home` before the endpoint can release it. The custodian refuses the release twice, records a waiting poll and eventually accepts the release. After a worker change, a duplicate proposal arrives. The custodian rejects the stale ticket before it can release the same buffer again. [Trace input](cutover.json) · [Worker retry contract](../../realization/execution.md#worker-retries-at-a-surviving-custodian)

```sh
koto trace -events examples/execution/cutover.json examples/execution/handoff.koto
```

Look for both `away` and `home` in `execution.retired_resources` after nine events. The `execution.cutover` record shows three grants, four stale proposals and two refusals.

The first `take` keeps the original I/O owner reachable while request 7 holds both buffers. The `take-drained` after event 6 can leave that owner because both requests have settled. To see why the first move needs the owner, use `jq` to change just that grant. The next command sequence should fail at cutover row 3 with token 7, generation 1.

```sh
out=$(mktemp -d)
jq '.cutover[2].op = "take-drained"' examples/execution/cutover.json > "$out/early.json"
koto trace -events "$out/early.json" examples/execution/handoff.koto
```

For a runnable example, see how the [lobby recovers a lost poll reply](../lobby/README.md#how-the-room-is-wired).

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
out=$(mktemp -d)
GOWORK=off go run ./cmd/koto refine -layout examples/execution/exclusion.json \
  -o "$out/exclusion.lean" issuer examples/execution/testdata/issuer.go
lake env lean --run "$out/exclusion.lean" "$out/exclusion.json"
```

Both runs produce a report with `"minimum":[1]` and a composable interface with `"masked":[0,2]` and `"requirements":[[1]]`. Giving `Mark` range 1 as well makes `minimum` and `interface` null and lists `Archive` in `masked_entries`. With zero borrowing entries the minimum is an empty list. Additional Go files after `issuer` account for versions that could still have outstanding holders. The certificate includes the layout and source digests. [Model and host premises](../../realization/admission.md#reuse-after-the-issuer-exits)

When the host acquires ranges one at a time, use `acquisition.minimum` and `acquisition.order`. The input lists `Archive`'s range set as `[1,0]`. The computed order is `[0,1]`. An issuer paused after acquiring 0 can still lose the race to an owner reserving 1. After 1 is acquired, the borrower can proceed and the owner must wait. [Serial acquisition semantics](../../realization/admission.md#taking-one-range-at-a-time)
