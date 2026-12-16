# Finite protocols

A player sends a turn to the court. The court can read the turn before the transport has finished using its frame. These two facts matter at different points. The court may select a move as soon as it receives the turn. It may reuse the frame only after the player can delegate it.

The [player](../examples/ports/player.koto) and [court](../examples/ports/court.koto) describe their own actions. A [manifest](../examples/ports/pair.json) names their peers. Each endpoint can be checked and compiled on its own.

```koto
protocol Court {
  type Move = Red | Blue | Scout;
  type Turn = (move: Move, ready: Bool);
  type Event = Idle | Play(Turn);
  recv Event as event;
  accept buffer packet;
  let selected = match(event, Idle: Red, Play(turn): turn.move);
  send selected using packet;
  close;
  release packet;
  return selected;
}
```

## One decision per message

`type` declares a nonempty sum of named alternatives or a nonempty ordered product. Payloads and fields use earlier declarations, `Unit` or `Bool`. Types and constructors have distinct names within the endpoint. A constructor takes zero or one value. A product takes one argument per field, in declaration order. Use `let` for a local expression and `.field` for projection. A `match` lists all alternatives in declaration order. Each arm returns the same type. Its payload name is local to that arm.

Products use mixed radix with the first field most significant. A sum concatenates its alternatives in order. Every declared type has between 1 and 4,294,967,295 inhabitants. A rank is a zero-based index below this count. At the host boundary it fits in a `uint32`. The transport chooses the wire representation.

| Event | Rank | Returned move |
|---|---|---|
| `Idle` | 0 | `Red` |
| `Play(Turn(Red, ready))` | 1 or 2 | `Red` |
| `Play(Turn(Blue, ready))` | 3 or 4 | `Blue` |
| `Play(Turn(Scout, ready))` | 5 or 6 | `Scout` |

A receive commits one whole value. In this example a transport can carry the rank in three bits. Rank 7 has no meaning. The host should reject invalid frames before reporting success. A machine that receives an invalid committed rank stops at an invalid position so it cannot consume another frame in its place.

Use a finite protocol when the sequence of calls is fixed and decisions determine data. The [branching fragment](branching.md) supports conditional control. [Recurring roles](roles.md) support stateful repetition and exchange bits.

## Ownership and composition

Declare initial slots with `resource buffer name;` or `resource fd name;` after the types. A slot has one local name throughout its lifetime. The following rules apply at a successful poll.

| Instruction | Effect |
|---|---|
| `acquire buffer frame;` | Obtain a fresh token from the provider. |
| `send value using frame;` | Commit the message while retaining the token. |
| `recv T as x;` | Bind the accepted rank to `x`. Both message forms allow an optional `using` slot. |
| `delegate frame;` | Give up the claim to the named peer. |
| `accept buffer packet;` | Receive that claim under a fresh local name. |
| `close;` | End communication. Only releases and the final return may follow. |
| `release packet;` | Return an owned token to its provider. |
| `return value;` | Finish with no outstanding slots. This takes no host call. |

Either resource kind can be acquired or accepted. A slot cannot appear inside a value. Both delegation and release require the last physical user to have finished. A host can implement addressed transfers and exclusive loans with [custody](../custody/slot.go). The owner must serialize these operations, authenticate the receiver and supply genuine completion evidence. A Go pointer obtained under a loan must stay within that loan.

Run the following commands at the Koto source root.

```sh
koto check examples/ports/court.koto
koto ir -o court.kir examples/ports/court.koto
koto ir -check -o court.kir examples/ports/court.koto
koto link -protocol -max-noncommitting 2 examples/ports/pair.json
koto trace -events examples/ports/history.json examples/ports/player.koto
```

Each peer list has one entry for each send, receive, delegation and acceptance in local order. The linker schedules an exchange when both participants name each other and their operations agree. Message schemas include nominal type and member names, order and nested dependencies. Unused local declarations have no effect. A transfer matches on resource kind. The checker rejects circular waits, unpaired actions and unequal schemas. The schedule witnesses one rendezvous execution given distinct initial resources and fresh allocations.

Both participants return `Scout` at rank 2. Token 1 moves from `frame` to `packet` before the reply. The joint plan has ten host calls. If each action can fail to commit at most twice before succeeding, thirty attempts suffice. At the worst allowed service rate the last action [still needs its commit after attempt 29](../examples/ports/testdata/Boundary.lean). This counts polls. A latency promise also needs a bound on the time to service each poll and schedule each participant.

### Replay a protocol image

The first element of `court.kir` is the format tag `koto/protocol/1`. The rest of the array contains the original source and the normalized interface. Koto checks the canonical encoding byte for byte, including whitespace.

Use the matching Koto proof library to replay the exported image with its companion. The second invocation also compares the original source file with the embedded source.

```sh
lake build Proof
lake env lean --run court.kir.proof.lean court.kir
lake env lean --run court.kir.proof.lean court.kir examples/ports/court.koto
```

### Replay the peer assignments

Suppose two players send identical turns to two courts. Swapping the courts can leave every message and verdict unchanged. The certificate checks the peer at **each exchange**, so a player who names the east court first must reach it first. A transfer also consumes one entry in the peer list. Acquiring or releasing a frame consumes none.

Save the certificate and replay it from the Koto source root. Use the same Koto revision for the CLI and proof library.

```sh
lake build Proof
proof=$(mktemp -d)/Pair.lean
koto link -protocol -max-noncommitting 2 -emit-lean examples/ports/pair.json > "$proof"
lake env lean -DwarningAsError=true --run "$proof" examples/ports/pair.json
```

The `partners` theorem gives the next declared peer on both sides of any exchange in the plan. Running the certificate also reopens the manifest and every named program, checks their exact bytes and resolves the peer names again. Relative paths start in the manifest directory. An absolute path names the same file wherever the manifest is stored. The JSON report identifies the manifest by `manifest_sha256` and each participant's program by its digest in `sources`. A live host must still deliver each message and transfer to the checked peer.

## Check a running game

Suppose the player reports sending `Play(Turn(Scout, true))` and the court reports receiving `Play(Turn(Scout, false))`. Each history makes sense on its own. Both participants even return `Scout`. The readiness bit still matters. The two histories disagree about the turn.

Use `-calls` to check the [two local histories](../examples/ports/calls.json) against one link. The [generated machines](../examples/ports/testdata/table_test.go) play the turn and compare their host observations with this file.

```sh
koto link -protocol -max-noncommitting 2 -calls examples/ports/calls.json examples/ports/pair.json
```

The schedule and `returns` describe the complete plan. The `execution` field describes how far each participant actually got. Here the player needed seven polls and the court needed six. Two retries of the delegation and one retry of the acceptance account for the three extra polls. The worker changed on each side. Both roles finished and the host released the frame.

### Inspect a partial history

Each participant can report a different stopping point. Keep the first eight events of the player and the first two of the court. The player has delegated the frame. The court has tried to accept it once and is still waiting.

```sh
cut=$(mktemp)
jq '.roles[0].events |= .[:8] | .roles[1].events |= .[:2]' examples/ports/calls.json > "$cut"
koto link -protocol -max-noncommitting 2 -calls "$cut" examples/ports/pair.json | jq .execution
```

At this cut, the court already has the message at rank 6. The frame is still in transit. The `in_flight` entry traces ticket 1 from player position 2 to court position 1. Neither party can use the frame until the court accepts it.

### Which call can commit next?

`execution.next` gives one entry per unfinished participant in manifest order. Here the court can accept ticket 1. The player must wait for the court to send its reply at position 2. Positions count committed calls from zero. The listed `rank` and `ticket` describe what a successful poll would carry. Record a message's observed rank in `value` when the host actually completes the call.

| Player events | Court events | Frame | What can commit now |
|---|---|---|---|
| 3 | 0 | On loan at the player | The court can receive the turn. |
| 6 | 2 | Still on loan after a worker change | Both roles are waiting. |
| 7 | 2 | Back with the player | The player can delegate the frame. |
| 8 | 2 | In transit | The court can accept the frame. |
| 8 | 5 | Held by the court | The player can receive the reply and the court can close. |
| 10 | 7 | Released | Both roles have returned. The list is empty. |

Change `.[:8]` to `.[:6]` in the command above. The court's `waiting_for` names the missing delegation. The player's `blocked_by` names request 7, generation 1, at the original I/O owner. Only requests borrowing the slot being released or delegated appear there. The same loan allowed the earlier send using the frame.

The player has zero `retries_left`. Its seventh event ends the loan without consuming a poll. Delegation can now succeed, although another stall would exceed the allowance. The court still needs that delegation. A later report can include both calls if the player delegates first.

A true `can_commit` means that the reported loans and the linked order permit the prescribed success at this stopping point. The host still has to provide it.

### How far can play continue?

`execution.rounds` groups the remaining calls that can commit while the current loans stay in place. Each name advances that participant by one call. Read the call at its current position in the linked schedule, then increment the position. Within a round the participants can run in any order. A receiver can use a delivery from a previous round or one already in flight at the cut.

Try the same match immediately before and after the player delegates the frame. At seven player events the transport has finished borrowing it. At eight the player has also committed the delegation.

```sh
cut=$(mktemp)
for n in 7 8; do
  jq --argjson n "$n" '.roles[0].events |= .[:$n] | .roles[1].events |= .[:2]' examples/ports/calls.json > "$cut"
  koto link -protocol -max-noncommitting 2 -calls "$cut" examples/ports/pair.json | jq -c .execution.rounds
done
```

```text
[["player"],["court"],["court"],["player","court"],["player","court"]]
[["court"],["court"],["player","court"],["player","court"]]
```

After accepting the frame, the court sends its reply. The player can then receive it while the court closes. Finally the player closes while the court releases the frame.

At six player events the loan is still live. The rounds are empty and `execution.complete` is false. `loan_limits` names the first call on each affected role that would give up a borrowed slot, together with its outstanding request keys. Another role can be waiting for that call. Check an updated history when the owner reports a final completion.

For a fixed history, each prefix of the [checked schedule](../Proof/PortRounds.lean) advances every role at least as far as any other schedule using the same number of rounds. It covers all possible progress in the fewest rounds under the one-call rule. Rounds describe dependencies. The runtime can start an enabled call without waiting for unrelated roles to finish the previous round. New loans, host refusals and queue limits can delay execution.

### Play eight matches

Run the [eight-court example](../examples/ports/match.sh) from the repository root with Go, Lean and the matching Koto CLI on the path.

```sh
sh examples/ports/match.sh
```

All eight players publish a turn. Four frames become available immediately. The other four players change workers while their frames are still on loan. All eight courts can read the turn, but only four players can delegate their frames. That gives twelve calls in the first round.

The [host](../examples/ports/testdata/match_test.go) plays the same matches twice. In one run it waits for settlement. In the other it executes the available calls, reversing the order within each group. The linker checks the histories reported by the generated Go machines. All sixteen roles return `Scout` in both runs and each table can reuse its frame.

| Schedule | Calls before the last four loans settle, after publication | Calls left | Rounds left |
|---|---:|---:|---:|
| Wait | 0 | 64 | 5 |
| Start early | 36 | 28 | 5 |

Starting early clears more than half the work. Why are there still five rounds left? Each delayed player must delegate, the court must accept and reply, and the player must receive and close. Those five calls still depend on one another.

The [rescheduling proof](../Proof/PortSettlement.lean) compares any legal head start of `k` rounds with waiting. Keep the same paired calls, owner and loan inventory. Extend each recorded history without admitting new requests. After rechecking, both schedules reach the same final positions. Starting early saves between zero and `k` rounds. A new loan can block a previously possible delegation even at the same program position.

### Does a new loan invalidate the schedule?

The player wants to lend its frame. How much of the game can still run if the loan stays live? Look up the frame in `execution.held`. Its `relinquish_round` is the earliest round in which the holder can delegate or release it. Rounds start at one. If neither call is reachable with the current loans, Koto omits the field.

Inspect the frame just after acquisition, while on loan and just after settlement.

```sh
cut=$(mktemp)
for n in 1 2 7; do
  jq --argjson n "$n" '.roles[0].events |= .[:$n] | .roles[1].events = []' examples/ports/calls.json > "$cut"
  koto link -protocol -max-noncommitting 2 -calls "$cut" examples/ports/pair.json | jq -c .execution.held
done
```

```text
[{"ticket":1,"role":"player","slot":"frame","relinquish_round":2}]
[{"ticket":1,"role":"player","slot":"frame"}]
[{"ticket":1,"role":"player","slot":"frame","relinquish_round":1}]
```

At acquisition the player can send in round one even if it lends the frame. The loan first matters when the player can delegate in round two. While the loan is live, delegation is already blocked. Once it settles, the turn has been sent and delegation can happen immediately.

For several proposed loans, take the smallest reported round among the slots they would borrow. **Every earlier choice of successful calls remains possible.** In that round at least one choice is lost if the new loans stay live. If all those fields are absent, every old choice survives. This also covers schedules that leave ready participants idle. Use a report whose certificate checks `relinquishments` before relying on an absent field.

The result applies at the same committed positions with the same calls and peers. A court may be able to lend a spare buffer while a delayed frame prevents the court from reaching its release. Recheck after the frame arrives to see what has become possible. The owner still has to authorize each loan and observe its final completion.

The [settlement proof](../Proof/PortSettlement.lean) derives this test in `loan_iff`. The [eight-court proof](../examples/ports/testdata/Loans.lean) applies it to the generated histories. If you already have two checked schedules at the same positions, `preserves_iff` gives another test. Every old choice survives exactly when no participant appears fewer times in the new `execution.rounds`.

### Record and replay calls

Use `format: "koto/port-calls/1"` with the link's `manifest_sha256` and a `roles` array in manifest order. Each role supplies its `name`, the corresponding `source_sha256` from `sources`, and an `events` array, which can be empty. List any physical `requests` with their local slot names. Use the [local trace](#live-changes) fields with these additions.

- Every poll names its `op` using the instruction verb. Include `peer` on sends, receives, delegations and acceptances, even when they stall.
- A committed message carries its rank in `value`. A committed action on a slot carries its schedule token in `ticket`. A send using a buffer carries both. An unsuccessful poll carries neither.

A `ticket` follows one logical resource across changes of owner and slot name. Each physical request stays with the I/O owner that admitted it.

Save the certificate and supply both files on replay.

```sh
lake build Proof
proof=$(mktemp -d)/Game.lean
koto link -protocol -max-noncommitting 2 -calls examples/ports/calls.json -emit-lean examples/ports/pair.json > "$proof"
lake env lean -DwarningAsError=true --run "$proof" examples/ports/pair.json examples/ports/calls.json
```

The checker preserves local order and requires a matching send before each committed receive and a matching delegation before each successful acceptance. Those conditions characterize the possible stopping points for the linked word. No synchronized clock is required. The proof establishes that a logical continuation exists. Actually finishing it depends on the host servicing the remaining calls and settling outstanding loans. Queue capacity, elapsed time and the authenticity of observations require separate evidence.

## Live changes

In the [player history](../examples/ports/history.json), the frame is on loan to request `(7, 1)`. Both `koto trace` and `koto link` identify a request by its `token` and `generation`. Declare both as nonzero unsigned 64-bit integers. A token can be reused with a different generation. The pair must be unique within the owner's history.

Admission starts the loan on the named slots. A result or cancellation can leave the request live. A final completion with `more: false` ends the loan. The trace records the rank on every committed send and receive. Other polls carry no rank.

A move names the current worker and owner 0. It advances the worker generation and preserves the position, input registers, slots, live requests and remaining allowance. Polls from older workers fail. The optional `max_noncommitting` field bounds consecutive noncommits per action. The trace checker reports the initial bound and what remains at the cut. Any number of moves may intervene. A trace is evidence about reported events. Its producer must enumerate all physical loans and report authentic observations.

The [worker adapter](../custody/worker.go) keeps the host and generated machine together. An incoming worker must still be able to reach that owner. Keep the old worker active if the move is refused. The [framed test](../examples/framed/README.md) exercises a successor process while the final completion is outstanding. Permanent owner loss is outside this contract.

### What must the next worker know?

The [scoreboard](../examples/ports/testdata/score.koto) receives a move and a ready bit. It announces the turn on two buffers, then a worker takes over. The worker has to release the board before sending the move. It has to release the clock before returning the ready bit. Suppose two requests borrow the board and one borrows the clock.

If the owner keeps the full turn, how many different messages must it be able to send a worker that wants to predict every reachable offer? Assume the worker knows the position, custody state and subsequent events. Its only information about the turn comes from the message.

| Which original requests may finish during the prediction? | Information needed | Minimum number of messages |
|---|---|---|
| At least one board request must stay live | No turn data | 1 |
| Both board requests may finish, the clock must stay live | Move | 3 |
| All three may finish | Move and ready bit | 6 |

The [analysis](../Proof/PortHandoff.lean) compares turns that have the same message. Ignoring loans, it finds the shortest sequence of commits that exposes a difference in acceptance or in the next offer. Every longer sequence passes the same releases and delegations. Collect the live requests borrowing those slots. The message can fail exactly when **all** the collected requests may finish. An empty collection means the difference is already reachable. If no sequence distinguishes the turns, the message remains sufficient through settlement.

The [interleaving proof](../Proof/PortInterleaving.lean) reduces arbitrary orders of polls, moves, admissions and completions to one check with every permitted original completion taken first. A new loan can delay an offer. It cannot expose one sooner. This argument uses the fixed instruction order of a finite protocol.

Koto can also [derive the labels](../Proof/PortLabels.lean). It groups turns that give the same answers to every test, then numbers the groups. With only the clock blocked, the six turns get labels `[0, 0, 1, 1, 2, 2]`. Any correct message must distinguish at least these three groups. Run `sh examples/ports/clients.sh` to check the [independent lower bound](../examples/ports/testdata/Reports.lean) and compare every generated label with the TypeScript offers for all eight loan subsets.

This offline analysis can enumerate every possible future receive rank. A worker using a shorter message needs more information before its assumption about pending requests expires. Only the owner can confirm settlement.

### Updating a prediction

Suppose the owner now allows for the clock request to finish. If the worker already knows the move, one more bit gives it the ready flag. If the board is still blocked, it can discard that bit. The owner can send the **same bit** in either case, without asking which earlier updates the worker received.

The [update calculation](../Proof/PortUpdates.lean) assumes the worker keeps its current label and knows which requests it may treat as able to finish. The sender knows the turn, the new batch of requests and an upper bound on the earlier permissions. It can prepare one table for the batch.

1. Take the largest allowed set of earlier permissions and remove the batch. Group turns by their labels at that point.
2. Add the batch. Within each old group, number the distinct new labels starting at zero.
3. Send the number for the actual turn. The worker uses its own earlier permissions and label to recover the new label. It can discard the number immediately.

The largest group of distinct new labels determines the minimum alphabet. To see why one test suffices, consider two turns that the batch makes distinguishable. The first difference requires at least one request from the batch. Allowing every other eligible request to finish still hides that difference. Adding the batch exposes it.

On the scoreboard the clock needs two symbols. Either board request can need six, since that request alone might be blocking both the move and the ready bit. The [proof](../examples/ports/testdata/Reports.lean) also shows where this reasoning fails. If either of two independent releases can expose a difference, testing only the last arrival can miss it.

This protocol updates a prediction at a fixed position. Reordering or repeating batches preserves the answer. An update grants no authority to release a buffer or retire a request. The [owner's table](../Proof/PortRetained.lean) can read the live cells at that position. A later position may have reused those cells.

### Answering after a cell is reused

Suppose both board requests have finished. The worker knows the move. By the time it asks about the clock, the owner has advanced and kept only the player's lane. The lane starts at the move number and rotates one place when the player is ready.

| Move known to the worker | Lane if waiting | Lane if ready |
|---|---|---|
| Red | 0 | 1 |
| Blue | 1 | 2 |
| Scout | 2 | 0 |

Sending the lane lets the worker recover the ready bit. Could the owner send just one bit computed from the lane? Red requires different answers for lanes 0 and 1. Blue separates 1 and 2. Scout separates 2 and 0. Every pair must differ, so the owner needs three possible messages. If it saves the ready bit before reusing the cell, two messages suffice. The [lane proof](../examples/ports/testdata/Lanes.lean) establishes both bounds at a reachable position.

The [general calculation](../Proof/PortArchive.lean) takes a list of possible requests. Write one row per turn and one column per request. Each entry is the symbol the owner would send. Each column must distinguish the turns that its request can separate for the first time. Among turns that leave the same data with the owner, count the distinct rows. The largest count gives the number of extra states needed for that table. The owner saves the row number before it loses the turn. A single possible row costs no extra bits.

To check the clients and export the storage and update proofs, run the following from the repository root with the [client tools](../validation.md) and a host that supports Lake's sandbox. The export covers the selected Lean theorems and their dependencies. The client tests exercise the generated programs separately.

```sh
sh examples/ports/clients.sh ports.export
lake check --from-export ports.export --paranoid
```

### Derive a handoff table

Suppose the player chose Scout and is ready. The [recorded run](../examples/ports/testdata/score-events.json) receives rank 5, issues two sends, then tries to release the board. The release would block. The worker changes while all three requests remain live. The owner knows the turn now, but expects to reuse the input cell before the next query.

From the repository root, ask Koto for a handoff table. The last two commands replay the certificate against all three inputs and write the same `updates` object to `tables.json`.

```sh
case_dir=examples/ports/testdata
work=$(mktemp -d)
koto trace -events "$case_dir/score-events.json" -updates "$case_dir/score-updates.json" \
  -proof "$work/Issued.lean" "$case_dir/score.koto"
lake build Proof
lake env lean -DwarningAsError=true --run "$work/Issued.lean" "$case_dir/score.koto" \
  "$case_dir/score-events.json" "$case_dir/score-updates.json" "$work/tables.json"
```

The [specification](../examples/ports/testdata/score-updates.json) lists six possible turns and the lane the owner will keep for each. Koto replays each alternative with the same host events, retries and worker changes. It recomputes the sends. Every alternative must reach the recorded position with the same resources and loan ledger. The [instance proof](../examples/ports/testdata/IssuedScore.lean) evaluates the tag and packet columns in Lean's kernel and proves that reducing the tag budget to one makes this handoff impossible.

| Field in `koto/updates/1` | Meaning |
|---|---|
| `turns` | One row per possible list of received ranks in order. Include the recorded list. Each row gives `inputs` and a nonnegative `kept` value available both now and later. |
| `tags` | Number of possible extra values saved before reusing the cells. One means no extra bits. |
| `requests` | One positive `symbols` budget for each live `token` and `generation`. The budget counts possible packet values for that request. |

The owner must supply the complete population and retain the promised value. Ranks, kept values and alphabet sizes fit in unsigned 32-bit fields. Request identities have two unsigned 64-bit fields. Preserve both exactly. Koto checks the inputs and searches the finite space of tag and packet assignments. `updates.feasible: false` means no assignment meets those budgets. Invalid input, a timeout or a failed proof check exits with an error.

Read the tables in `updates` as follows.

1. At the cut, read the physical ranks in `cells` order. Look up `(kept, values)` in `save` and retain the tag alongside the kept value. For the recorded turn, cell 0 holds 5 and the lane is 0. The generated tag is 1.
2. The worker starts with its current label and the set of requests its prediction allows to finish. To find the label column for any such set, take the missing request with the lowest `rank` and use its `before` column. If none is missing, use `full`. Each column indexes the turns in specification order. On this scoreboard every turn starts with label 0 when no request may finish.
3. To grant a nonempty batch, choose its lowest-ranked request. Rank counts instructions through the first release or delegation that the request can block. A request that blocks neither ranks after the whole suffix. Break ties the same way at both ends, for example by taking the first matching entry in `columns`. The owner looks up `(kept, tag)` in `send` and sends the symbol at that column index.
4. The worker finds any turn whose old label and selected `packet` entry equal the previous label and received symbol. All matches have the same label in the new column. Keep that label and the union of the previous permissions and the **whole batch**. Discard the symbol. An empty batch does nothing.

If the clock permission arrives first, the label stays 0. Both board permissions together then reveal the full turn. With the board first, the intermediate label reveals only Scout. The clock permission now reveals the ready bit. The [client example](../examples/ports/testdata/clients/updates.mjs) exercises both orders, ties, overlapping batches and repeats after overwriting the input cell.

The `needed` list gives the least coverage for a worker keeping only its label and permissions to predict all offers and rejections when every original borrower may finish. Each listed key must occur in the initial set or a delivered batch. The host chooses the transport. It must associate each intact symbol with the correct cut, population, batch and chosen request. Delivery order can vary. Losing the only update for a needed key can leave the worker unable to predict a future offer. Permission to predict a completion gives no right to settle a loan.

With *n* live requests the compiler produces one full label column and *n* single omissions. It can still enumerate future receive values, and the search over tag and packet assignments can take exponential time. Run it before deploying the tables. The budgets exclude packet headers, table storage and lookup cost. [Proof scope](../correspondence.md#finite-protocols)

### When the sender remembers a different port

Use [`koto handoff`](../examples/ports/handoff.md) when the sender has retained only some reports and the receiver knows others. The command replays a common population of turns across open ports and derives one local save table per owner, then a sender table and a receiver table. List any [pending messages](../examples/ports/handoff.md#change-the-table-with-a-message-in-flight) with their original wire numbers or supply [ordered sends and retirement reports](../examples/ports/handoff.md#which-replies-can-still-arrive) in `traffic`. An ambiguous report leaves every still possible answer in the decoder. Koto minimizes the range for a single decoder that handles old and fresh arrivals. If two fresh turns leave both workers with identical records and different required answers, or two old replies disagree at the same receiver key and symbol, it returns their indices. A [team rule](../examples/ports/prediction.md) can change this answer even when all local programs stay the same.

For a running worker, declare the possible retirement sets in `traffic.reports`. The [generated Go monitor](../examples/ports/handoff.md#follow-replies-after-the-cut) starts at the cut and updates the possible old replies with each event. Its `Covered` check compares complete turns and wire numbers. With a feasible plan, unchanged grants and the same fresh population, a positive check lets the receiver keep its table. A table that still works may use more symbols than a new optimum.

If a later worker can identify more precise sets, declare `traffic.additional_reports`. The [generated conversion](../examples/ports/handoff.md#change-the-reports-while-replies-are-in-flight) preserves report numbers and the old catalog. The [extension decision](../examples/ports/handoff.md#can-the-worker-always-switch) reports whether the worker can reconstruct the expanded table from the old table at every valid cut. Call `Extend` between observations and switch only on success. A refusal leaves the original observer available.

### What can the receiver forget?

The worker can discard a permission outside `needed`. For example, if all possible turns have the same ready bit, the clock cannot hide a difference. Removing that permission preserves every label, including those after later batches.

Each remaining key needs one bit of history if any subset can arrive. Suppose two histories differ on a needed key. Grant every other permission to both workers, allowing repeats. Only one worker can now answer all predictions. The [receiver proof](../examples/ports/testdata/Coverage.lean) shows that every bit pattern can occur and an observer must distinguish them all. Twenty-four relevant requests give over sixteen million possible histories to distinguish, stored in three bytes. The table can still use one column per live request.

The [Go host](../examples/ports/testdata/updates_test.go) installs the same scoreboard tables on a pipe, a bounded session queue and loopback TCP. It binds one cut to each connection and packs a three-bit permission mask and one symbol into a byte. Its `tempo` state observes those bytes independently of the transport. The script tests repeated, overlapping and reordered deliveries. This encoding belongs to the example. [Network contracts](network.md)

### Changing transport with updates in flight

The host sent all three permissions over the old connection. Only the first board permission was acknowledged. The second may still arrive. The clock update was lost. Even if the worker shows the same label as before, it will need the clock permission as soon as the board clears.

For a worker keeping its label and permissions at the same cut, take the issued keys in `needed` and remove the acknowledged ones. If any remain, send them together as one batch on the new connection. Here the batch contains the second board key and the clock key. Its symbol comes from the second board column. A late copy of the board grant leaves the answer unchanged.

The [repair proof](../examples/ports/testdata/Repair.lean) shows that this is the least set of permissions that restores every future prediction when the sender knows only the acknowledgments. The result assumes the repair arrives intact. The host still identifies the batch, keeps the same tables at both ends and retains custody of all outstanding I/O. The [Go test](../examples/ports/testdata/updates_test.go) switches from loopback TCP to a bounded session queue and delivers the second board grant on either side of the switch.

### Which replies stay in memory?

A running worker can continue as soon as a blocked release succeeds. Its machine therefore keeps the inputs needed beyond the release, too. Koto reads the remaining expressions backwards to find the last use of each input. A later receive can reuse the cell after that use commits.

The [pair relay](../examples/ports/relay.koto) reads four turns and publishes two overlapping pairs. The practice turn never contributes to a pair. The machine still checks its rank and stops on an invalid reply.

| After a successful call | Ranks needed later |
|---|---|
| Receive the first turn | First |
| Receive the practice turn | First |
| Receive the middle turn | First and middle |
| Publish the first pair | Middle |
| Receive the last turn | Middle and last |
| Publish the second pair | Last, for the return |

Two cells suffice. Both are necessary if each live operand occupies one whole cell, even if a worker could rearrange them between calls. Both arms of a match count because a target can evaluate them eagerly. Packing bits or rewriting the expressions would change the storage model. Resource slots, pending I/O and retry allowances stay with the host.

Run `go test ./internal/gogen -run TestPortPair` to exercise the [Go binding](../examples/ports/relay.json). Its [test](../examples/ports/testdata/relay_test.go) changes workers before every poll and makes each call report partial progress before committing. The [client checks](../examples/ports/clients.sh) run the same sixteen turn sequences on all five targets.

### Replay one participant

The player tries to delegate its frame while the transport still holds a loan. That poll returns `wouldBlock`. Worker 1 takes over, waits for the final completion and delegates the frame. After six polls the player returns `Scout` (rank 2).

```sh
player=examples/ports/player.koto
history=examples/ports/history.json
proof=$(mktemp -d)/Player.lean
koto trace -events "$history" -proof "$proof" "$player"
lake build Proof
lake env lean -DwarningAsError=true --run "$proof" "$player" "$history"
```

The [`koto/protocol-trace/1` report](../tooling.md#reading-a-trace) shows `returned: 2` and an empty `live_requests` list. It identifies the endpoint and history by `source_sha256` and `trace_sha256`. Replay takes those two files in that order. Use the original `.kir` if you checked an image. For standard input, save the exact bytes you supplied.

A poll that reports progress with `errMore` can leave the player at the same instruction as `wouldBlock`. The two histories still need separate certificates. Lean compares both files byte for byte, then checks the recorded polls, moves, loans and optional retry allowance against the run. To check the other participant’s receipt of the frame, [replay the linked calls](#record-and-replay-calls).

## Go and client execution

`koto compile` binds messages to concrete Go methods. A send takes a `uint32`. A receive returns a `uint32` before the progress count and error. Other operations take no arguments. All calls end in `(uint64, error)`. A nil error commits the action. Otherwise the host retains its partial work for the next poll. A permanent failure requires caller handling. The machine returns the progress count separately from the rank and terminal flag.

The [player binding](../examples/ports/player.json) and [court binding](../examples/ports/court.json) use the same serialized [table](../examples/ports/testdata/table.go). The generated pair test checks all seven events, handoff with a loan, a stale worker and invalid ranks. To bind one role in isolation, use a temporary package.

```sh
work=$(mktemp -d)
cp examples/ports/testdata/table.go "$work/"
go -C "$work" mod init example.org/court
go -C "$work" mod edit -require code.hybscloud.com/koto@v0.0.0 -replace "code.hybscloud.com/koto=$(pwd -P)"
koto compile -binding examples/ports/court.json -host "$work" -o "$work/court.go" court.kir
koto verify -binding examples/ports/court.json -host "$work" -target "$work/court.go" court.kir
go test ./internal/gogen -run TestPortPair
koto target -o "$work/court.wasm" court.kir
```

The Go certificate takes two files. Supply the generated Go and the exact input to `koto compile`. In this example the input is `court.kir`. Compiling `examples/ports/court.koto` directly yields the same Go, but its certificate requires that source file instead.

```sh
lake build Proof
lake env lean --run "$work/court.go.proof.lean" "$work/court.go" court.kir
```

`koto target` also accepts `.go`, `.hpp`, `.cs` and `.ts`. Each instance starts at position zero. Inspect `KotoPosition()`, `KotoOffer()`, `KotoSlot()`, `KotoSize()` and `KotoValue()` without advancing. Offers 0 through 7 mean return, send, receive, close, release, acquire, delegate and accept. Slots are numbered from 1 in introduction order. Zero means no slot. Size is the message or result cardinality and value is the offered send or result rank. When the host commits an action call `KotoCommit(reply)` with the received rank or zero for other instructions. It returns 1 on advancement. A terminal or invalid machine returns 0. Position 4,294,967,295 signals failure. Use unsigned interpretations of WebAssembly i32 results.

To link several C++ clients, include each generated header in its own `.cpp` file. Keep each `koto::Endpoint` in that translation unit and pass ranks between host functions. The [player](../examples/ports/testdata/clients/player.cpp) sends turn 6 to the [court](../examples/ports/testdata/clients/check.cpp) and receives move 2 in either link order.

Run `sh examples/ports/clients.sh` with Go, Lean, C++17, a .NET SDK, Node.js, TypeScript and Koto on the path. The Go transport test opens a loopback TCP listener. [Proof scope and assumptions](../correspondence.md#finite-protocols)
