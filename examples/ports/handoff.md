# What can the next worker recover?

Two players share a [scoreboard rule](testdata/score.koto). Each plays Red, Blue or Scout and reports whether they are ready. Their moves can be revealed before their ready bits. A worker taking over the first scoreboard already knows the first move. It needs to predict the first player's final answer. The sender remembers only the second move.

The host allows these six pairs of turns. Each column describes what one side can see.

| First move at the receiver | Second move at the sender if the first player is waiting | Second move at the sender if the first player is ready |
|---|---|---|
| Red | Red | Blue |
| Blue | Blue | Scout |
| Scout | Red | Scout |

Every row has two possible answers. Can the sender supply one bit? For Red, its code must distinguish Red from Blue. For Blue, it must distinguish Blue from Scout. For Scout, it must distinguish Red from Scout. Since the sender cannot see which row the receiver has, **it needs three symbols**.

[Derive the message](#derive-the-message) · [Change the rule](#plan-for-a-new-rule) · [Handle a message in flight](#change-the-table-with-a-message-in-flight) · [Run the examples](#run-the-examples)

## Derive the message

From the Koto root, use the [matching CLI and Lean toolchain](../../tooling.md#build) to derive the plan. Lean reopens the manifest, each source and its event history, then writes the plan to a [new file](../../tooling.md#inputs-and-outputs). The final command uses `jq` to compare the two plans.

```sh
work=$(mktemp -d)
manifest=examples/ports/testdata/handoff.json
koto handoff -proof "$work/Joint.lean" "$manifest" > "$work/result.json"
lake build Proof
lake env lean -DwarningAsError=true --run "$work/Joint.lean" "$manifest" "$work/plan.json"
jq -e --slurpfile replay "$work/plan.json" '.plan == $replay[0]' "$work/result.json"
```

Expect `true`. Lean has reproduced the `plan` object from `result.json` in `plan.json`. The CLI also reports the manifest digest and proof identity. The [kernel check](testdata/Triangle.lean) proves that two symbols cannot work and that the three-symbol solution delivers the right answer from both local machines.

## Describe the cut

The [manifest](testdata/handoff.json) names two independent instances of the same protocol and [history](testdata/score-events.json). Each is waiting to release a board. Requests 1 and 2 borrow the board. Request 3 borrows the clock. All three remain live. The keys belong to their own ports.

A `koto/handoff/1` file requires two nonempty arrays, `ports` and `turns`. For delayed messages, either [list the replies](#change-the-table-with-a-message-in-flight) in `pending` or [describe the traffic](#which-replies-can-still-arrive) that produced them. Each entry in `ports` names a `source` (`.koto` or `.kir`) and an `events` history relative to the manifest. Each row in `turns` gives one list of received ranks per port in order. Here, ranks 0 and 1 mean Red, 2 and 3 mean Blue, and 4 and 5 mean Scout. An odd rank means ready. The recorded pair is `[[5],[5]]`.

A port may expose three views. Each is a list of distinct live request keys, with a token and generation. The keys specify which final completions may occur in a prediction.

| Field | Who needs it | Example |
|---|---|---|
| `stored` | Sender after cell reuse | Second move |
| `known` | Receiver before the message | First move |
| `target` | Receiver after the message | First move and ready bit |

Omit a field to hide the port from that view. Use `[]` to observe what the port can do before any further final completion. Koto rejects `null` anywhere in the manifest.

Permitting the two board completions exposes the move. Permitting the clock completion as well exposes the ready bit. The labels distinguish future offers and refusals under all permitted interleavings. A prediction never settles a request.

The host lists every possible fresh turn in `turns`. Koto checks that the recorded tuple occurs there, rejects repeated fresh tuples and replays each local alternative at the same calls, retries, moves and loan ledger. The same local input may occur in several rows. The host must justify the correlations between ports. If a change makes another combination possible, include it before relying on the plan.

## Use the tables

1. At the cut, each owner reads the local bank addresses in `plan.ports[i].cells` and finds the matching `values` in its `save` table. Give only the `stored` label to the sender and the `known` label to the receiver. A hidden component contributes a constant zero. Once saved, these labels suffice for the handoff. The endpoint still follows its own storage and release rules.
2. The sender looks up its vector in `send` and transmits the `symbol`. The receiver uses its own vector and that symbol in `receive` to recover the target vector. A missing key has no prediction. The diagnostic `views` list gives the fresh turns in order, followed by the pending turns. Neither worker needs this list.
3. Both sides must use the same tables for the same cut and receive one intact symbol. The host chooses the transport and encoding. A one-symbol alphabet needs no payload when both sides know when to act. The calculation excludes table distribution, framing, synchronization, access control and physical custody.

Without pending messages, `lower_bound` counts the most distinct targets for one receiver view. `symbols` is the exact minimum number of messages available to this sender. When `least` is true, every sufficient deterministic message determines the chosen one, even if it uses a larger alphabet. For this fresh population, `least: false` means no sufficient message has that property. For example, retaining the whole first turn allows a one-bit message, but the sender may reverse the bit separately for any move. The receiver can undo each reversal. These encodings reveal different distinctions to an observer who lacks the move.

If another rule allows `[[1],[0]]`, it conflicts with `[[0],[0]]`. Both workers see Red and the first ready bit differs. Koto returns `feasible: false` and two zero-based `collision` indices. A malformed history, invalid grant, failed proof or timeout fails the command. No search timeout establishes impossibility.

## Plan for a new rule

Suppose the first player can initially choose only Blue or Scout. The second player can already choose any move. With just the last two rows of the table, the sender can report a single bit saying whether the second player chose Scout. Every two-symbol solution must group Red and Blue together.

Now enable Red for the first player. If the sender kept only that bit, no amount of later bandwidth can distinguish the two answers in the new row. Keeping three possibilities before the change suffices. The sender can still use a one-bit message under the old rule.

[The storage proof](testdata/Evolution.lean) generalizes this example. Suppose a rule change adds turns, the receiver and target observations retain their meanings, and every possible sender record after the change already occurs under the old rule. A saved message that can be recoded into a correct future message is itself sufficient for the future rule. Conversely, a future solution also works on the old turns. The minimum alphabet for the larger population is therefore the exact number of distinct records to keep if the sender must handle both rules without reading its cells again.

### Keeping the smallest cache can cost more on the wire

Consider another rule. The receiver knows an ordered pair of proposed moves, and the sender knows the selected move and whether it came from the left or right. Sending the side costs one bit. If the pair disappears when a worker moves, the next receiver will need the selected move itself. Both workers know which rule applies when the message is requested.

With three or more possible moves, the costs depend on what the sender kept before the move.

| Saved record | Distinct records | Message choices with the pair | Message choices without it |
|---|---:|---:|---:|
| Only the side | 2 | 2 | Impossible |
| Only the move | n | n | n |
| Move and side | 2n | 2 | n |

Both bounds are tight. Saving just the move loses the side. Any two moves can be offered together, so every pair must get distinct messages. To see why a binary message needs all 2n records, take three moves A, B and C. The records A-left, B-right, C-left and A-right must get different messages at each consecutive step because the receiver could have been offered those two moves. With just two messages, A-left and A-right end up different. The same argument applies to every move.

[Retention.lean](testdata/Retention.lean) also gives the exact tradeoff for any n ≥ 2. Suppose the sender can keep k distinct records, with k ≥ n. While the pair is still known, the minimum number of message choices is

```text
min(n, max(2, 2n + 2 − k)).
```

Each move stored without its side needs a message of its own. The moves stored with their sides can share two messages, left and right. That saves nothing until at least three moves keep their sides. For example, with five moves and eight records, keep the side for three moves. Send left or right for those three, and a separate symbol for each of the other two. Four symbols suffice. If the pair disappears, the sender can still name any of the five moves.

The scoreboard test enumerates all 203 partitions of its six move and side combinations. Even five distinct saved records still require three messages when the pair is known. These are counts of possibilities, independent of byte packing.

## Change the table with a message in flight

Suppose both players choose Blue or Scout. A worker starts sending under a new rule while replies from the old one are still in flight. The sender remembers only the second move. The receiver sees only the first player's move. It needs the first player's ready bit.

| First move at the receiver | Old rule | New rule |
|---|---|---|
| Blue | Ready if the second move is Scout | Ready if the second move is Blue |
| Scout | Ready if the second move is Scout | Ready if the second move is Scout |

Each rule by itself needs one bit. Under the old rule, 0 means Blue and 1 means Scout. If both old symbols can still arrive, can the new sender reuse 0? That symbol tells the receiver to answer “waiting” for either first move. Neither new choice does that. The same problem arises for 1, which means “ready” in both rows. Until the receiver can rule out an old delivery, the corresponding symbol is unavailable to the new sender.

Keep the two `ports` from [the manifest](testdata/handoff.json). Replace `turns` and add `pending` using the following fields.

```json
{
  "turns": [[[2],[5]], [[3],[3]], [[4],[3]], [[5],[5]]],
  "pending": [
    {"turn": [[2],[2]], "symbol": 0},
    {"turn": [[4],[2]], "symbol": 0},
    {"turn": [[3],[4]], "symbol": 1},
    {"turn": [[5],[4]], "symbol": 1}
  ]
}
```

Each pending entry pairs a possible turn at this cut with the unsigned 32-bit number already sent. The same turn can occur in both arrays or have several old numbers. Koto replays every turn. It builds `send` from fresh turns alone and a single `receive` table for both. On a delayed arrival, look up the original symbol and the receiver's saved `known` vector directly. The old sender can be offline.

Here the two fresh choices use 2 and 3. With only the two entries for 0 outstanding, three symbols suffice. Once the host can exclude all four delayed replies, two suffice. [InFlight.lean](testdata/InFlight.lean) checks the four-symbol result on the issued program. The [Go test](testdata/handoff_test.go) queues 0 and 1 on TCP, installs the new table and reads a fresh reply on a session queue before each delayed byte.

Three details matter when interpreting the plan.

- **Range.** `symbols` is the smallest `k` such that every number fits in `[0,k)`. A single old 7 sets a lower bound of eight, leaving 0 through 6 available. Koto takes the greater of this bound and the number of distinct targets required for any one receiver view. Store the listed rows directly. A sparse range can be much larger than the table.
- **Information.** `least` asks whether every sufficient plan, at any range, distinguishes every pair of fresh turns that this sender distinguishes. With pending traffic, a minimum range can force a distinction. Suppose old 0 means ready for Blue and old 1 means waiting for Scout. Fresh Blue needs waiting and fresh Scout needs ready. Within two numbers the sender has to use 1 for Blue and 0 for Scout. A third number lets it send 2 for both. Here `least: false` describes the selected plan.
- **Conflicts.** A pending symbol can be reused wherever the answers agree for each common receiver view. Two old answers that disagree at the same receiver view and symbol are irreconcilable. The reported indices count from zero through `turns` and then `pending`. A conflicting old and fresh answer alone can always be separated by choosing another fresh number.

The host must keep the meaning of receiver labels stable, install the decoder before fresh traffic arrives and include every earlier delivery still possible. Removing a pending entry permits reuse of its number. A local buffer release alone says nothing about whether a delayed reply can still arrive.

## Which replies can still arrive?

Suppose a worker sent two replies with the same wire number. The host learns that one reply can no longer arrive, but the report does not identify the player. The receiver must still handle either answer. Sometimes the order of events settles the question.

Keep the same ports and four fresh turns. Replace `pending` with the following `traffic` field.

```json
{
  "traffic": {
    "messages": [
      {"turn": [[2],[2]], "symbol": 0},
      {"turn": [[4],[2]], "symbol": 0}
    ],
    "events": [{"send": 1}, {"retire": [0,1]}, {"send": 0}]
  }
}
```

Both messages carry 0. The indices in `events` refer to positions in `messages`, starting at zero. Each `send` creates a separate occurrence. Each `retire` rules out exactly one still outstanding occurrence from the listed indices. A future send cannot satisfy an earlier report.

| Event order | `plan.pending_indices` | Minimum range |
|---|---|---|
| Send 1, retire either, send 0 | `[0]` | 2 |
| Send 1, send 0, retire either | `[0,1]` | 3 |
| Send 1, send 0, retire either, retire 0 | `[]` | 2 |

In the first row the report must concern message 1. The new sender can reuse 0 for the choice that agrees with the remaining answer. In the second row exactly one reply survives, but neither fresh choice agrees with both possible answers. In the third row the final report settles the earlier ambiguity.

Koto includes each possible message index once, in catalog order. Use this list after `turns` to interpret `views` and collision indices. An impossible history, such as two retirements of the only send, fails before planning. A valid history can still give `feasible: false` when two possible replies demand different answers for the same receiver key and wire number.

The host supplies a complete send history in order at the cut. Each retirement must guarantee that the corresponding occurrence can never arrive again. Omit a retirement if the transport gives no such guarantee. The resulting plan covers the extra possibilities. A local completion, timeout or buffer release alone cannot establish retirement.

The [matcher](../../internal/trace/receipts/receipts.go) keeps sends in order for each message class. It checks the first unused send in each class named by a report. If none precedes the report, an earlier report may have to move. Suppose the host sent A and B. The first report permits either message and takes A. A second report permits only A. Moving the first report to B lets both reports stand, provided B was already in flight when the first report arrived.

One assignment alone can hide a possible survivor. Starting from each unused send, the matcher looks for later reports that could take it and follows the sends they would free. Both searches together use space proportional to the catalog, the events and the number of class entries in the reports. [Measure the matcher](../../validation.md#receipt-matching-at-a-handoff)

The [certificate](../../Proof/PortReceipts.lean) matches each report to a distinct earlier send. Lean checks that the search reached exactly the possible survivors and that the [decoder inputs](../../Proof/PortTransfer.lean) carry their original turns and numbers. [One pair per report](../../Proof/PortReceiptReplay.lean) suffices for every consistent history. Only the tables are needed during delivery.

## Follow replies after the cut

A saved list of possible replies answers one question about one instant. Suppose it lists only A. After the next retirement of A, the answer depends on whether the sender issued A once or twice. The worker needs a little more state to keep answering.

Add `reports` to `traffic` to declare the sets a retirement may name. For the preceding example use `"reports": [[0,1], [0]]`. The first report can retire either message. The second can only retire message 0. Every recorded retirement must match a declared set. Order within a set is immaterial. Send indices refer to `messages` and report indices refer to `reports`, both starting at zero.

Try the [two-player example](testdata/clients/handoff.mjs) from the repository root. It has two numbers, each with two possible player moves. One occurrence of each number is still outstanding.

```sh
work=$(mktemp -d)
cp examples/ports/testdata/handoff.json examples/ports/testdata/score.koto examples/ports/testdata/score-events.json "$work"
cp examples/ports/testdata/clients/handoff.mjs "$work"
(cd "$work" && node handoff.mjs --fixtures)
koto handoff -proof "$work/Pending.lean" -monitor "$work/monitor.go" "$work/live.json" > "$work/result.json"
```

The generated Go package is named `handoff`. Start at `AtCut()` to continue from the manifest. A zero `Monitor` starts before the first event. Both are values. Keep the result of each step.

```go
m := handoff.AtCut()
before := m.Observe() // Two old replies. All four catalog entries are possible.
m = m.Step(handoff.Retire(0))
after := m.Observe() // One old reply. Only entries 2 and 3 are possible.
fmt.Println(before.Remaining, after.Remaining, after.MayArrive(0)) // 2 1 false
```

Feed `Send(i)` for each new issue under the old catalog and `Retire(j)` when the host learns that one more occurrence from report j can never arrive. A fresh reply from the replacement sender belongs to a different history. The [Go test](testdata/handoff_test.go) consumes fresh and delayed replies on separate transports and uses `tempo.Both` to compare the two workers after each retirement.

Check `Status` first. On `OK`, `Remaining` counts outstanding occurrences. `MayArrive(i)` asks whether some legal replay still has a message of class i. Different classes can have different witnesses. `Covered()` checks whether every possibility has a turn and original symbol among the plan's old rows. With a feasible plan and unchanged port observations, that check justifies reusing its receiver for those replies. If it fails, check the new population before relying on the table. A different entry with the same turn and number still counts as covered.

| Status | Meaning |
|---|---|
| `Impossible` | No assignment of the reported retirements to distinct earlier sends exists. |
| `Unsupported` | The event is invalid or its index is outside the catalog or report list. |
| `Overflow` | A send would increase the outstanding population past the unsigned 64-bit limit. |

These failures persist. Recover from a known checkpoint and corrected evidence. The observer supplies no authority to install a replacement or release borrowed memory.

The command reports `monitor_sha256` for the Go bytes whenever `reports` is present. Replaying the certificate writes the plan and the source in `monitor_go`. If the manifest asks for a report change, replay also returns `extension_total`. To check the file independently, use the same Koto sources and Lean toolchain.

```sh
lake build Proof
lake env lean -DwarningAsError=true --run "$work/Pending.lean" "$work/live.json" "$work/replay.json"
node -e 'process.stdout.write(require(process.argv[1]).monitor_go)' "$work/replay.json" | cmp - "$work/monitor.go"
```

### Apply a run of identical events

Suppose the host has recorded 64 sends of class 0 and one send of class 2. It then confirms 64 retirements from the first pair, {0, 1}. The only reply still in flight belongs to class 2.

```go
m := handoff.Monitor{}.StepN(handoff.Send(0), 64)
m = m.Step(handoff.Send(2))
m = m.StepN(handoff.Retire(0), 64)
if o := m.Observe(); o.Status == handoff.OK {
    fmt.Println(o.Remaining, o.MayArrive(0), o.MayArrive(2)) // 1 false true
}
```

On both `Monitor` and `Extended`, `StepN(e, n)` applies `n` copies of the event in one pass over the affected rows. Zero copies leave the value unchanged. A count of 65 for the last step would give `Impossible` even though 65 sends occurred. The first report cannot retire class 2.

If only the final state matters, the host can [group identical reports](../../correspondence.md#tracking-old-replies) within a block of retirements, even when report sets overlap. End the block before a send, an observation or a change of reports. A later send cannot pay for an earlier retirement.

### Change the reports while replies are in flight

Suppose the old worker learns only which wire number was delivered. Its replacement can also learn which move the receiver made. The example above declares both sets of observations.

```json
{
  "reports": [[0, 1], [2, 3]],
  "additional_reports": [[0], [1], [2], [3]]
}
```

The first two report numbers keep their meaning. After a successful switch, reports 2 through 5 identify single entries. The recorded events and all events before the switch must use the original reports. A precise report needs evidence of the receiver's move. The wire number alone still leaves two candidates.

```go
old := handoff.AtCut()
next, ok := old.Extend()
if ok {
    // The receiver confirms delivery of class 0.
    next = next.Step(handoff.Retire(2))
    fmt.Println(next.Observe().Remaining) // 1
}
```

Call `Extend` between events. On success, give the new value the next event and keep one ordered stream of observations. The [conversion proof](../../Proof/PortExtension.lean) says the new table agrees with tracking the expanded menu from the start, including its response to every later event. The zero value of `Extended` starts before the first event. `ExtendedAtCut()` starts exactly at the manifest checkpoint, even when conversion from the smaller table there would fail.

### Can the worker always switch?

When `traffic.additional_reports` is present, `koto handoff` returns `extension_total` beside `monitor_sha256`. The [certificate](../../Proof/PortGroups.lean) asks whether the old table alone can reconstruct the expanded table at **every** valid cut from the checkpoint onward.

| Answer | What the worker can rely on |
|---|---|
| `true` | Every row has a fixed calculation. `Extend` succeeds on every reachable `OK` monitor. |
| `false` | Some valid histories give identical old tables and different expanded tables. A particular switch can still succeed, as it does at the checkpoint above. |
| `null` | The test is inconclusive. Try `Extend` at the desired cut. |

For example, suppose only class 0 can retire and the worker stores the total and separate counts for classes 1, 2 and 3. After sends to 0 and 2, the total is two and the three stored counts are zero, one and zero. That leaves one reply for 0. The [generated change](../../cmd/koto/testdata/balance_test.go) uses subtraction because no old report can retire from both sides. A [report spanning 0 and 1](../../cmd/koto/testdata/crossing_test.go) can make the two minima add up to less than the total.

Even tracking each class individually can miss a distinction. In the [three-player example](../../cmd/koto/testdata/survivor_test.go), each old report names a pair. One pending reply could belong to 0 or 1. Send a reply for 2. The receiver can now report one delivery from {1, 2}, followed by another send for 2. The old table looks exactly as it did before these last two events. A new report naming 2 alone could now succeed twice in a row. Before those events it could succeed only once.

### When the answer depends on the cut

With at most one reply outstanding, [the switch always succeeds](../../Proof/PortExtension.lean) on a valid monitor. With several replies, the worker can sometimes recover a missing count by adding what it knows about disjoint groups.

For example, five replies are on their way, one each for players 0, 2 and 3, and two for player 1. The [scoreboard test](../../cmd/koto/testdata/packing_test.go) adds a receipt for player 3 alone. The new worker needs to know how many replies must belong to players 0, 1 and 2. The old rows guarantee one, two and one respectively. A row for the pair {0, 1} accounts for the same three replies as its two members. Adding the pair to its two members would count those replies twice. Letting it displace the independent count for player 2 would lose evidence. `Extend` can set aside the redundant pair and recover all four replies.

For pieces without a fixed calculation, the monitor first tries a single pass. If necessary, it prepares one temporary order of the old slots and reuses it for every missing group in this call. With $m$ rows and $w$ words per bitmap, preparation takes $O(m^2 w)$ work and $O(m)$ slot indices, followed by $O(m w)$ work per group. `Step` keeps the original table and report numbers. [Proof and limits](../../correspondence.md#tracking-old-replies)

Some histories genuinely require more information. A refusal leaves `old` intact. Consider [two histories](testdata/InFlight.lean) starting from the zero value.

| Events in order | Remaining replies | Could class 0 retire twice next? |
|---|---|---|
| Send 0, send 1 | One of each | No |
| Send 0, send 1, send 0, retire one of {0, 1} | One of each or two of class 0 | Yes |

Both give exactly the same old table. No conversion that sees only this table can answer correctly for both histories. Keep using the original menu and retry after another report, or replay a trusted history into `Extended`. Resuming a later worker from the checkpoint requires replaying the intervening events.

The host still checks receiver coverage and keeps the I/O owner reachable until every loan settles. Changing the reports gives the observer no additional ownership.

### When does one broad report suffice?

Consider a four-player room. The original worker learns that a reply was delivered. The next worker can also identify the team. Suppose players 0 and 1 are on one team and players 2 and 3 on the other.

| Old history | Can the new worker start from the old table? |
|---|---|
| Send 0, send 1 | Yes. Both replies belong to the first team. |
| Send 0, send 2 | No. The table cannot tell whether two replies from the same team could still arrive. |
| Send 0, send 2, retire any one | Yes. Either team could still have the last reply. |

For one original report covering the whole catalog, [the exact criterion](testdata/SingleReport.lean) generalizes this example. With two or more replies outstanding, each new report must either include every possible class or exclude them all. This criterion applies when each distinction in the new table can be observed by some report. The example checks this condition on the generated row structure.

For any checked extension of this single broad report, a refusal proves that the old table cannot determine the new table exactly. To see why, record one broad retirement, then issue one of two possible classes that the new table separates. Either choice restores the same old table. The new counts differ. When a report can distinguish those classes, repeating it eventually gives a legal history for one choice and an impossible history for the other. [The proof](../../correspondence.md#tracking-old-replies) separates this case from the general guarantee for multiple old reports.

### How much state does a worker keep?

Each row stores one count and one bit per catalog entry, rounded to whole 64-bit words. The compiler starts with the whole catalog. For each report it removes the named classes and splits the remainder into groups that no allowed report connects. It repeats this operation only for new groups. Forty disjoint pairs need 41 rows, including the root. Overlapping sets can still require exponentially many rows. The [proof](../../Proof/PortMonitor.lean) checks each proposed split against the entire report list.

Conversion copies existing rows. For a missing piece, the counts inside and outside it can settle the answer together. If a lower bound inside reaches a covering upper bound, or the two sides account for the entire population, the monitor also knows the exact set of possible classes. An unresolved bound can still cause a refusal when other information would determine the piece.

The monitor holds no event log and performs no matching at run time. It contains the rows for this catalog and a status. Initializing from the checkpoint, stepping and observing require no transport. The [capacity argument](../../correspondence.md#tracking-old-replies) explains why one count and one set of bits per row suffice.

## Run the examples

From the Koto root, run `sh examples/ports/clients.sh` with the [client toolchains](../../validation.md#native-targets). The script uses a temporary directory.

The [client checks](clients.sh) compare 22 populations against [independent enumeration](testdata/clients/handoff.mjs) and the generated TypeScript offers. The [Go example](testdata/handoff_test.go) sends each of the three symbols as a byte through a pipe, loopback TCP and a session queue. For a single endpoint that must handle later batches in any order, see [incremental updates](../../realization/ports.md#derive-a-handoff-table). For changes to the team rule, see [joint predictions](prediction.md).
