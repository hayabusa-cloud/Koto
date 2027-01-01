# Finite protocols

A player sends a turn to the court. The court can read the turn while the transport is still using the player’s buffer. To reuse that buffer for the reply, the court must wait for the last loan to settle and accept the transfer from the player.

The [player](../examples/ports/player.koto) and [court](../examples/ports/court.koto) describe their own actions. A [manifest](../examples/ports/pair.json) names their peers. Each endpoint can be checked and compiled on its own.

[Message decisions](#one-decision-per-message) · [Ownership](#ownership-and-composition) · [Running games](#check-a-running-game) · [Worker changes](#live-changes) · [Linked roles](#compile-a-linked-role) · [Custom transports](#bind-a-custom-transport) · [Go services](#run-a-role-inside-a-go-service) · [Standalone endpoints](#go-and-client-execution)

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

`type` declares a nonempty sum of named alternatives or a nonempty ordered product. Payloads and fields use earlier declarations, `Unit` or `Bool`. Types and constructors have distinct names within the endpoint. A constructor takes zero or one value. A product takes one argument per field, in declaration order. Use `.field` to read a field.

A `match` lists all alternatives in declaration order. Each arm returns the same type. In the court above, `turn` is visible only inside the `Play` arm. The `let` binding introduces `selected` after the match. The two bindings can use the same name because their scopes are disjoint.

Products use mixed radix with the first field most significant. A sum concatenates its alternatives in order. Every declared type has between 1 and 4,294,967,295 inhabitants. A rank is a zero-based index below this count. At the host boundary it fits in a `uint32`. The transport chooses the wire representation.

| Event | Rank | Returned move |
|---|---|---|
| `Idle` | 0 | `Red` |
| `Play(Turn(Red, ready))` | 1 or 2 | `Red` |
| `Play(Turn(Blue, ready))` | 3 or 4 | `Blue` |
| `Play(Turn(Scout, ready))` | 5 or 6 | `Scout` |

A receive commits one whole value. In this example a transport can carry the rank in three bits. Rank 7 has no meaning. The host should reject invalid frames before reporting success. A machine that receives an invalid committed rank stops at an invalid position so it cannot consume another frame in its place.

Use a finite protocol when the sequence of calls is fixed and decisions determine data. The [branching fragment](branching.md) supports conditional control. [Recurring roles](roles.md) support stateful repetition and exchange bits.

### Choose from one observation

One exit is closed. A player can see whether east is closed and must leave through an open exit. When east is open, the player still cannot tell which of the other two exits is closed. Write one row for each possibility in the [exit protocol](../examples/ports/exit.koto).

```koto
protocol Exit {
  type Route = East | North | West;
  recv Bool as eastClosed;
  let route = choose[eastClosed, false: East | West, false: North | East, true: West | North];
  send route;
  close;
  return route;
}
```

When the player sees `false`, both rows for that observation must hold. East is the only exit they share. When the player sees `true`, either north or west works. Koto picks north because it comes first in the declaration of `Route`. Reordering the rows or the alternatives within a row leaves the result unchanged.

From the repository root, check the rule and replay a [turn with the east exit closed](../examples/ports/exit-closed.json).

```sh
koto check examples/ports/exit.koto
koto trace -events examples/ports/exit-closed.json examples/ports/exit.koto
```

The check reports three actions and a result type of `Route` with ranks `[0, 3)`. The type admits all three exits. This program can return only `East` or `North`. The [certificate](../Proof/PortMeaning.lean) checks the send and the return for both observations.

The trace follows one turn. Worker 0 receives `true` and tries to send. The poll returns `wouldBlock`, so it carries no value. Worker 1 retries the send and closes the session. The three actions took four polls because of the retry. The move itself costs no poll.

The report shows `"registers": [1]` and `"returned": 1`. The first 1 means `true` in `Bool`. The second means `North` in `Route`. To try the other open exit, copy the history, change only worker 1’s `"value"` to `2` and replay the copy. The error identifies both the send on line 5 and the poll at index 3 in the recording.

```text
examples/ports/exit.koto:5:3: event 3: send Route: expected rank 1 (North), got rank 2 (West)
```

`West` is open, but the program has already settled the tie. A handoff preserves that decision. Pass the promised route to the new worker unchanged. Choosing again from a new observation could send the player to a different open exit.

Use `choose[view, tag: answer | answer, …]` for a pure expression. The view and answer types may each be `Bool`, `Unit` or a sum of constructors without payloads. Each view tag needs at least one row, and all answers must have the same type. Koto lowers the choice to rank tests and literals. When every tag gives the same answer, the worker can omit the register for that decision. The receive still validates the incoming rank.

### When the player knows too little

Could the player leave safely without looking east? Use `()` as the view and the tag to give the player the same information in all three cases. The following check should fail.

```sh
koto check - <<'EOF'
protocol Exit {
  type Route = East | North | West;
  let route = choose[(),
    (): East | West,
    (): North | East,
    (): West | North];
  send route;
  close;
  return route;
}
EOF
```

```text
koto: -:3:15: no common answer for view ()
  4:5 excludes North
  5:5 excludes West
  6:5 excludes East
```

Any two rows share an exit. All three together rule out every exit. For instance, lines 5 and 6 both allow north. Line 4 is the only one that rules it out. The [one-bit observation](#choose-from-one-observation) separates line 6 from the other two. The player can take north in that case and east in either of the others.

Koto reports one group of conflicting rows. Each named answer works for every other row in that group. Removing any listed row therefore resolves that particular conflict. Other rows in the program may still rule out the answer. The author supplies the possible cases and must account for every situation the player can encounter. [Why every reported row matters](../examples/ports/Conflict.lean)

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
image=$(mktemp -d)
koto check examples/ports/court.koto
koto ir -o "$image/court.kir" examples/ports/court.koto
koto ir -check -o "$image/court.kir" examples/ports/court.koto
koto link -protocol -max-noncommitting 2 examples/ports/pair.json
koto trace -events examples/ports/history.json examples/ports/player.koto
```

Each peer list has one entry for each send, receive, delegation and acceptance in local order. The linker schedules an exchange when both participants name each other and their operations agree. Message schemas include nominal type and member names, order and nested dependencies. Unused local declarations have no effect. A transfer matches on resource kind. The checker rejects circular waits, unpaired actions and unequal schemas. The schedule witnesses one rendezvous execution given distinct initial resources and fresh allocations.

Both participants return `Scout` at rank 2. Token 1 moves from `frame` to `packet` before the reply. The joint plan has ten host calls. If each action can fail to commit at most twice before succeeding, thirty attempts suffice. At the worst allowed service rate the last action [still needs its commit after attempt 29](../examples/ports/testdata/Boundary.lean). This counts polls. A latency promise also needs a bound on the time to service each poll and schedule each participant.

### Locate a disagreement

Suppose the court declares `type Move = Blue | Red | Scout;` while the player still lists `Red` first. Both sides assign `Scout` rank 2, so this particular turn would look right. Yet rank 0 means `Red` to the player and `Blue` to the court. The linker checks every move and reports where the declarations diverge.

```text
koto: player[1] send.Event.frame and court[0] recv.Event disagree on protocol
  Event.Play -> Turn.move -> Move constructor 1 is Red in player and Blue in court
```

The brackets give each role’s zero-based instruction position. The player acquired a buffer at position 0. The court starts with the receive. Follow `Play` to its `Turn` payload, then `move` to the first constructor of `Move`. Put the constructors in the same order on both sides and link again.

If no exchange can proceed, the linker shows one cycle of waiting calls or the call waiting for a peer that has already returned. Start with the peer lists and the order of operations at those positions.

### Replay a protocol image

The first element of `court.kir` is the format tag `koto/protocol/1`. The rest of the array contains the original source and the normalized interface. Koto checks the canonical encoding byte for byte, including whitespace.

In the same shell, replay the image you just exported. The first command after the build checks the image against its embedded source. The second also checks the original file. Use the proof library from the same Koto revision as the CLI.

```sh
lake build Proof
lake env lean --run "$image/court.kir.proof.lean" "$image/court.kir"
lake env lean --run "$image/court.kir.proof.lean" "$image/court.kir" examples/ports/court.koto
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

The `partners` theorem gives the next declared peer on both sides of any exchange in the plan. Running the certificate also reopens the manifest and every named program, checks their exact bytes and resolves the peer names again. [Relative paths](linking.md#input-and-result) start in the manifest directory. An absolute path names the same file wherever the manifest is stored. The JSON report identifies the manifest by `manifest_sha256` and each participant's program by its digest in `sources`. A live host must still deliver each message and transfer to the checked peer.

## Check a running game

Suppose the player reports sending `Play(Turn(Scout, true))` and the court reports receiving `Play(Turn(Scout, false))`. Each history makes sense on its own. Both participants even return `Scout`. The readiness bit still matters. The two histories disagree about the turn.

Use `-calls` to check the [two local histories](../examples/ports/calls.json) against one link. The [generated machines](../examples/ports/testdata/table_test.go) play the turn and compare their host observations with this file.

```sh
koto link -timeout 30m -protocol -max-noncommitting 2 -calls examples/ports/calls.json examples/ports/pair.json
```

The schedule and `returns` describe the complete plan. The `execution` field describes how far each participant actually got. Here the player needed seven polls and the court needed six. Two retries of the delegation and one retry of the acceptance account for the three extra polls. The worker changed on each side. Both roles finished and the host released the frame.

### Find a disagreement in a message

Change only the court’s first receive from rank 6 to rank 5. Both participants still report the same move.

```sh
turn=$(mktemp)
jq '.roles[1].events[0].value = 5' examples/ports/calls.json > "$turn"
koto link -protocol -max-noncommitting 2 -calls "$turn" examples/ports/pair.json
```

The link fails at the court’s receive on line 5. Event numbers start at zero within each participant’s recording. For a `.kir` image, the line and column refer to the embedded source.

```text
koto: examples/ports/court.koto:5:3: court event 0: expected rank 6 from player, got rank 5
  Event.Play.ready: expected true, got false
```

Both ranks select `Play` and agree on `move`. The first difference is the `ready` field of its `Turn` payload. Koto compares fields in declaration order and stops at the first differing constructor or Boolean. The error locates the disagreement between the recordings. Determining which host recorded the wrong value requires evidence from the hosts.

Try rank 3 instead. The court now records `Blue` but later sends `Scout`. Koto points to the receive at event 0, where the recording first diverges from the plan. Within each participant’s recording, Koto checks each poll locally and against the linked plan before moving on. A retry or a worker change leaves the same instruction pending.

### Inspect a partial history

Each participant can report a different stopping point. Keep the first eight events of the player and the first two of the court. The player has delegated the frame. The court has tried to accept it once and is still waiting.

```sh
cut=$(mktemp)
jq '.roles[0].events |= .[:8] | .roles[1].events |= .[:2]' examples/ports/calls.json > "$cut"
koto link -protocol -max-noncommitting 2 -calls "$cut" examples/ports/pair.json | jq .execution
```

At this cut, the court already has the message at rank 6. In `execution.in_flight`, exchange 1 carries ticket 1 from player position 2 to court position 1. Neither party can use the frame until the court accepts it. Find exchange 1 in `execution.next` to see whether the court can accept it now. Retries and worker changes preserve the exchange number.

### Which call can commit next?

`execution.next` gives one entry per unfinished participant in manifest order. Here the court can accept ticket 1. The player must wait for the court to send its reply at position 2. Positions count committed calls from zero. The listed `rank` and `ticket` describe what a successful poll would carry. Record a message's observed rank in `value` when the host actually completes the call.

| Player events | Court events | Frame | What can commit now | Minimum events left |
|---|---|---|---|---:|
| 3 | 0 | On loan at the player | The court can receive the turn. | 9 |
| 6 | 2 | Still on loan after a worker change | Both roles are waiting. | 8 |
| 7 | 2 | Back with the player | The player can delegate the frame. | 7 |
| 8 | 2 | In transit | The court can accept the frame. | 6 |
| 8 | 5 | Held by the court | The player can receive the reply and the court can close. | 4 |
| 10 | 7 | Released | Both roles have returned. The list is empty. | 0 |

Change `.[:8]` to `.[:6]` in the command above. The court's `waiting_for` names the missing delegation. The player's `blocked_by` names request 7, generation 1, at the original I/O owner. Only requests borrowing the slot being released or delegated appear there. The same loan allowed the earlier send using the frame.

The player has zero `retries_left`. Its seventh event ends the loan without consuming a poll. Delegation can now succeed, although another stall would exceed the allowance. The court still needs that delegation. A later report can include both calls if the player delegates first.

A true `can_commit` means that the reported loans and the linked order permit the prescribed success at this stopping point. The host still has to provide it.

### What can one role finish on its own?

Pause the player's own recording just after worker 1 takes over. You can check what remains without the court's history.

```sh
paused=$(mktemp)
jq '.events |= .[:6]' examples/ports/history.json > "$paused"
koto trace -events "$paused" examples/ports/player.koto | jq '{worker, position, minimum_events, remaining_bound}'
```

At position 2 the player still needs to delegate the frame, receive the reply and close. One terminal completion must also clear the loan. That gives `minimum_events = 4`. Returning the rank takes no poll.

The retry policy allows up to five more polls (`remaining_bound = 5`). The first delegation attempt stalled, so the next must succeed. The receive and the close can each take two attempts. The terminal completion uses none of those attempts. If you omit `max_noncommitting`, the report still gives the minimum and leaves out the poll bound.

This calculation works at every accepted prefix of a finite protocol. Count the remaining calls and add one event per live request. The [local proof](../Proof/PortProgress.lean) constructs a continuation of exactly that length for any choice of in-range replies. It also shows that no shorter history can both return and settle every request.

The certificate for a single endpoint checks that a retired name never reappears. A linked role gets the same guarantee from one checked execution reaching its return. The proof applies to other histories even when the worker, loans and received ranks differ from that execution.

### How many events does the match still need?

Return to the [linked recording](#inspect-a-partial-history) with six player events and two court events. The court still has to accept the frame, send the reply, close and release the frame. The linker reports four events each under `execution.roles.player.minimum_events` and `execution.roles.court.minimum_events`. The certificate checks each count before adding them to get `execution.minimum_events = 8`. Both participants are waiting, but the owner's terminal completion can unlock the delegation.

The [joint execution proof](../Proof/PortMatchHistory.lean) shows that one execution can reproduce both recordings exactly, including retries, tickets and worker changes. The [linked messages](../Proof/PortContinuation.lean) fix the reply the player will see. If the owner supplies terminal completions and the transport delivers those messages, the two roles can finish together in eight events. Every shortest continuation from this cut leaves the same worker identities, registers and owner records.

For a longer continuation, start with the minimum at the cut. Add one event for each retry, worker change, cancellation, result report or nonterminal completion. Add two for each new admission, one to admit the request and one to settle it. The [accounting proof](../Proof/PortRecoveryRun.lean) counts events in the role histories until every role has returned and every request in its ledger has settled. The separate field `execution.remaining_bound` caps only poll attempts, including retries. Neither count predicts how long a completion will take.

Transport copies have their own lifetimes. In the [route history](#change-routes-with-a-reply-in-flight), omit the final `["settle",2]`. Both roles have returned and `minimum_events` is zero, but `execution.transport.loans` still lists copy 2 with owner 1. Keep that owner reachable until the copy settles.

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

Before that round, each player has three calls left and each court has five. That makes 64 calls. Only the four players with live loans need an extra event each, so the shortest continuation takes 68 events. Settling those four loans brings the minimum down to 64 even if nobody polls.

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
- If the host knows the [exchange number](#bind-a-custom-transport), record it in `exchange` on any of those polls. Take the number from the request or delivery. Omit it on local actions, worker moves and physical I/O events.
- A committed message carries its rank in `value`. A committed action on a slot carries its schedule token in `ticket`. A send using a buffer carries both. An unsuccessful poll carries neither.

In the [recorded game](../examples/ports/calls.json), the player sends a turn and the court receives it. Both report exchange 0. The player then tries to delegate the frame on exchange 1. The poll stalls and a new worker takes over. Its retry still belongs to exchange 1, even though the worker changed.

Koto and the Lean replay check each supplied number against the plan. A host that writes `Exchange` supplies the same [field](../tooling.md#replay-and-hand-off-work) as `exchange`. A poll containing both is invalid, even if the numbers agree.

If a peer sends the same value twice, the number can expose a duplicate of the first delivery. Without it, replay relies on the order the host reports. Each successful poll advances one instruction, whether or not it carries a number.

A `ticket` follows one logical resource across changes of owner and slot name. Each physical request stays with the I/O owner that admitted it.

Save the certificate and supply both files on replay.

```sh
lake build Proof
proof=$(mktemp -d)/Game.lean
koto link -timeout 30m -protocol -max-noncommitting 2 -calls examples/ports/calls.json -emit-lean examples/ports/pair.json > "$proof"
lake env lean -DwarningAsError=true --run "$proof" examples/ports/pair.json examples/ports/calls.json
```

The checker preserves local order and requires a matching send before each committed receive and a matching delegation before each successful acceptance. Those conditions characterize the possible stopping points for the linked word. No synchronized clock is required. The proof establishes that a logical continuation exists. Actually finishing it depends on the host servicing the remaining calls and settling outstanding loans. Queue capacity, elapsed time and the authenticity of observations require separate evidence.

### Change routes with a reply in flight

Suppose the court has sent its reply and the player is waiting. If the first copy was lost, the provider can send another copy of the same reply. Asking the court to repeat its last instruction would advance the wrong program.

The [route history](../examples/ports/routes.json) adds an optional `transport` array to the [same calls](../examples/ports/calls.json). Try both reports with the same manifest.

```sh
for history in calls routes; do
    koto link -protocol -max-noncommitting 2 -calls "examples/ports/$history.json" examples/ports/pair.json
done
```

In both runs the player and court return `Scout` (rank 2) after 13 polls. With `transport`, Lean also checks how each message and the ownership ticket reached its destination. Three exchanges used four copies. Two copies were on loan at once. The last arrival repeats a reply the player has already received.

Each event is a JSON array. Role numbers follow manifest order. Number the paired exchanges from zero in the linked schedule, counting each send or delegation once. This number identifies the directed exchange within this session. The first route is 0. Number copies from zero in issue order across all routes.

| Event | Meaning |
| --- | --- |
| `["call",r]` | Commit the next successful call of role `r`. A send or delegation issues a copy on the active route. A receive or acceptance requires a matching arrival and consumes the exchange once. |
| `["retry",a]` | Issue a new copy of copy `a` on the active route. Its exchange and value stay fixed. |
| `["arrive",a,e,v]` | Receive copy `a` for exchange `e` with payload rank or ticket `v`. Duplicate arrivals grant no additional receive. |
| `["drop",a]` | Declare a still pending copy lost. A later arrival of that copy is invalid. A timeout alone cannot establish loss. |
| `["settle",a]` | End the provider's loan for this copy. Settlement may precede or follow delivery. Each copy settles at most once. |
| `["switch",0,1]` | Advance to the next route, retaining access to owners 0 and 1. The list must cover every unsettled copy. Use `["switch"]` when no owner is needed. |

Record one `call` for each successful endpoint poll, including local calls. Keep stalls, worker moves and host completions in the role logs. The last successful call can precede the last physical settlement. Read `execution.complete` for application completion and `execution.transport.loans` for outstanding provider debts. Each debt identifies the copy and owner. `required_owners` gives the smallest set the next switch must retain. `in_transit` lists pending copies, and `ready` lists arrived exchanges awaiting consumption. A true `can_commit` still concerns the linked order and endpoint loans. Check delivery separately before servicing a receive. The checker reports the latest route, total `copies`, `peak_loans` and number of exchanges `consumed`.

For a fixed linked program, the committed positions determine the set of issued packets and consumed exchanges. The [transfer theorem](../Proof/TransportCut.lean) uses this fact to reproduce a finite sequence of future calls after a switch. It keeps the original loans and settles all new copies. This requires the host to retain authoritative values, to report each event faithfully and to be able to deliver a retry. The checker does not infer delivery from elapsed time or prove that a provider will eventually respond.

### Plan a route change

If a history includes `transport` and at least one [round](#how-far-can-play-continue) remains executable, `execution.transport.continuation` gives one way to run those rounds on a new route. It stops before a call that requires a change to the endpoint's outstanding loans. A stalled endpoint may still need a completion from its original owner.

Try two cuts of the [same history](../examples/ports/routes.json) using `jq`. Event 11 sends the reply. Event 12 reports that the copy was lost. Neither role moves between the two cuts.

```sh
work=$(mktemp -d)
for n in 11 12; do
  jq --argjson n "$n" '
    .roles[0].events |= .[:8] |
    .roles[1].events |= .[:5] |
    .transport |= .[:$n]
  ' examples/ports/routes.json > "$work/cut.json"
  koto link -protocol -max-noncommitting 2 -calls "$work/cut.json" \
    examples/ports/pair.json > "$work/plan-$n.json"
  jq -c '.execution.transport.continuation' "$work/plan-$n.json"
done
```

| After event | First steps of the continuation | `minimum_peak_loans` |
| --- | --- | ---: |
| 11 | Retain owner 1 and wait for copy 2 to arrive. | 1 |
| 12 | Retain owner 1, retry copy 2, deliver copy 3 and settle it. | 2 |

In both cases, `positions` is `[5,5]`. The `events` list starts with a switch and follows `execution.rounds` in manifest order within each round. It describes a possible future. Record an arrival or settlement only when the provider actually reports it. If the observations diverge, run the linker again with the updated history.

The [planner](../Proof/TransportElimination.lean) reuses a matching delivery, waits for a copy that can arrive, or retries a retained packet. Each new copy settles before the next one borrows a slot. All earlier loans remain with their original owners. The [minimum](../Proof/TransportCapacity.lean) includes the peak already observed. A new send or a receive with no available copy requires one slot above the current loan count, unless the earlier peak already covers it. Every legal ordering that reaches these positions with the original loans intact has the same lower bound. This counts simultaneous loans. Bytes, retry storage and latency have separate costs.

[Replay the proof](../validation.md#delivery-and-copy-capacity) or [run the two-player game](../examples/framed/README.md#retry-an-award-on-a-new-route) that follows the plan on a Go host with two generated clients.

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

From the repository root, ask Koto for a handoff table. The final command replays the certificate against all three inputs and writes the same `updates` object to `tables.json`. Choose a new output name each time you replay the certificate. Lean leaves existing files untouched.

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
| `turns` | Each row gives `inputs` (ranks in receive order) and `kept` (a nonnegative value available both now and later). List every possible input sequence once, including the recorded sequence. |
| `tags` | Number of possible extra values saved before reusing the cells. One means no extra bits. |
| `requests` | One positive `symbols` budget for each live `token` and `generation`. The budget counts possible packet values for that request. |

The owner must supply the complete population and retain the promised value. In the first row, `{"inputs":[0],"kept":0}` records rank 0 and lane 0. Both numbers are significant. Koto rejects `null` anywhere in the update specification.

Ranks, kept values and alphabet sizes fit in unsigned 32-bit fields. Request identities have two unsigned 64-bit fields. Preserve both exactly. Koto checks the inputs and searches the finite space of tag and packet assignments. `updates.feasible: false` means no assignment meets those budgets. Invalid input, a timeout or a failed proof check exits with an error.

Read the tables in `updates` as follows.

1. At the cut, read the physical ranks in `cells` order. Look up `(kept, values)` in `save` and retain the tag alongside the kept value. For the recorded turn, cell 0 holds 5 and the lane is 0. The generated tag is 1.
2. The worker starts with its current label and the set of requests its prediction allows to finish. To find the label column for any such set, take the missing request with the lowest `rank` and use its `before` column. If none is missing, use `full`. Each column indexes the turns in specification order. On this scoreboard every turn starts with label 0 when no request may finish.
3. To grant a nonempty batch, choose its lowest-ranked request. Rank counts instructions through the first release or delegation that the request can block. A request that blocks neither ranks after the whole suffix. Break ties the same way at both ends, for example by taking the first matching entry in `columns`. The owner looks up `(kept, tag)` in `send` and sends the symbol at that column index.
4. The worker finds any turn whose old label and selected `packet` entry equal the previous label and received symbol. All matches have the same label in the new column. Keep that label and the union of the previous permissions and the **whole batch**. Discard the symbol. An empty batch does nothing.

If the clock permission arrives first, the label stays 0. Both board permissions together then reveal the full turn. With the board first, the intermediate label reveals only Scout. The clock permission now reveals the ready bit. The [client example](../examples/ports/testdata/clients/updates.mjs) exercises both orders, ties, overlapping batches and repeats after overwriting the input cell.

The `needed` list gives the least coverage for a worker keeping only its label and permissions to predict all offers and rejections when every original borrower may finish. Each listed key must occur in the initial set or a delivered batch. The host chooses the transport. It must associate each intact symbol with the correct cut, population, batch and chosen request. Delivery order can vary. Losing the only update for a needed key can leave the worker unable to predict a future offer. Permission to predict a completion gives no right to settle a loan.

With *n* live requests the compiler produces one full label column and *n* single omissions. It can still enumerate future receive values, and the search over tag and packet assignments can take exponential time. Run it before deploying the tables. The budgets exclude packet headers, table storage and lookup cost. [Proof scope](../correspondence.md#finite-protocols)

### When the sender remembers a different port

Use [`koto handoff`](../examples/ports/handoff.md) when the sender has retained only some reports and the receiver knows others. The command replays a common population of turns across open ports and derives one local save table per owner, then a sender table and a receiver table.

List any [pending messages](../examples/ports/handoff.md#change-the-table-with-a-message-in-flight) with their original wire numbers or supply [ordered sends and retirement reports](../examples/ports/handoff.md#which-replies-can-still-arrive) in `traffic`. An ambiguous report leaves every still possible answer in the decoder. Koto minimizes the range for a single decoder that handles old and fresh arrivals.

If two fresh turns leave both workers with identical records and different required answers, or two old replies disagree at the same receiver key and symbol, it returns their indices. A [team rule](../examples/ports/prediction.md) can change this answer even when all local programs stay the same.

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

Run `GOWORK=off go test ./internal/gogen -run TestPortPair` to exercise the [Go binding](../examples/ports/relay.json). Its [test](../examples/ports/testdata/relay_test.go) changes workers before every poll and makes each call report partial progress before committing. The [client checks](../examples/ports/clients.sh) run the same sixteen turn sequences on all five targets.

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

## Compile a linked role

Suppose two players each submit a bid. The table must read the north seat first, even when the south bid is already available. Both messages have type `Bid`. The [manifest](../examples/framed/testdata/award/round.json) assigns the first receive to north and the second to south. The [table](../examples/framed/testdata/award/table.koto) decides what to do with those bids.

From the Koto root, use a fresh directory for the generated command and the example's runtime dependencies. Setting `GOWORK=off` keeps a parent workspace from substituting local packages for the versions in the copied module.

```sh
work=$(mktemp -d)
cp examples/framed/go.mod examples/framed/go.sum "$work/"
round=examples/framed/testdata/award/round.json
koto link -protocol -role table -transport framed -o "$work/main.go" "$round"
koto link -protocol -role table -transport framed -check -o "$work/main.go" "$round"
GOWORK=off go -C "$work" build -o table main.go
```

The command accepts a name and a TCP/IPv4 address for each peer. Given the two listening addresses, run `"$work/table" north "$north" south "$south"`. Their order on the command line is immaterial. One address may use `listen://`. For example, a player started with `table listen://127.0.0.1:0` prints its bound address, accepts one connection and prints its return rank on completion. A [relay](../examples/framed/README.md#regroup-64-players) can listen for its parent while connecting to its children. The deployment must establish which participant owns each connection. [Run all three commands](../examples/framed/README.md#generate-the-table-and-both-players)

Look at the table’s first send. The source turns `Claim(Ada)` into `Won(Ada)` and `Claim(Bo)` into `Won(Bo)`. Each pair has the same rank. When north passes, the result has exactly the rank of the south bid, including zero when both pass. The generated code can therefore start with the north rank and substitute the south rank only at zero. Koto still checks the two bid types, the award type and the range of each input. [Rank preservation](../Proof/PortMeaning.lean)

The table reads consecutive seats into distinct registers and uses the same decision for both replies and the return value. The [Go emitter](../internal/gogen/shared.go) can share the read cases and compute that selection once per poll. Reading the allocated cells is safe even during the input phase. The result is unused until all bids arrive. The checker expands the shared cases and verifies each peer, register, rank and control transfer against the ordinary plan.

Each message carries its finite rank in four big-endian bytes. Choose `framed` on both ends for one `urex.Framed` message per rank or `stream` for consecutive ranks on `urex.ByteStream`. Partial input leaves the action pending. The machine checks the rank against the declared type before storing it.

Both providers support finite protocols with at least one peer. A command can acquire buffers or accept them from a peer. A service can also start with buffers supplied by its caller. File descriptors require a separate host binding.

### Start with a buffer from the host

The [player](../examples/framed/testdata/entry/player.koto) enters a room with a badge and a voting buffer. The first instruction sends a vote. Acquiring a fresh badge at that point would lose the word the host supplied.

```sh
koto link -protocol -role player -package player -transport framed -o "$work/player.go" examples/framed/testdata/entry/room.json
```

Use the [custody package](../custody/slot.go) from the matching Koto module. On the owner goroutine, delegate each claim to the generated `player.Recipient` and check the success of both delegations. Pass the transfers to `Open` in declaration order.

```go
in := player.Inputs{badge, vote}
session, worker, err := player.Open(ctx, addresses, announce, in)
```

`Open` checks the recipient, generation and distinct source cells before connecting. It checks again after the last setup callback. Until that check succeeds, `Open` consumes no transfer. Success moves the words into the service and frees the old cells. Keep those cells at stable addresses and serialize access through the handoff. Copies of the tickets cannot reopen the same claims. A command has no caller to supply these tickets, so an endpoint with initial buffers requires `-package`.

### Transfer a buffer

The [player](../examples/ports/player.koto) sends a turn, then delegates its frame to the [court](../examples/ports/court.koto). The turn and the frame can contain the same four bytes. The checked FIFO order tells the court which receive grants ownership. Run the [complete example](../examples/framed/README.md#follow-a-buffer-across-a-handoff) with `sh examples/framed/transfer.sh`.

Each buffer holds one word. A fresh acquisition starts at zero. A transfer preserves the incoming word. A successful send or receive using the buffer sets its word. Reuse, release and delegation wait for its last original send receipt. Until the provider accepts the transfer, the sender retains the claim. After acceptance the next matching FIFO entry carries the word to the receiver, which takes the claim under its own local name. The sender retains the transfer's physical receipt through settlement. No descriptor, Go pointer or kernel loan travels with the word.

The connection must deliver each admitted transfer once and in order. A transfer cannot be retried as an ordinary message. For a locally acquired buffer used by just one send before release, the compiler uses the provider draft directly and omits the separate word.

For the remaining buffers, the generated role reserves one cell per buffer it can hold at the same time. Once a release or delegation succeeds, a later buffer can use that cell even while the provider tracks the transfer receipt. A blocked attempt keeps the same address. The [storage proof](../Proof/PortFrames.lean) covers every accepted history, including an empty one. Every run reaching the return uses the full bank at some point. Receipts and input registers have separate budgets.

### Portable linked endpoints

Use the same lineup to compile a role for a host that supplies its own transport. Omit `-transport` and choose `.go`, `.hpp`, `.cs`, `.ts` or `.wasm`. For example, compile both players and check the WebAssembly artifact.

```sh
clients=$(mktemp -d)
round=examples/framed/testdata/award/round.json
koto link -protocol -role north -o "$clients/north.ts" "$round"
koto link -protocol -role south -o "$clients/south.wasm" "$round"
koto link -protocol -role south -check -o "$clients/south.wasm" "$round"
```

The [five inspection methods](#go-and-client-execution) describe the local instruction. A linked endpoint also exposes `KotoPeer()` and takes both the observed peer and the rank in `KotoCommit(peer, rank)`. Each peer is the one-based position of a role in the manifest. Zero denotes a local action, including close. For the table, the two bids come from roles 2 and 3. The players both receive the award from role 1.

```ts
import { Endpoint } from "./north"

const north = new Endpoint()
const bid = north.KotoValue()       // Claim(Ada)
const table = north.KotoPeer()      // 1
// After the transport accepts the bid on the table connection
north.KotoCommit(table, 0)
// At the receive, use the identity of the connection that delivered the rank.
const request = north.KotoPosition()
north.KotoCommitAt(0, 1, 1)        // 0, old request on the right connection
north.KotoCommitAt(request, 3, 1)  // 0, still waiting for the table
north.KotoCommitAt(request, 1, 1)  // 1, now ready to close
```

Use `KotoCommitAt(position, peer, rank)` when a completion can arrive late. Save the position when you issue the request and take the peer from the actual connection. The shorter `KotoCommit(peer, rank)` assumes the current position.

A mismatch returns zero before the endpoint inspects the rank or changes the cursor. On a matching receive, an invalid rank poisons the endpoint as it does for a [standalone protocol](#go-and-client-execution). A return has no commit. The host must associate each completion with this session, authenticate the route and manage physical loans.

Each companion reads the original manifest and its inputs and selects a target by the output extension. After `lake build Proof`, you can reproduce the WebAssembly module independently in the same shell.

```sh
lake env lean --run "$clients/south.wasm.proof.lean" "$round" "$clients/replay.wasm"
cmp "$clients/south.wasm" "$clients/replay.wasm"
```

### Match a completion to a Go request

Use [`custody.Bind`](../custody/protocol.go) when the transport already identifies the local request that produced each completion. If the transport reports the exchange shared by the peers, use [`custody.BindRouted`](#bind-a-custom-transport).

Start a worker with `w := custody.Bind[client.Endpoint](&host)`, poll it with `w.Step()` and transfer the grant with `next, ok := w.Move(&host)`. The [two-role test](../examples/ports/testdata/linked_test.go) keeps one connection per role, moves the worker while a buffer is on loan and delegates the buffer after settlement.

Each `Poll` reports the original position, observed peer, rank, progress count and error. A transport error leaves the position unchanged and propagates with the progress count. The owner decides whether to retry or stop. A late or misrouted completion returns `custody.ErrCompletion`. The transport still owns that completion. Keep one connection binding per session and retain partial work across polls.

### Recover a lost poll reply

If a worker can lose the answer to a poll, call `driver, ok := w.Numbered(retryable)` once. On success the [driver](../custody/driver.go) revokes all copies of `w` and keeps the most recent report, including partial progress and any error. The owner serializes calls and keeps the error stable while the report is current. An error ends the run unless the supplied function classifies it as temporary. For a host that returns the exact sentinel, one such function is `func(err error) bool { return err == iox.ErrWouldBlock }`.

1. Start with `driver.Drive(1)`. A blocked poll also consumes its number.
2. If the reply goes missing, repeat the same number to recover the saved report. After a successful `driver.Move(&host)`, use the new grant’s `Drive` method.
3. Acknowledge the report before asking for the next number. A repeated refusal stays a refusal even if the resource has since become available. A new attempt needs a new number.

### Bind a custom transport

The two ends of a message can be at different instructions. The [player](../examples/ports/player.koto) acquires a buffer before sending a turn. The [court](../examples/ports/court.koto) starts by receiving it. Counting from zero, the send is instruction 1 and the receive is instruction 0. Both endpoints identify the turn as exchange 0.

| Exchange | Player instruction | Court instruction |
| --- | --- | --- |
| 0 | 1 · send turn | 0 · receive turn |
| 1 | 2 · delegate frame | 1 · accept frame |
| 2 | 3 · receive move | 2 · send move |

Read the two addresses for the turn from the link report.

```sh
koto link -protocol examples/ports/pair.json | jq -c '.schedule[] | select(.exchange == 0)'
```

On the player's side, `peer` is `court` and `peer_code` is 2. On the court's side, `peer` is `player` and `peer_code` is 1. Peer codes count from one in [manifest order](../examples/ports/pair.json). Both rows have `exchange: 0`.

Only the sender has an `output_index`. Each role counts its own sends and delegations from zero across all peers. The player sends the turn at output 0 and delegates the frame at output 1. The court's reply is its first output, so exchange 2 has index 0 at the court.

Local instructions omit all four address fields. The same convention applies to `execution.next` when you [supply a history](#inspect-a-partial-history). For a delivery in `execution.in_flight`, look up the row in `schedule` with the same `exchange` and the sender's role. A pending delivery alone gives no evidence of loss.

The linker numbers messages and transfers in the same order as [transport replay](../examples/ports/routes.json). These numbers identify exchanges within one linked plan. Independent messages can still arrive in either order. Scope each route to the right session and plan, including after a restart. An exchange number alone cannot identify a session or authenticate a peer.

On all five targets, `KotoExchange()` returns the number for the current exchange. For a local step, return or failed endpoint it returns `0xffffffff` (read a WebAssembly result as unsigned with `>>> 0`).

Use `KotoCommitExchange(exchange, peer, rank)` for a network completion. Take the exchange from the delivery or the original request and the peer from its route. A wrong number, wrong peer or local step returns zero before the endpoint looks at the rank. Keep an early delivery for its own turn. Use `KotoCommitAt` for local completions.

The numbers are constants in the generated code. An ordered channel can keep its existing encoding. A transport that reorders messages can carry an exchange number in its own header.

The [message port example](../examples/ports/channels.mjs) sends two words per message, the exchange and the value. With Node.js 24 and `koto` on `PATH`, run `node examples/ports/channels.mjs` from the repository root to play the award round with TypeScript and WebAssembly.

For a Go host, give the endpoint an importable package name and omit `-transport`. The generated file has no imports.

```sh
transport=$(mktemp -d)
mkdir -p "$transport/player"
koto link -protocol -role player -package player -o "$transport/player/endpoint.go" examples/ports/pair.json
```

Wrap it with [`custody.BindRouted`](../custody/exchange.go) to run it under the same worker and replacement rules as `custody.Bind`.

```go
w := custody.BindRouted[player.Endpoint](&host)
progress, result, done, err := w.Step()
```

The host implements `Local(offer)` for acquire, release and close, and `Exchange(id, offer)` for messages and transfers. Both return a completion, a progress count and an error.

A transport error leaves the offer pending even after partial progress. A mismatched delivery returns `custody.ErrCompletion` with the reported progress. Only a matching receive can fail with `custody.ErrRank`. Check the route and exchange **before** accepting a resource. The endpoint cannot undo a transfer the host has already made.

The [mailbox example](../examples/ports/testdata/exchange_test.go) moves the worker while a frame is on loan. The owner settles that loan before delegating. The court sees the transfer early and a duplicate turn late. Only the matching transfer lets it claim the frame.

### Run a role inside a Go service

Generate a package when a supervisor needs to replace a worker during a round. The example below uses the module dependencies from the [framed example](../examples/framed/go.mod).

```sh
service=$(mktemp -d)
cp examples/framed/go.mod examples/framed/go.sum "$service/"
round=examples/framed/testdata/award/round.json
mkdir -p "$service/award"
koto link -protocol -role table -transport stream -package award -o "$service/award/table.go" "$round"
GOWORK=off go -C "$service" build ./award
```

The owner goroutine calls `session, worker, err := award.Open(ctx, addresses, announce)`. Before opening connections, `Open` records each peer's address for this round. If a peer uses `listen://`, the optional `announce` callback receives the bound listener address before outbound connections start. The callback can reuse the map for the next round without changing where this round connects.

Keep the context alive for the owner's lifetime. After a successful open, serialize all calls on that goroutine and call `session.Shutdown()` once, including on cancellation. [Complete Go example](../examples/framed/testdata/native/service_test.go)

| Operation | Obligation |
| --- | --- |
| `worker.Drive(n)` | Start with 1. Keep at most one unanswered request. A false second result means the request was refused. |
| `session.Poll()` | Service the runtime once. `iox.ErrWouldBlock` means no progress. A failed worker report leaves its error here. |
| `session.Replace(worker)` | Bind the successor at this owner. All copies of the old grant expire together. Reissue any unanswered number. |
| `worker.Retry(peer, index)` | After confirmed loss, pass the latest eligible send's `peer_code` and `output_index`. Delegations cannot be retried. Finish a blocked retry before continuing. |
| `session.Settle()` | After `Done`, return outstanding receipts. On `iox.ErrWouldBlock`, poll the runtime and repeat. A failed write remains an error. |
| `session.Shutdown()` | Revoke the worker, return unsent storage, drain accepted sends and stop the runtime. |

The table receives two bids before it sends its first award. Look up that send in the same plan you compiled.

```sh
koto link -protocol "$round" | jq -c '.schedule[] | select(.role == "table" and .peer == "north" and .output_index != null) | {position,exchange,peer_code,output_index}'
```

At instruction 3, the table sends exchange 2 to the north player. The table's first output is 0, so a confirmed loss of that award calls for `worker.Retry(2, 0)`. If the worker lost the owner's reply to a poll, repeat `worker.Drive(n)` with the same poll number instead. That recovers the result without sending a second award.

### What remains live

The program counter selects the peer directly. Acquiring a record advances the program without consuming a peer. On a refused publication, the owner keeps the sealed record. On acceptance, it keeps the receipt until both `Done` and `Released` hold. A worker replacement retains access to this same owner. It cannot move the kernel loan into a fresh runtime.

The owner also keeps the [admission history](../examples/framed/inventory.lean). Each output index has one original address and one retry address. Each address can publish once. Both banks share one set of accepted record identities. A successful send adds its identity. A failed submission can retry the same sealed record. Returning a receipt frees the provider slot and leaves its old identity in the set. For a finite plan with $m$ sends, the set contains at most $2m$ records. This storage is separate from the provider’s live receipt budget.

The standalone command polls locally. The [service](#run-a-role-inside-a-go-service) exposes numbered polls through `worker.Drive(n)`. Bind one connection to the current worker, start at 1 and wait for each reply before issuing the next number. Keep this mode for the entire session. A blocked poll consumes a number. Repeating the last number returns its recorded reply, even after a completion arrives. Zero, gaps, expired requests and fresh polls after a terminal reply are refused. Numbers never wrap.

If a worker disconnects with one reply outstanding, the supervisor can bind a successor through `session.Replace(worker)` at the original owner. Have the successor repeat the outstanding number. Only a request that never ran can issue a new poll. A retired worker cannot issue one. The supervisor supplies the connection binding and owner reachability. A poll number alone confers no authority. [Recovery proof](../Proof/PortDrive.lean) · [Interrupted worker test](../examples/framed/testdata/native/drive_test.go)

The generated owner accepts one trusted loss report for the latest committed send to each peer before close. The replacement copy carries the retained rank and has its own receipt. The command assumes reliable delivery by default. It never infers loss from elapsed time or from a local completion. The [handoff test](../examples/framed/testdata/native/owner_test.go) supplies the loss observation explicitly.

For admission, charge a direct draft at acquisition and credit it at release. Charge other originals when sending, including one record per delegation. Allow one extra record per ordinary send. Retain these reservations through final drain even if a reusable buffer settles sooner. The largest prefix sum gives the shared output reservation under this policy. Applying that calculation per peer and taking the maximum gives the uniform provider table size, with a minimum of one slot. Provider input storage and control reservations have separate charges.

Each resident reserves two requests for input and two for control. Framed input can also keep one unfinished message per resident. The [policy proof](../Proof/PortPolicy.lean) computes the least budget in each resource dimension when these reservations can overlap independently with any prefix of sends and retries. This bound concerns reserved capacity. It makes no prediction about which peaks coincide on a running host.

The [Lean companion](../Proof/PortNative.lean) checks the projected calls, compact operands and output capacities. The compiler reads the peer names, receive counts and pool sizes back from the generated Go declarations. Replay reconstructs the `urex.NewPolicy` argument from the checked counts and the selected provider. For example, the two-player table needs four control requests even when all four output receipts fit.

The [cost proof](../Proof/PortDrive.lean) compares the exact call trace with the statically resolved actions and bounds the register bank. This cost excludes transport, scheduling, retries inside the provider and the optional portable binding.

To replay the [standalone table](#compile-a-linked-role), return to the repository root in the shell where you built it. `$work` points to its output directory and `$round` to its manifest.

```sh
lake build Proof
lake env lean -DwarningAsError=true --run "$work/main.go.proof.lean" "$work/main.go" "$round"
```

Replay reopens the manifest, the declared source or image files and the Go command. Use `-check` for a fresh translation and comparison of both artifacts. The proof assumes the connection mapping is truthful and the runtime implements the stated ownership transitions. [Proof scope](../correspondence.md#finite-protocols)

## Go and client execution

A [Go block](../compiler.md#embedding-go) after the protocol can provide host methods for `koto compile`. A method receives or supplies the rank of a whole message. The same source still determines the client’s message order and rank bounds when compiled for a client. To generate a Go client from that source, use `koto compile -portable`.

`koto compile` binds messages to concrete Go methods. A send takes a `uint32`. A receive returns a `uint32` before the progress count and error. Other operations take no arguments. All calls end in `(uint64, error)`. A nil error commits the action. Otherwise the host retains its partial work for the next poll. A permanent failure requires caller handling. The machine returns the progress count separately from the rank and terminal flag.

The [player binding](../examples/ports/player.json) and [court binding](../examples/ports/court.json) use the same serialized [table](../examples/ports/testdata/table.go). The generated pair test checks all seven events, handoff with a loan, a stale worker and invalid ranks. To bind one role in isolation, use a temporary package.

```sh
work=$(mktemp -d)
koto ir -o "$work/court.kir" examples/ports/court.koto
cp examples/ports/testdata/table.go "$work/"
go -C "$work" mod init example.org/court
go -C "$work" mod edit -require code.hybscloud.com/koto@v0.0.0 -replace "code.hybscloud.com/koto=$(pwd -P)"
GOWORK=off koto compile -binding examples/ports/court.json -host "$work" -o "$work/court.go" "$work/court.kir"
GOWORK=off koto check -binding examples/ports/court.json -host "$work" -target "$work/court.go" "$work/court.kir"
GOWORK=off go test ./internal/gogen -run TestPortPair
koto compile -o "$work/court.wasm" "$work/court.kir"
```

The Go certificate takes two files. Supply the generated Go and the exact input to `koto compile`. In this example the input is `court.kir`. Compiling `examples/ports/court.koto` directly yields the same Go, but its certificate requires that source file instead.

Two players can send values of the same type. A Go type check alone would allow the referee to read either player's register. The [regression test](../internal/gogen/port_recognize_test.go) makes the second player's Boolean control a decision assigned to the first. The modified method still type-checks, but the proof fails.

Koto reads the generated method back, including the cell numbers in the send and return expressions. The `operands` theorem checks those expressions against the mapping from receives to registers. Go computes both arms of a decision before it selects a rank. The [arithmetic proof](../Proof/PortArithmetic.lean) accounts for those reads and divisions too. For every accepted execution prefix, `goRank` shows that the recovered expression runs on the compact bank and gives the protocol rank in `uint32` arithmetic. For protocols with `choose`, `goMeaning` relates that result to the source rule at the same instruction.

```sh
lake build Proof
lake env lean --run "$work/court.go.proof.lean" "$work/court.go" "$work/court.kir"
```

`koto compile` also accepts `.go`, `.hpp`, `.cs` and `.ts`. Each instance starts at position zero. Inspect `KotoPosition()`, `KotoOffer()`, `KotoSlot()`, `KotoSize()` and `KotoValue()` without advancing.

| Offer | Action | Offer | Action |
| --- | --- | --- | --- |
| 0 | Return | 4 | Release |
| 1 | Send | 5 | Acquire |
| 2 | Receive | 6 | Delegate |
| 3 | Close | 7 | Accept |

Slots are numbered from 1 in introduction order. Zero means no slot. Size is the message or result cardinality and value is the offered send or result rank.

When the host commits an action, call `KotoCommit(reply)` with the received rank or zero for other instructions. It returns 1 on advancement. A terminal or invalid machine returns 0. Position 4,294,967,295 signals failure. Use unsigned interpretations of WebAssembly i32 results.

To link several C++ clients, include each generated header in its own `.cpp` file. Keep each `koto::Endpoint` in that translation unit and pass ranks between host functions. The [player](../examples/ports/testdata/clients/player.cpp) sends turn 6 to the [court](../examples/ports/testdata/clients/check.cpp) and receives move 2 in either link order.

Run `sh examples/ports/clients.sh` with Go, Lean, C++17, a .NET SDK, Node.js, TypeScript and Koto on the path. The Go transport test opens a loopback TCP listener. [Proof scope and assumptions](../correspondence.md#finite-protocols)
