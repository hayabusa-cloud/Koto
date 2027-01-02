# A framed send with a pending release

A player has already read the verdict when a new worker takes over the sender. The sender has closed its output. Its I/O runtime still holds the buffer. The new worker must finish the release without sending the verdict a second time.

When `Framed.TrySend` accepts the frame, the [Go host](host.go) gets a receipt. The [endpoint](send.koto) advances past the send, closes its output, and reaches `release payload`. The new worker resumes there with access to the original I/O owner. Once `Receipt.Return` succeeds, the endpoint returns `true`.

[Run the sender](#run) · [Understand retries](#what-to-retry) · [Run the gate](#compile-and-run-the-gate) · [Generate a multiplayer service](#generate-the-table-and-both-players) · [Check the receipt proof](#check-the-receipt-proof)

## From one send to a multiplayer game

| Scenario | What to follow |
| --- | --- |
| [A player carries a key between visits](#carry-a-key-between-visits) | The room can close while the gate is still sending an earlier decision. |
| [Two rounds share one frame slot](#two-rounds-share-one-frame-slot) | A pending send keeps the first receipt. A pending release keeps the second. |
| [Two players bid for one prize](#change-a-tie-breaker-during-play) | A new rule takes effect while both players still have a frame on loan. |
| [A new worker takes over](#hand-off-a-pending-release) | The worker can change while the original host still holds the receipt. |
| [A player hands a buffer to the court](#follow-a-buffer-across-a-handoff) | The buffer can change hands once the last loan settles. |
| [Two players claim one item](#generate-the-table-and-both-players) | The same table runs with Go players or with TypeScript and WebAssembly clients. |
| [A reply goes missing](#retry-an-award-on-a-new-route) | The table sends the recorded award on another route without deciding the winner again. |
| [Regroup 64 players between rounds](#regroup-64-players) | Choose how to group the players and where to run the relays before the next round starts. |
| [Change routes during a round](#change-routes-with-an-award-in-flight) | Keep the bids already collected and deliver the award to the players still waiting. |

## What to retry

When a poll returns `ErrWouldBlock`, the [generated sender](send_koto.go) stays at its current instruction. The two [loopback tests](send_test.go) show how that instruction determines what the host retains and what the next poll retries.

Here the receipt tracks a local frame. In the [lobby](../lobby/README.md#waiting-for-a-receipt), a receipt is a message from the other participant. The peer can acknowledge delivery while the sender’s runtime still holds the buffer.

| Where the sender blocks | What the host keeps | What the next poll retries |
|---|---|---|
| `send true` while the only record is occupied | The previous frame’s receipt | Sending `true` |
| `release payload` while the final byte is on loan | The accepted frame’s receipt | Returning that receipt |

In `TestFramedReceiptReuse`, the host first sends `false`. Even after that frame settles, its receipt holds the only record slot. The generated sender tries to send `true` and blocks. Once the host returns the old receipt, the retry succeeds. The new frame uses the same slot with a different generation. The test waits until the new receipt can be returned, then checks that a copy of the old receipt can neither observe nor release the new frame.

`TestFramedSend` encodes `true` as 8,193 identical bytes to put the final byte in a block of its own. The test pauses after the peer reads the whole frame. At that point the I/O owner has processed completions for the header and the first 8,192 payload bytes. Stopping the send gives `Done=true`, `Released=false` and `Written=8192`.

A [successor process](owner_test.go) asks the original owner to poll the pending release. The owner keeps the machine, host and bytes until the final completion. The receipt then records `Written=8193` and can be returned once. The test also runs the same schedule with the send allowed to drain.

## Two rounds share one frame slot

The [round role](../execution/round.koto) sends a banner, then asks the player whether to play again. Run the [live example](round.sh) from the repository root with the [framed runtime prerequisites](#run).

```sh
sh examples/framed/round.sh
```

The script compiles the server against a [Go host](testdata/round/round_host.go). The [player](testdata/round/player.koto) sends its answers over a local session and reads each banner over TCP. Both sides send first. The [test](testdata/round/round_test.go) records them separately, then [links their reports](../../realization/roles.md#combine-independent-recordings) at four points.

| Point | Messages still in flight | What the server can do |
| --- | --- | --- |
| Next turn | The player has asked to continue and has yet to read the first banner. | Retry the second send once generation 1 frees the slot. |
| Waiting | The player has read the second banner. Both queues are empty. | Keep the buffer. Generation 2 still appears in `blocked_by`. |
| Settled | Both queues remain empty. | At the same release instruction, return the receipt. |
| Return | Both queues remain empty. | The role has retired the buffer and holds no receipt. |

The server keeps [two local histories](../execution/README.md#record-the-worker-and-owner-separately). The worker records polls and the owner records admissions and completions. Both record a successful release. The proof checks that every order preserving these histories gives the same next instruction and outstanding loans. The provider readings narrow down where the actual admissions and completions occurred.

The live test covers two rounds. [Lean reads both roles](testdata/round/Play.lean) and checks their behavior for every finite sequence of polls, including choices the player could have made.

The [server binding](testdata/round/binding.json) names the Go method for each action. The [same Lean renderer](../../Proof/EndpointGo.lean) that checks a compiled endpoint uses those names to reconstruct the server from its switch arms. The [comparison](testdata/round/Emitted.lean) covers every byte of the Go file. Changing a branch, reporting completion on a retry, or calling a different method breaks the match.

Each 8,193-byte banner occupies two provider blocks. Before dispatching the last completion, the test lets the player read the final byte. At that point the provider has returned only the two blocks of the first frame. Dispatching the completion raises the count to four without sending another bit.

Token 7 names the host’s one slot. The [owner](testdata/round/round_host.go) checks the proposed generation before invoking the provider. A blocked send can retry that generation. After the first receipt settles, the test offers its old identity again. The owner refuses it even though the slot is free. The next generation succeeds.

The terminal event summarizes settlement of the whole receipt, which may require several kernel completions. Koto [reconstructs those events](../execution/README.md#check-a-frame-against-the-provider) independently from the calls and the provider’s block counts.

The server supplies no loan declarations. After each owner event it samples the receipt’s `Released` field. A separate counter measures the blocks the provider has returned. Koto [infers the loans](../execution/README.md#recover-loans-from-busy-buffers) of both generations and checks the recording against the player’s history. The receipt can still occupy a record slot after the backing blocks have returned.

The script also [checks the complete match](testdata/round/Play.lean) in Lean. The same two recordings must account for the queue contents, the execution of each typed turn and the final release. Repeating a turn takes no extra poll.

## Carry a key between visits

In this dungeon, a player can carry one key. A party member can spend it while the entrance is open. Suppose the player arrives in time, but the game has to wait before it can send the reply. Does the player still get in?

The [gate](gate/gate.koto) decides from the visit it received. Each player has a separate instance of this role. The room sends one record per visit. The gate sends the player one Boolean and carries the remaining inventory into the next visit.

| Visit | New key | Entry allowed at arrival | Reply | Key after the reply |
| --- | --- | --- | --- | --- |
| First | Yes | No | Closed | Kept |
| Second | No | Yes | Open | Spent |
| Third | No | Yes | Closed | None |

### From the room to the socket

1. The [room](gate/room.go) uses `tempo.Both` to track party membership and the entry window over the same events. At arrival, `NewVisit` in the [Go block](gate/gate.koto) applies `mayEnter` to the current pair. The room sends the pickup and eligibility bits together as one `Visit` over a local `sess` queue.
2. The [binding](gate/host.json) connects the role to two methods on the [Go host](gate/host.go). The same [Go block](../../compiler.md#embedding-go) defines `ReceiveBool`. When the queue is empty, the host keeps the pending `kont` suspension. The first successful call takes one visit and returns `foundKey`. The test queues the next visit before the second call. That call still returns `mayEnter` from the first visit.
3. The [generated method](gate/gate_koto.go) follows the branches for those bits. On the second visit it reaches `SendBool(true)`. The host creates one `kont` suspension for that reply. Each call to `takt.Advance` tries to submit a one-byte frame through `urex`.
4. The [test](gate_test.go) keeps the first receipt after the player has read the frame. The only record slot is occupied, so the next send returns `iox.ErrWouldBlock`. The room closes the entrance. A second attempt still finds the slot occupied. Both attempts leave the machine at the same send instruction with the same suspension.
5. Returning the first receipt frees the slot. When `Framed.TrySend` accepts the second frame, the host resumes the suspension and the gate advances to the state without a key. The I/O owner still has to observe settlement and return the new receipt.

Eligibility here is a rule about arrival time. If a game requires permission at transmission time, its host must check that permission again before each offer and define what happens on refusal.

### Compile and run the gate

The [service](gate/gate.koto) separates its two laws. `access` determines who gets through. `inventory` determines who keeps a key. Run `koto check examples/framed/gate/gate.koto` from the repository root to see both results and the reduction for a player holding a key. You can [change the decision and check it against the original laws](../../realization/roles.md#change-an-implementation) without running a server.

Run the following from the repository root with the [Linux runtime requirements](#run) and `koto` on your path. The checkout includes a generated Go machine, Lean certificate and verification record for Linux/amd64. Skip the `koto compile` line to check those files unchanged, or run it to regenerate all three for your host.

```sh
export GOWORK=off LAKE_ARTIFACT_CACHE=true
gate=examples/framed/gate
go -C examples/framed list -deps ./gate > /dev/null
koto compile "$gate/gate.koto"
sh "$gate/check.sh"
go -C examples/framed test -race -count=1 -run '^Test(Gate|VisitSnapshot)$' -v . ./gate
```

The [check](gate/check.sh) first runs `koto check -target` against the current source, binding, host and generated files. It then imports the generated certificate into the [game proof](gate/turn.lean). `Gate.client` derives the expected replies from the two laws for any implementation of the contract. `Gate.series` also checks the actual graph address and remaining inventory. Both cover every finite sequence of visits starting without a key. The host may wait any finite number of polls for the visit and again for the outgoing slot. It supplies both fields of the same visit and commits the reply once.

The script also compiles [a second implementation](gate/revised.koto) to TypeScript. This version branches on eligibility first and declares no laws of its own. With `-against gate.koto`, the compiler proves that its graph satisfies the original laws. [Gate.revision](gate/revision.lean) then applies the same client proof to that graph.

What if the gate is already waiting to send a denial? At [address 3](gate/gate_koto.go#L74) the player has found a key. Committing the reply must leave that key available on the next visit. The script uses `relocate -pc 3` to check that the new graph can resume with the same pending reply and future offers. Its result concerns the graph. The original I/O owner remains responsible for any outstanding receipts.

Try replacing the last `Turn(false, held || v.foundKey)` in the revision with `Turn(false, held)`. Both versions send a Boolean, but the changed version discards a key found during a denied visit. Run `koto check -against "$gate/gate.koto" "$gate/revised.koto"`. The failed `inventory` law gives the exact call to inspect, `reduce step(false, Visit(true, false));`.

The graph proof assumes the host supplies the right permission. The [room test](gate/room_test.go) checks the Go block against all four room states and both values of `foundKey`, then checks every room event from each state. For example, replacing `&&` with `==` in `mayEnter` would admit a nonmember while the entrance is closed. The method would still return a Boolean, but the room test would fail.

The [loopback test](gate_test.go) runs the three visits over TCP. Look for `closed, open, closed` and zero outstanding receipts. The graph proof allows any finite wait. It cannot establish when a frame slot will become available.

## Change a tie breaker during play

In [the prize round](../../realization/roles.md#change-a-rule-during-a-request), North and South each submit a bid. Both versions guarantee an eligible winner and a one-round cooldown after a winning tie. They differ on who wins the tie. From the repository root, use the same [runtime setup](#run) as the gate.

```sh
sh examples/framed/prize.sh
```

The [room](testdata/prize/room.go) reads the bids from two `sess` endpoints. Each reply travels as a four-byte word on its player's framed connection. The first change happens while South's receive is suspended. South then wins the tie. The [owner](testdata/prize/game_test.go) refuses two changes that would revoke that decision. Once both sends commit, the rule can change while both receipts are still outstanding.

Each owner submits its payload before the next change. Both receipts refuse early return. The next round starts in cooldown, with the only record slot on each connection still occupied. After the original owners settle the first two frames, the service finishes both cooldown replies. North wins the next tie. The [test](testdata/prize/prize_test.go) checks the actual frames and the final record and receipt counts.

The script checks both generated Go methods and the tables they use. An [overlay](testdata/physical/instrument.go) records the frame events produced by each call. The [replay](testdata/prize/check.lean) checks that after every call, each owner has queued exactly the replies committed to that player so far. At a rule change, the preceding calls tell us which payloads are still on loan. Every prefix of each loan satisfies the [receipt invariant](loans.lean).

The [proof of this run](testdata/prize/replay.lean) shows that both payloads were on loan at the same successful change. Move those loans ahead of the first decision and the service polls and both owners' individual histories stay the same, yet replay rejects the recording. It also rejects a forced change, swapped players or a missing final debit. The proof assumes complete observations in call order, serialized owner access and faithful reporting of kernel completions.

To keep the recording, both tables and the proof, give the script a new directory. The second command checks the exported theorems with all six kernels in the pinned Lean toolchain. It requires `bubblewrap` and permission to create its sandbox.

```sh
proof="$(mktemp -d)/prize"
sh examples/framed/prize.sh --proof "$proof"
lake check --from-export "$proof/Prize.export" --paranoid
```

## Hand off a pending release

A new worker can take over immediately if it can still reach the original host. To move to a fresh host, the sender must first wait for the send to settle and return its receipt. The test attempts the move before each condition holds. Each refusal leaves the current worker able to continue. Once both conditions hold, the new host can poll the finished machine. [Handoff test](send_test.go)

The code can change too. Run `sh examples/framed/revision.sh` from the Koto root with the [native setup](#run). The [second layout](testdata/revision/sender.kir) puts the release at address 1 instead of 2. The first blocked poll moves the worker from 2 to 1. After handoff, the successor polls the same receipt and moves back to 2. Both moves happen while the runtime still holds the last byte. In the stop case the second move also sees a final send result. Release still has to wait.

The [script](revision.sh) checks both images against the same source, compiles both Go machines and verifies the two resume tables embedded in the host. The [test](testdata/revision/worker_test.go) checks both address changes and reuses the sender's checks for delivery, settlement and final charges.

The [three-way verdict](testdata/port/verdict.koto) separates acquisition from publication. Its [host](testdata/port/payload.go) retains a sealed record on a refused send and uses the same native receipt for release. Run `sh examples/framed/port.sh` from the Koto root with the same runtime setup to exercise both handoff schedules. [Protocol semantics](../../realization/ports.md)

## Generate both sides of Round

The [two-round example](#two-rounds-share-one-frame-slot) lets you inspect a handwritten host. You can also generate the host for each participant. The server sends a banner and the player sends a choice. Both send first, so each side needs somewhere to keep the incoming message until it reaches its receive.

From the repository root, put the two sources beside their manifest and compile a package for each role.

```sh
work=$(mktemp -d)
cp examples/execution/round.koto examples/framed/testdata/round/player.koto examples/framed/testdata/round/room.json "$work/"
for role in server player; do
  mkdir "$work/$role"
  koto link -repeat -role "$role" -package "$role" -transport framed \
    -o "$work/$role/$role.go" "$work/room.json"
done
```

Pass `-check` to compare both saved files with a fresh compilation. To use fixed-width records over a byte stream, choose `-transport stream` on both sides. Both encodings use one payload byte by default. The two packages import `code.hybscloud.com/koto/custody` and the [native runtime](go.mod).

The [driver](testdata/exchange/exchange_test.go) supplies addresses and schedules the work. Each participant serializes these calls.

1. Call `Open` with the other role’s name as the address key. One side listens on `listen://127.0.0.1:0` and announces the bound address to the other.
2. Start at `worker.Drive(1)`. If the report is lost, repeat its number to recover it, even after `session.Replace`. A received `Blocked` report counts as an attempt. Service the connection with `session.Poll()` and use the **next** number to retry.
3. After `Done`, call `session.Settle()`. On `iox.ErrWouldBlock`, keep polling and retry settlement. Always call `session.Shutdown()` once when finished, including on failure.

Run `sh examples/framed/exchange.sh` under the [Linux prerequisites](#run). The test chooses `-record-bytes 8193` on both sides so the final payload byte occupies a second block. It compares generated and direct control, fills the only slot, replaces a worker and stops a send while its last completion is pending. The peer can already have every byte while the sender still owes a block return.

In [the retry test](testdata/exchange/retry_test.go), the owner accepts call 1 and loses its reply. A second worker process repeats call 1 before the owner handles the final completion. The test compares retaining the original grant with replacing it. A replacement without the owner fails, and a revoked grant can neither recover call 1 nor issue call 2. In both runs a separate peer process receives one record. The owner returns two blocks, then drains the connection on shutdown. All processes run on one machine.

To [check the provider transitions](../../realization/lifetime.md#derive-the-inventory-from-the-provider), run `sh examples/framed/exchange.sh "$src"` with a clean source tree for the `urex` version in [go.mod](go.mod) and the module dependencies in the Go cache. This mode rebuilds the proof from source without opening a socket. To save it for independent replay, export `KOTO_EXCHANGE_EXPORT` with a new output path before running the script. Then run `lake check --from-export "$KOTO_EXCHANGE_EXPORT" --paranoid` on the resulting file.

## Generate the table and both players

In the multiplayer example, Ada and Bo send bids of the same type. The [table](testdata/award/table.koto) considers the north bid first, and the [lineup](testdata/award/round.json) seats Ada in the north. Ada therefore wins regardless of which bid arrives first. Swapping the seats changes the winner.

The [Go service walkthrough](../../README.md#generate-a-go-service-and-two-clients) shows how to build an importable package and generate both clients. To run all three roles together, use the [Linux setup](#run), Node.js 24, and a matching `koto` on your path. Run the following command from the repository root.

```sh
sh examples/framed/native.sh
```

The [script](native.sh) compiles all three roles to Go commands. Each player listens on a separate address, and the table connects by name. The [test](testdata/native/owner_test.go) checks all three return values. The script also runs the same table with [TypeScript and WebAssembly clients](testdata/native/play.mjs) in both seat orders. It repeats the game with `urex.Framed` and `urex.ByteStream` without changing the game sources. [Compile one participant](../../realization/ports.md#compile-a-linked-role)

Both players receive the same result. To tell the replies apart, the [client setup](testdata/award/seats.mjs) reads the [peer codes and exchange numbers](../../realization/ports.md#bind-a-custom-transport) for each seat from the link report. Before either player sends a bid, it checks the table’s code and the bid’s exchange number against `KotoPeer()` and `KotoExchange()` on each endpoint.

Each connection carries one bid and one award, so the host can identify the reply by its connection alone. The [socket test](testdata/native/play.mjs) first tries the other seat’s exchange number, then the other seat’s code as the sender. The client keeps waiting until both the sender and the exchange match.

To embed the table in a Go server, add `-package award` to the [linked role command](../../realization/ports.md#run-a-role-inside-a-go-service). The [service example](testdata/native/service_test.go) keeps a single I/O owner and replaces the worker after every attempt. The successor can recover the last answer, including a blocked receive or the final result. The old worker loses its grant immediately.

The table receives two bids before it sends its first award. Both endpoints know that award as exchange 2. The table stores it as output 0. To retry the award after a confirmed loss, the successor reads `peer_code` and `output_index` from the table's send in the same [link report](../../realization/ports.md#run-a-role-inside-a-go-service) the clients use.

In the loss test, the relay discards the first reply before either client sees it. The original owner still holds the receipt. A successor takes over, retries the recorded answer once and sends the other reply. The generated and handwritten Go implementations face the same faults, including a blocked release, a stale worker and a move that would abandon the original owner. The test reports dispatches by operation. Separate runs can take different numbers of polls.

The [interruption test](testdata/native/drive_test.go) stops a worker process just before or just after the first send. In the second case, both the worker and the player miss a reply. Each needs a different recovery step.

| Missing reply | What the successor does |
| --- | --- |
| The I/O owner’s answer to the worker | Repeat the [poll number](../../realization/ports.md#what-remains-live) to recover the recorded answer without sending the award again. |
| The table’s award to a player | Once the host reports the loss, send another copy of the same award. The owner keeps both receipts until their respective sends settle. |

This policy retains the replacement copy until final drain. The table can reserve four output records for two sends with one possible retry each. The test uses three. Given a known loss and a choice of schedules, the [route planner](#retry-an-award-on-a-new-route) can find a smaller reservation.

While the release is blocked, the test measures allocations for both methods against the same live owner. It copies only the worker’s position and data. The probes leave both unchanged and count separately from the workload. After settlement, the test checks that the owner still remembers every issued identity.

To compare the table’s polling method with [direct Go](testdata/native/owner_test.go), run `KOTO_COMPARE_CODE=1 sh examples/framed/native.sh`. For each provider the script compares instruction bytes and relocation records in one build without race instrumentation. It also counts disassembled instructions and static call sites. These counts apply to the two methods on that compiler and architecture. The [polling cost proofs](../../realization/finite-contract.md#recurring-service-and-polling-cost) compare operations on a shared input history. Neither comparison measures kernel work or end-to-end latency.

## Follow a buffer across a handoff

The [player](../ports/player.koto) sends a turn to the [court](../ports/court.koto), then gives the court the buffer. Both sides return `Scout`. Run this example from the Koto root with the CLI on your path.

```sh
sh examples/framed/transfer.sh
```

The player’s first attempt to delegate the buffer has to wait because the runtime has yet to process the send. The [test](testdata/physical/player_test.go) replaces the worker after every poll and asks for the last result again. The new worker sees the same result. Only a fresh poll after the send settles can transfer ownership.

What if the kernel accepts no bytes? For a nonempty send, `-EAGAIN` lets `urex` resubmit the same bytes under the same receipt. A zero result or any other error stops the connection. The [replay test](testdata/physical/check.lean) inserts each kind of completion before a successful attempt. Only the `-EAGAIN` history passes.

Two more runs stop the player before it can delegate. One stops just after admission, before the first submission. The other waits until the peer has read the word, then stops the owner before it processes the payload completion. The receipt first reports a cancellation with zero bytes written. The late completion raises that count to four. The cancellation stands, and the owner can now return the receipt.

### Bring a badge into the room

The [player](testdata/entry/player.koto) starts with two buffers. One carries a badge from the host. The other holds a vote. Run the [room](testdata/entry/room.json) with both providers from the Koto root.

```sh
sh examples/framed/entry.sh
```

The [test](testdata/entry/player_test.go) changes workers while the vote is on loan. After settlement, the player reuses that cell for the reply. The court takes the badge and sends it back unchanged. A second test consumes a ticket during connection setup. The [service](../../realization/ports.md#start-with-a-buffer-from-the-host) must refuse the batch and leave the other ticket available.

### Two connections, one award

The same script runs the [table](testdata/physical/table_test.go) with two players. The table sends both players the same award. The test simulates one loss report per player, so the table keeps four receipts across a worker change. Repeating the last poll must leave all four intact.

In the `retryStop` run, the first player reads the original award before the table retries it. Shutdown cancels the retry. The two copies carry the same value over the same connection, yet their receipts record different outcomes. The owner keeps originals and retries in separate arrays. [Replay](testdata/physical/overlap.lean) uses the array and index to check each result.

The order matters. If the original fails, the queued retry cannot succeed on that connection. If shutdown finds the original still on loan to the kernel, `urex` releases the queued retry first. The [release order test](testdata/physical/overlap.lean) reverses those releases. Each receipt still has the same history, but Lean rejects the combined trace.

Across connections, the owner routes completions by token. Both connections can use slot zero in their own record tables, but they share one reservation pool. Two outstanding submissions must have distinct tokens. If a cancellation names a submission, both must finish before replay permits reuse of the target token.

The script prints an evidence directory. Open `framed.lean` or `stream.lean` for the [player replay](testdata/physical/check.lean) and the corresponding `*-table.lean` for the table. A [test-only Go overlay](testdata/physical/instrument.go) records the provider’s events and reads the owner’s receipts independently. The [checker](flow.lean) follows each record and reservation through reuse, submission, completion and release.

The [loan proof](loans.lean) follows each ticket at every cut of those histories. A submission creates a loan. The matching target completion ends it. A cancellation or a receipt notice cannot end it. A debit retires the ticket’s private claim even if delivery failed. The proof distinguishes reused tokens by numbering submissions within each ticket. The generated service stores no extra counter for this proof. The replay assumes the recorder sees all events in owner order.

For each prefix, `execute_ticket` also computes an input schedule for the [source interpreter](../../Proof/KernelExecute.lean). A submission and a target completion update the host. Only the debit commits the private release and lets the computation return. The resulting host and residual code must agree with the recorded ticket phase. This check follows one receipt at a time. The application buffer may still have other borrowers.

In the table proof, `cancelCut` shows the owner's live requests before replacement and after the new worker repeats the last poll. The test reads the route table twice and compares both snapshots with the requests reconstructed from the trace. Changing just one token keeps the count right but fails the check. In every complete replay, the owner must dispatch each of these requests before reusing its token or returning the connection’s capacity.

For each output, [Lean matches the reservation](testdata/physical/charges.lean) to the record that borrowed it. The ticket, generation and position in the trace must agree at both booking and return. Lean recomputes the balance from the live tickets at every change.

The totals alone can hide a mistake. Assign both control reservations to the first connection and the second has no control capacity of its own. Or return a reservation as soon as the caller sees a stop, while the kernel still holds the send buffer. The [table tests](testdata/physical/overlap.lean) preserve every amount and reject both histories.

To see why the last send is only part of the story, compare `cancel` and `cancelRoutes` in the table proof. Each route entry records how many output events have already occurred. A receive and its cancellation can both finish at the same output position. Each has a separate token. Whichever completes first, the other still needs its own completion. The [route checker](testdata/physical/routes.lean) also keeps the target token unavailable for reuse while its cancellation is pending.

Before returning input or control capacity, the owner must have released each observed output on that connection generation and retired all its observed requests. Other connections can keep working. The caller can return a released receipt later.

Replay covers one-shot requests on the dialed connections in these examples. It assumes faithful capture, correct connection bindings and truthful kernel results. The generated command and package contain no tracing hooks.

## Regroup 64 players

The table can accept a whole group in either seat. A [relay](testdata/award/relay.koto) forwards the first claim in its group, or passes if everyone passed. On the way back, it sends the same award to both children. A group looks like one player to its parent.

Use the [same setup as the two-player game](#generate-the-table-and-both-players). Run the script from the repository root. The optional argument sets the player count.

```sh
sh examples/framed/tree.sh 64
```

The [lineup](testdata/award/tree.json) has five roles. The script compiles each once per provider. The [launcher](testdata/award/tree.mjs) starts 64 players, 62 relays and one table on loopback. It passes addresses to the programs and checks all 127 return values. The generated programs exchange the bids and awards. Each relay connects to two children and listens for its parent.

The first run splits each group in halves. The second splits it into a third and the remainder. The seat order stays fixed, so the same player wins. A third run checks that the item stays unclaimed when everyone passes.

Now suppose the first player needs six service units to get ready. All other players are ready immediately. Each merge costs one unit after both children are ready. The [planner](testdata/award/Select.lean) rejects a deadline of six and seats the late player directly at the table to finish in seven. Once every command has drained, a new player takes the first seat. Everyone starts ready, so six units suffice. Both providers play all five rounds.

Seat order matters even for timing. With three players, readiness bounds `[0, 1, 0]` need three units because the middle player must play in a subgroup. The same bounds in the order `[0, 0, 1]` need only two. The [placement proof](testdata/award/Schedule.lean) shows that the planner always finds a fastest ordered tree for a nonempty roster. The cost measures when the table can decide. Broadcasting the award and settling the loans take additional time.

Regrouping changes when the table can decide while leaving the total reservations unchanged. Each of the 126 edges carries one bid and one award. Each end reserves a receipt for the original send, one for a possible retry and two requests for control. Across all 127 commands that adds up to 504 receipts and 504 control requests.

The launcher adds up the generated policies and checks the planner’s result for each resource. Even with seven units available, the planner rejects 503 receipts. It also rejects a budget that moves one control request into the ordinary pool. The total number of requests stays the same, but a connection could run short during shutdown. These figures describe installed capacity. Actual use depends on losses and completion order.

Resources on two hosts cannot always be combined. Consider four players. Count one connection end with its two output reservations as one unit. A player needs one unit, the table needs two and each relay needs three. Both deployments below have twelve units.

| Host capacities | Can the four players play? |
| --- | --- |
| `4, 4, 1, 1, 1, 1` | No. After the two relays take three units each, no host has room for the table. |
| `4, 4, 2, 2` | Yes. The table fits on the third host. The players can use the remaining units. |

The [host planner](testdata/award/Placement.lean) derives each capacity from all ten limits. For a fixed provider it can place whole commands whenever a placement exists. The launcher checks each assignment against the generated Go policies before starting the round. The 64-player run exercises the same two cases with 62 relays. After the roster change it redistributes the commands across two budgets. All processes run on loopback, with the same merge cost for every connection.

The [proof](testdata/award/Tree.lean) checks the message types and the local rules against the linked programs. For every finite binary tree, the only complete vector of replies gives the first claim in seat order to every participant. The group bid captures exactly what an outside table can observe by placing other players before or after that group. This argument concerns completed exchanges. The deployment supplies the correct connections and sufficient service to finish them.

## Change routes with an award in flight

Ada and Bo sit in seats 61 and 62 of a 64-player game. Both claim the item. Everyone else passes. The first claim in seat order wins. Players send bids up a tree of relays, and the table sends the result back down.

In the [previous example](#regroup-64-players), the host waited for each round to finish before changing the groups. Suppose eight players already know that Ada won and you want to move a group to a different relay now. Keeping the seats in order preserves the winner, but a new relay could send the award twice. How can the host tell which messages are still due?

Each [relay](testdata/award/relay.koto) visits its left child and then its right child, once to collect bids and once to deliver awards. Within each phase, the relay’s next instruction tells the host whether it has served neither child, just the left child or both. With the current tree, these positions identify every completed exchange.

Use the [same setup as the two-player game](#generate-the-table-and-both-players) and run this from the repository root.

```sh
sh examples/framed/regroup.sh
```

The [client](testdata/award/regroup.mjs) creates 62 TypeScript relays and 64 WebAssembly players. Only the two links to the generated Go table use loopback sockets. Inside a group, a sender and receiver commit one rank together in memory. The link report supplies the [peer codes and exchange numbers](../../realization/ports.md#bind-a-custom-transport) for each port. The tree assigns a participant to each port.

Follow three changes in the same round.

1. **Three bids have crossed private links.** One relay has heard from both children. Its parent has heard only from the left. The north group grows from 60 seats to 62, bringing both claimants into the group. The client continues with the remaining 121 private bids. The north relay forwards Ada’s claim to the table.
2. **The table has sent the award.** The [Go test](testdata/physical/regroup_test.go) replaces the worker while the original `urex` owner holds the send buffer. The client proposes a split of 48 and 16, then settles on 32 and 32 before any relay takes the award. Ada and Bo are now in the south. The [check](testdata/award/Regroup.lean) keeps the bid the table actually heard. The north relay can deliver Ada’s award even though everyone in its new group passed.
3. **Eight players have finished.** The client changes an untouched branch and rejects the same change in the branch that already delivered the award. It completes 45 more private sends in the north. The original owner then dispatches the first send completion. The second table reply lets the south group deliver its 62 awards.

When collection or delivery is underway, the client pauses the participants and reads the relay positions once. The [route checker](testdata/award/Progress.lean) reconstructs the completed exchanges from those positions and the current tree. It uses that snapshot for every proposal in the batch. Once a participant advances or the host installs a new tree, the next decision needs a fresh snapshot.

For a route to work, each participant’s completed exchanges must appear at the start of its proposed sequence, with the same peer, port and rank. Independent branches can run in either order. The [proof](testdata/award/Rendezvous.lean) shows that this condition is necessary and sufficient for one schedule to complete all those local sequences. The client saves the actual exchange order for replay.

After Lean checks both providers, the script prints a summary for each one.

```text
framed: verified table, routes, replies and settlement
  Private bids     3 completed, 121 remaining
  Private awards   17 completed, 45 remaining in the north, 62 in the south
```

Each row counts exchanges inside the two groups at the point when the routes changed. Of the 17 awards already sent, nine reached other relays and eight reached players. The two links to the table are counted separately.

When the worker changes, the 62 relays have two sends each and the table owes one reply to the south. That makes **125 sends**. At the last route change, 17 have completed and 108 remain. Eight players know the winner, yet `Return` on the first table receipt still yields `iox.ErrWouldBlock`. The original I/O owner must stay reachable through settlement.

All 127 participants return the [same result as in an uninterrupted round](testdata/physical/LiveProgress.lean). The counts above measure protocol messages. Route selection, checking and byte transfer have their own costs.

### Replay a saved round

The script prints a directory labeled `Regrouping evidence`. Use the path from your own run to check both providers again without opening sockets or starting the players. Run this command from the same Koto checkout.

```sh
sh examples/framed/regroup.sh --replay /path/to/evidence
```

The script compares the saved Go, TypeScript and WebAssembly programs and their proofs with fresh compiler output. It then rebuilds the [replay](testdata/physical/Live.lean) for each provider from the route proposals, endpoint results and recorded I/O events. It checks the bids heard by the table, every participant’s result and the pending send through settlement. The saved directory stays unchanged.

The bid and award counts appear when the [phase checks](testdata/physical/LiveProgress.lean) can compare the relay positions with the exchanges on both sides of each change. If a recording starts after bidding, the summary says which checks were skipped.

Use a trusted recording. The event files contain Lean declarations. To inspect the two checks from the original run, open `framed-live.lean` and `stream-live.lean`.

To keep a smaller recording, save these 18 files together. Replay rebuilds the Lean modules from the matching checkout.

| What to keep | Files |
| --- | --- |
| Generated programs | `framed.go`, `stream.go`, `north.ts`, `south.wasm`, `ada.wasm`, `bo.wasm` |
| Proofs | Each program’s filename with `.proof.lean` appended |
| Route proposals, results and I/O events | `framed.json`, `framed-outcomes.json`, `framed.events` and the corresponding three `stream` files |

## Retry an award on a new route

Ada and Bo both claim one item. The [table](testdata/award/table.koto) gives the north seat first choice and announces the winner to both players. Swapping the seats changes who wins. A reply lost on the way to the first player must still name the original winner.

The [driver](award.sh) builds the Go table, a [TypeScript player](testdata/award/player.koto) and a [WebAssembly player](testdata/award/guest.koto). Use Node.js 24 and the [Linux setup](#run) below. Put the matching `koto` on your path and run the driver from the repository root.

```sh
sh examples/framed/award.sh
```

Two HTTP/2 engines exchange bids in memory. The table sends its first reply through `urex` over loopback TCP. A relay reads the whole frame and discards it before the first player sees it. This way the relay can report a definite loss while the I/O owner still holds the frame.

At that point the [host](testdata/award/award_test.go) gives `koto link` the calls and deliveries it has recorded so far. The [resulting schedule](../../realization/ports.md#plan-a-route-change) needs two slots. One holds the original frame. The other can serve both datagrams in turn.

1. The new worker retains access to the original owner. It sends the second player's reply over QUIC, then retries the first reply using the saved award.
2. The host polls the table and both clients in the proposed order. It compares each actual delivery, settlement and successful call with the plan.
3. At positions `[6,3,3]` both clients have their verdicts and the table has closed. The first poll to release the frame still blocks. The original owner processes the final completion and the table can finish.

The driver repeats both seat orders with a handwritten table. It compares the state sizes and complete histories. [Linked replay](../../realization/ports.md#change-routes-with-a-reply-in-flight) checks that four exchanges were consumed and five copies settled. The application test checks who won. The roster and item are fixed for the round.

### Check the cost of the retry

Can a different schedule use fewer copies? At the instant the relay drops the frame, Ada still needs her reply and Bo’s reply has yet to be sent. The two carry the same verdict, but each belongs to a different exchange. The [traffic bound](testdata/award/Traffic.lean) counts distinct packets that must reach a receiver and have no copy available at the cut. Each requires at least one new issue, even if an earlier loan ends.

The [game proof](testdata/award/Contest.lean) checks both seat orders. The recorded continuation uses exactly two new copies and peaks at two simultaneous loans. The first minimum holds for every schedule reaching the same positions. The second compares schedules that keep the original loan until both verdicts arrive. The final two events settle that loan and let the table release the frame.

To replay the proofs, pass a new directory to `--proof`. The script derives both certificates from the calls recorded during that run. Use the [independent checkers](../../validation.md#delivery-and-copy-capacity) with the matching Lean toolchain.

```sh
proof=$(mktemp -d)/award
sh examples/framed/award.sh --proof "$proof"
lake check --from-export "$proof/round.export" --paranoid
lake check --from-export "$proof/reverse.export" --paranoid
```

### Try different transports

The [web host](testdata/web/provider_test.go) exchanges the bids with WebSocket and returns the awards over a loopback WebTransport session. It splits each masked bid after seven payload bytes, resubmits the unconsumed suffix on `ErrMore` and waits for the next span on `ErrWouldBlock`. The remaining nine bytes exercise a [rotated key](../../refs/protocols.md#supported-go-operations) on a full word and the final byte.

Run the same round with local copies of `zws` and `zh3`, or pin both providers to published versions. The script creates a temporary module from the sender's [Go dependencies](go.mod).

```sh
sh examples/framed/award.sh /path/to/zws /path/to/zh3
```

For a published pair, `--versions` verifies the downloads and rejects replacements or a change to either requested version.

```sh
sh examples/framed/award.sh --versions v0.1.2 v0.1.2
```

Go selects one `urex` version for the sender and both providers. The script prints that version alongside the selected protocol modules, then checks HTTP/2, WebSocket and QUIC operations against the sources used by the build.

Both pairs of providers must produce byte-identical histories for each seat order. The proof covers the reported events. The example exercises the concrete adapters and assumes that the original owner stays reachable.

## Run

The sender uses [`urex` v0.3.0](https://github.com/hayabusa-cloud/urex/releases/tag/v0.3.0) over loopback TCP. Use Linux 6.18 or newer with `io_uring` enabled, Go 1.27 or newer, and Koto's pinned Lean version. The race detector requires a C compiler. Atomix Go is optional.

Run these commands from `examples/framed` with `koto` on your path. Set `GOWORK=off` to use the versions in this module's [go.mod](go.mod). With the dependencies cached or vendored, both sender tests can run offline.

```sh
export GOWORK=off
go list -deps -test . > /dev/null
```

The [saved evidence](send_koto.go.json) targets Linux/amd64. On another supported Linux architecture, [regenerate the sender](#regenerate-the-sender) for that target first. Otherwise, verify the checked-in files directly. Verification leaves them unchanged.

```sh
koto check -binding host.json -host . -target send_koto.go send.koto
go test -race -count=1 -v .
```

The tests run the generated and handwritten senders against real receipts. They compare machine sizes, check the bytes read by the peer and count allocations while `Receipt.Return` reports `ErrWouldBlock`. The allocation measurement covers the pending release alone. Socket setup, submission, scheduling and latency have separate costs.

### Regenerate the sender

After changing the endpoint, host or Go target, check `go env GOOS GOARCH`. Run the following command to replace the generated Go, Lean certificate and evidence report, then repeat the [verification and tests](#run).

```sh
koto compile -binding host.json -host . -o send_koto.go send.koto
```

### Build from the instruction graph

You can also compile the sender from a portable `.kir` file. Run the following from the repository root. It builds in a temporary copy so the checked-in files stay intact. Compare the four instructions printed by `cat` with the [calls in the generated method](../../README.md#from-a-message-to-a-go-method).

```sh
work=$(mktemp -d)
cp -R examples/framed "$work/"
(
  set -e
  cd "$work/framed"
  export GOWORK=off
  go mod download
  koto ir -timeout 30m -o send.kir send.koto
  cat send.kir
  koto compile -binding host.json -host . -o send_koto.go send.kir
  koto check -binding host.json -host . -target send_koto.go send.kir
  go test -race -count=1 -run '^TestFramedSend$' -v .
)
```

## Check the receipt proof

Download the `framed-receipt-proof` artifact from a [CI run](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml) and extract `Receipt.export`. From the Koto checkout for that run, use the pinned Lean toolchain on a system that supports Lake's sandbox.

```sh
lake check --from-export /path/to/Receipt.export --paranoid
```

The checkers replay the exported theorems. These include the conditions under which a release consumes the buffer claim and debits the reservation exactly once. Replaying the export needs only the Lean toolchain and its sandbox. To check how the theorems correspond to the sender and the runtime source, rebuild the export.

### Rebuild the export from source

The proof script runs with module downloads disabled. From `examples/framed`, download the sender's dependencies first. Then fetch the matching `urex` source archive. It includes the separate `tools/verify` module that Go omits from the runtime download.

```sh
export GOWORK=off
go mod download
tag=$(go list -m -f '{{.Version}}' code.hybscloud.com/urex)
src=$(mktemp -d)
curl -fsSL "https://github.com/hayabusa-cloud/urex/archive/refs/tags/$tag.tar.gz" |
  tar -xz -C "$src" --strip-components=1
sh proof.sh "$src"
```

If the dependencies are cached or vendored and you already have the matching `urex` checkout, pass its directory directly to `sh proof.sh`. The initial `koto check -target` allows eight minutes for host and proof checking. Set `KOTO_PROOF_TIMEOUT` to change that deadline for a cold build.

The script reads the files Go selects, including editor overlays. It checks `host.go` against the sender's [compilation record](send_koto.go.json). Each Go file the framed and receipt checkers read must match the supplied `urex` source tree byte for byte. The two Lean models have separate [pinned checksums](testdata/urex-proofs.sha256). On success, the script prints the path to `Receipt.export` for replay.

If the send is refused, the sender stays at the send instruction and keeps its previous receipt. On acceptance, the host stores the receipt for the sealed record it submitted. Lean follows that identity through close to the generated release instruction. A successful lookup at admission establishes the slot bounds for later polls. If the slot now holds a different generation, the poll returns closed and leaves the release instruction in place. If the matching record is done and its storage is released, returning its receipt consumes the source buffer claim. For a live reservation, the seven charged amounts are debited exactly once. [Sender proof](receipt.lean) · [urex receipt model](https://github.com/hayabusa-cloud/urex/blob/v0.3.0/proofs/Urex/Receipt.lean)

A worker may hand off the sender after any finite number of unsuccessful polls. Each poll preserves the suspended machine and selects no receipt for reclamation. The first poll that finds the accepted generation done and released consumes the buffer claim and finishes the sender. A successor that promises the same replies must be able to tell when that last loan settles, even if the send already reports `Done` in both states. [Handoff and first-return proofs](receipt.lean)

In the [receipt bridge](receipt.lean), `moving_pending` holds for every finite prefix of unsuccessful polls, even if the owner never receives a terminal completion. `moving_return` relates the first successful return to the continuation after release. Both quantify over checked changes of layout between polls and count one instruction dispatch per receipt poll. They assume a valid provider snapshot at each poll and continued access to the same issued handle.

The same script generates the [award table](#generate-the-table-and-both-players) as a command and an importable package for both providers. A [source check](testdata/native_source_test.go) reads which receipt array each operation uses, extracts the wait condition and checks how the stream provider forwards borrowing and submission. The [table proof](table.lean) follows an original or replacement receipt across admissions to other slots. Even a terminal short write can free a receipt. The source step can commit only if the provider also reports four payload bytes and no error, and the logical loan ledger permits release.

Before admission, the generated owner checks the output address and the sealed record. Each original or retry address can publish once. The record and receipt identify the same provider, endpoint, slot and generation. The owner remembers accepted records for equality checks after returning their receipts.

The [inventory proof](inventory.lean) derives vacancy and freshness from those two checks. An accepted handle occupies one slot until its matching generation is done and released. A drain finishes exactly when each outstanding handle gets a visit in that state. Those visits may occur on different passes. On a complete drain, the owner returns every receipt exactly once. The proof makes no prediction about when a completion arrives.

The `notification` theorem connects this inventory to the [observed events](#follow-a-buffer-across-a-handoff). At a terminal notice for a matching generation, a poll retires the handle exactly when every submitted target has a completion. The proof assumes the notice describes that record and the release flag agrees with its phase. A cancelled send can meet this retirement condition even though the output failed.

What must survive a worker change? Hold the other inputs fixed, including drafts, sealed records and retry permissions. The `replacement` theorem characterizes numbered poll replies and receipt reclamation by the last report and the live slots, assuming a possible ready state for each live handle. The `owner_iff` theorem also covers both admission checks. The service retains the report, slots and issue history at the original owner. Only the worker grant changes.

The proof trusts the Go source recognizers. It assumes the same provisioned layout at admission and at each attempted poll, and one serialized owner of the machine and host across handoff. The TCP test observes the peer and the receipt under that ownership discipline. A worker on another host must retain access to the original I/O owner until settlement. Koto can check a proposed move that gives up that access against the terminal reports at the cut. [Worker grants](../../realization/execution.md#worker-retries-at-a-surviving-custodian)
