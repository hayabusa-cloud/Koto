# A framed send with a pending release

A TCP peer can finish reading a frame while the runtime still holds the sender’s buffer. If a worker takes over at that point, sending the frame again could deliver the verdict twice. The only action left is to return the receipt.

The [endpoint](send.koto) sends `true`, closes its output and releases `payload`. The send commits when `Framed.TrySend` accepts the frame and gives the [Go host](host.go) a receipt. Closing the output prevents further sends. Once the runtime finishes using the buffer, `Receipt.Return` can succeed and the endpoint can return `true`.

[Run the sender](#run) · [Check the receipt proof](#check-the-receipt-proof)

## From one send to a multiplayer game

| Scenario | What to follow |
| --- | --- |
| [A new worker takes over](#hand-off-a-pending-release) | The worker can change while the original host still holds the receipt. |
| [A player hands a buffer to the court](#follow-a-buffer-across-a-handoff) | The buffer can change hands once the last loan settles. |
| [Two players claim one item](#generate-the-table-and-both-players) | The same table runs with Go players or with TypeScript and WebAssembly clients. |
| [A reply goes missing](#retry-an-award-on-a-new-route) | The table sends the recorded award on another route without deciding the winner again. |
| [64 players compete](#regroup-64-players) | Each relay represents a group of players. Changing the grouping preserves the winner when the seat order stays fixed. |

## What to retry

When a poll returns `ErrWouldBlock`, the [generated sender](send_koto.go) stays at its current instruction. The two [loopback tests](send_test.go) show how that instruction determines what the host retains and what the next poll retries.

| Where the sender blocks | What the host keeps | What the next poll retries |
|---|---|---|
| `send true` while the only record is occupied | The previous frame’s receipt | Sending `true` |
| `release payload` while the final byte is on loan | The accepted frame’s receipt | Returning that receipt |

In `TestFramedReceiptReuse`, the host first sends `false`. Even after that frame settles, its receipt holds the only record slot. The generated sender tries to send `true` and blocks. Once the host returns the old receipt, the retry succeeds. The new frame uses the same slot with a different generation. The test waits until the new receipt can be returned, then checks that a copy of the old receipt can neither observe nor release the new frame.

`TestFramedSend` encodes `true` as 8,193 identical bytes to put the final byte in a block of its own. The test pauses after the peer reads the whole frame. At that point the I/O owner has processed completions for the header and the first 8,192 payload bytes. Stopping the send gives `Done=true`, `Released=false` and `Written=8192`.

A [successor process](owner_test.go) asks the original owner to poll the pending release. The owner keeps the machine, host and bytes until the final completion. The receipt then records `Written=8193` and can be returned once. The test also runs the same schedule with the send allowed to drain.

## Hand off a pending release

A new worker can take over immediately if it can still reach the original host. To move to a fresh host, the sender must first wait for the send to settle and return its receipt. The test attempts the move before each condition holds. Each refusal leaves the current worker able to continue. Once both conditions hold, the new host can poll the finished machine. [Handoff test](send_test.go)

The [three-way verdict](testdata/port/verdict.koto) separates acquisition from publication. Its [host](testdata/port/payload.go) retains a sealed record on a refused send and uses the same native receipt for release. Run `sh examples/framed/port.sh` from the Koto root with the same runtime setup to exercise both handoff schedules. [Protocol semantics](../../realization/ports.md)

## Generate the table and both players

In the multiplayer example, Ada and Bo send bids of the same type. The [table](testdata/award/table.koto) considers the north bid first, and the [lineup](testdata/award/round.json) seats Ada in the north. Ada therefore wins regardless of which bid arrives first. Swapping the seats changes the winner.

The [Go service walkthrough](../../README.md#generate-a-go-service-and-two-clients) shows how to build an importable package and generate both clients. To run all three roles together, use the [Linux setup](#run), Node.js 24, and a matching `koto` on your path. Run the following command from the repository root.

```sh
sh examples/framed/native.sh
```

The [script](native.sh) compiles all three roles to Go commands. Each player listens on a separate address, and the table connects by name. The [test](testdata/native/owner_test.go) checks all three return values. The script also runs the same table with [TypeScript and WebAssembly clients](testdata/native/play.mjs) in both seat orders. It repeats the game with `urex.Framed` and `urex.ByteStream` without changing the game sources. [Compile one participant](../../realization/ports.md#compile-a-linked-role)

To embed the table in a Go server, add `-package award` to the [linked role command](../../realization/ports.md#run-a-role-inside-a-go-service). The [service example](testdata/native/service_test.go) keeps a single I/O owner and replaces the worker after every attempt. The successor can recover the last answer, including a blocked receive or the final result. The old worker loses its grant immediately.

In the loss test, the relay discards the first reply before either client sees it. The original owner still holds the receipt. A successor takes over, retries the recorded answer once and sends the other reply. The test also checks a direct Go implementation under the same schedule, including a blocked release, a stale worker and a move that would abandon the original owner.

The [interruption test](testdata/native/drive_test.go) stops a worker process just before or just after the first send. In the second case, both the worker and the player miss a reply. Each needs a different recovery step.

| Missing reply | What the successor does |
| --- | --- |
| The I/O owner’s answer to the worker | Repeat the [poll number](../../realization/ports.md#what-remains-live) to recover the recorded answer without sending the award again. |
| The table’s award to a player | Once the host reports the loss, send another copy of the same award. The owner keeps both receipts until their respective sends settle. |

This policy retains the replacement copy until final drain. The table can reserve four output records for two sends with one possible retry each. The test uses three. Given a known loss and a choice of schedules, the [route planner](#retry-an-award-on-a-new-route) can find a smaller reservation.

To compare the table’s polling method with [direct Go](testdata/native/owner_test.go), run `KOTO_COMPARE_CODE=1 sh examples/framed/native.sh`. The script compares instruction bytes and call relocations in one build without race instrumentation. This check is specific to the two methods, compiler and architecture. It excludes worker records, transport setup and kernel work.

## Follow a buffer across a handoff

The [player](../ports/player.koto) sends a turn to the [court](../ports/court.koto), then gives the court the buffer. Both sides return `Scout`. Run this example from the Koto root with the CLI on your path.

```sh
sh examples/framed/transfer.sh
```

The player’s first attempt to delegate the buffer has to wait because the runtime has yet to process the send. The [test](testdata/physical/player_test.go) replaces the worker after every poll and asks for the last result again. The new worker sees the same result. Only a fresh poll after the send settles can transfer ownership.

What if the kernel accepts no bytes? For a nonempty send, `-EAGAIN` lets `urex` resubmit the same bytes under the same receipt. A zero result or any other error stops the connection. The [replay test](testdata/physical/check.lean) inserts each kind of completion before a successful attempt. Only the `-EAGAIN` history passes.

Two more runs stop the player before it can delegate. One stops just after admission, before the first submission. The other waits until the peer has read the word, then stops the owner before it processes the payload completion. The receipt first reports a cancellation with zero bytes written. The late completion raises that count to four. The cancellation stands, and the owner can now return the receipt.

### Two connections, one award

The same script runs the [table](testdata/physical/table_test.go) with two players. The table sends both players the same award. The test simulates one loss report per player, so the table keeps four receipts across a worker change. Repeating the last poll must leave all four intact.

In the `retryStop` run, the first player reads the original award before the table retries it. Shutdown cancels the retry. The two copies carry the same value over the same connection, yet their receipts record different outcomes. The owner keeps originals and retries in separate arrays. [Replay](testdata/physical/overlap.lean) uses the array and index to check each result.

The order matters. If the original fails, the queued retry cannot succeed on that connection. If shutdown finds the original still on loan to the kernel, `urex` releases the queued retry first. The [release order test](testdata/physical/overlap.lean) reverses those releases. Each receipt still has the same history, but Lean rejects the combined trace.

Across connections, the owner routes completions by token. Both connections can use slot zero in their own record tables, but they share one reservation pool. Two outstanding submissions must have distinct tokens. A token becomes available again when its submission completes.

The script prints an evidence directory. Open `framed.lean` or `stream.lean` for the [player replay](testdata/physical/check.lean) and the corresponding `*-table.lean` for the table. A [test-only Go overlay](testdata/physical/instrument.go) records the provider’s events and reads the owner’s receipts independently. The [checker](flow.lean) follows each record and reservation through reuse, submission, completion and release.

For each output, [Lean matches the reservation](testdata/physical/charges.lean) to the record that borrowed it. The ticket, generation and position in the trace must agree at both booking and return. Lean recomputes the balance from the live tickets at every change.

The totals alone can hide a mistake. Assign both control reservations to the first connection and the second has no control capacity of its own. The [ownership test](testdata/physical/overlap.lean) keeps every amount unchanged. Replay rejects the assignment because each connection needs its own input and control reservations before it can borrow storage. At shutdown the owner can still return receipts after those reservations have ended.

Replay assumes faithful capture, correct connection bindings and truthful kernel results. The generated command and package contain no tracing hooks.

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

The [proof](testdata/award/Tree.lean) checks the message types and the local rules against the linked programs. For every finite binary tree, the only complete vector of replies gives the first claim in seat order to every participant. The group bid captures exactly what an outside table can observe by placing other players before or after that group. This argument concerns completed exchanges. The deployment supplies the correct connections and sufficient service to finish them.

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

Supply two source directories, or specify exact versions available from your Go module proxy. The script works in a temporary module. With `--versions`, it verifies the downloads and rejects a replacement or a different selected version.

```sh
sh examples/framed/award.sh /path/to/zws /path/to/zh3
```

```sh
sh examples/framed/award.sh --versions "$ZWS_VERSION" "$ZH3_VERSION"
```

Both options check selected HTTP/2, WebSocket and QUIC operations against the Go sources used by the build. The two pairs of providers must produce byte-identical histories for each seat order. The proof covers the reported events. The example exercises the concrete adapters and assumes that the original owner stays reachable.

## Run

This example uses urex v0.2.5 on Linux 6.18+ with io_uring and loopback TCP. Use Go 1.27+ and Koto's pinned Lean version. Atomix Go is optional. [urex release](https://github.com/hayabusa-cloud/urex/releases/tag/v0.2.5)

Run these commands from `examples/framed` with `koto` on your path. Let Go resolve the dependencies before Koto checks the host. If you have vendored the module, Go uses that copy and both sender tests can run offline.

```sh
export GOWORK=off
go list -deps . > /dev/null
```

The [saved evidence](send_koto.go.json) targets Linux/amd64. On another supported Linux architecture, [regenerate the sender](#regenerate-the-sender) for that target first. Otherwise, verify the checked-in files directly. Verification leaves them unchanged.

```sh
koto verify -binding host.json -host . -target send_koto.go send.koto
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
  koto verify -binding host.json -host . -target send_koto.go send.kir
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

The proof uses a separate Go module, `tools/verify`, from the full urex source tree. From `examples/framed`, fetch the tag selected by the example and run the proof. The initial `koto verify` allows eight minutes for host and proof checking. Set `KOTO_PROOF_TIMEOUT` to change that deadline for a cold build.

```sh
tag=$(GOWORK=off go list -m -f '{{.Version}}' code.hybscloud.com/urex)
src=$(mktemp -d)
curl -fsSL "https://github.com/hayabusa-cloud/urex/archive/refs/tags/$tag.tar.gz" |
  tar -xz -C "$src" --strip-components=1
sh proof.sh "$src"
```

If you already have a checkout or an extracted source archive for that tag, pass its directory to `proof.sh`. With Go dependencies cached or vendored, the script runs offline. It runs `koto verify`, reads the host and provider files selected by Go (including editor overlays), and checks the two Lean models against their [pinned checksums](testdata/urex-proofs.sha256). It prints the path to the new `Receipt.export` for replay.

If the send is refused, the sender stays at the send instruction and keeps its previous receipt. On acceptance, the host stores the receipt for the sealed record it submitted. Lean follows that identity through close to the generated release instruction. A successful lookup at admission establishes the slot bounds for later polls. If the slot now holds a different generation, the poll returns closed and leaves the release instruction in place. If the matching record is done and its storage is released, returning its receipt consumes the source buffer claim. For a live reservation, the seven charged amounts are debited exactly once. [Sender proof](receipt.lean) · [urex receipt model](https://github.com/hayabusa-cloud/urex/blob/v0.2.5/proofs/Urex/Receipt.lean)

A worker may hand off the sender after any finite number of unsuccessful polls. Each poll preserves the suspended machine and selects no receipt for reclamation. The first poll that finds the accepted generation done and released consumes the buffer claim and finishes the sender. A successor that promises the same replies must be able to tell when that last loan settles, even if the send already reports `Done` in both states. [Handoff and first-return proofs](receipt.lean)

The same script generates the [award table](#generate-the-table-and-both-players) as a command and an importable package for both providers. A [source check](testdata/native_source_test.go) reads which receipt array each operation uses, extracts the wait condition and checks how the stream provider forwards borrowing and submission. The [table proof](table.lean) follows an original or replacement receipt across admissions to other slots. Even a terminal short write can free a receipt. The source step can commit only if the provider also reports four payload bytes and no error, and the logical loan ledger permits release.

The [inventory proof](inventory.lean) covers every original and retry slot. An admitted handle occupies one slot until its matching generation is done and released. A drain finishes exactly when each outstanding handle gets a visit in that state. Those visits may occur on different passes. Given a fresh handle at each admission and a free destination slot, the owner returns every receipt exactly once on a complete drain. The proof makes no prediction about when a completion arrives.

The `notification` theorem connects this inventory to the [observed events](#follow-a-buffer-across-a-handoff). At a terminal notice for a matching generation, a poll retires the handle exactly when every submitted target has a completion. The proof assumes the notice describes that record and the release flag agrees with its phase. A cancelled send can meet this retirement condition even though the output failed.

What must survive a worker change? Hold the rest of the endpoint fixed, including drafts, sealed records and retry permissions. To answer numbered polls and identify the exact receipt each visit can return, the successor needs access to the last poll report and the live slots. The `replacement` theorem proves both directions, assuming each live receipt could eventually be returned. The service keeps both at the owner. Only the worker grant changes.

The proof trusts the Go source recognizers. It assumes the same provisioned layout at admission and at each attempted poll, and one serialized owner of the machine and host across handoff. The TCP test observes the peer and the receipt under that ownership discipline. A worker on another host must retain access to the original I/O owner until settlement. Koto can check a proposed move that gives up that access against the terminal reports at the cut. [Worker grants](../../realization/execution.md#worker-retries-at-a-surviving-custodian)
