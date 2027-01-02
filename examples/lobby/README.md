# Multiplayer ready check

Eight players can start a game only if everyone is ready. Six tables combine votes in pairs and pass them up to a referee. The referee’s decision travels back down the same tree. A single `false` vote should reach everyone as a `false` result.

[Run a vote](#run) · [Replay a room](#checking-a-recorded-room) · [Wait for a receipt](#waiting-for-a-receipt) · [Use bounded queues](#bounded-session-transport) · [Change the referee](#revise-the-referee-during-a-round) · [Move a queue slot](#moving-a-queue-slot) · [Review a ballot](#reviewing-a-pending-ballot) · [Repeat a review](#recurring-reviews) · [Run all checks](#reproduce-acceptance)

## Run

Use Go 1.27 or newer and the pinned Lean toolchain. Run the commands from the Koto repository root. The CLI and the lobby have separate Go modules. `GOWORK=off` lets each command use its own module.

The examples use `-mod=vendor` to run with the bundled runtime packages. To use the published versions in [go.mod](go.mod), switch to `-mod=readonly`. You can [compare the bundled sources with a fresh copy](../../validation.md#check-the-go-modules) before running the vote.

First, use `koto link` to predict the messages and results for one room. Then run 32 rooms and compare each with that prediction.

```bash
GOWORK=off go run ./cmd/koto link examples/lobby/inferred.json > /tmp/koto-lobby-split.json
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect /tmp/koto-lobby-split.json -rooms 32
```

For each message, the Go host checks the peer, direction, and value. It also compares each participant’s return value with the prediction. Each room has 15 participants. They exchange 14 messages on the way up and 14 on the way down. Each of the six tables hands its work to another worker once.

```text
rooms=32 participants=480 messages=896 handoffs=192 all_ready=false
```

To see a unanimous vote, use `unanimous.json` in both commands. You can also disable worker handoffs with `-handoff=false`. The messages and results should stay the same, and the handoff count should drop to zero.

[Unanimous room](unanimous.json) · [One player away](split.json) · [Room with inferred peers](inferred.json)

### How the room is wired

Four Koto programs, compiled to Go, cover all 15 participants. A ready player votes `true` and an away player votes `false`. Each table sends `left && right` to its parent and waits for the final decision. The referee computes `ready = left && right`, sends `ready` to both children, and returns it.

[Ready player](ready/role.koto) · [Away player](away/role.koto) · [Table](table/role.koto) · [Referee](referee/role.koto)

In [the room description](inferred.json), the referee and tables name their children. Each table uses `null` for the two exchanges with its parent. The players omit their peer lists entirely. The 28 names supplied determine all 56 entries. Compare the result with [the fully specified room](split.json). Both produce the same messages and return values.

For an incomplete room description, the host reads the routes once at startup from the report supplied with `-expect`. A fully specified room can run directly.

Each field can appear only once. For instance, `source` and `Source` both select the same field. The host rejects a report if any vote or return value is missing or `null`. A negative vote must say `false` explicitly.

By default, the host runs the participants concurrently with one `net.Pipe` per edge and one byte per Boolean. The [host](wire/port.go) uses `tempo.Both` to track session progress and ballot ownership together. It applies `mayExchange` before each exchange and `mayRelease` before releasing the buffer. Release requires a closed session and a ballot the participant still owns. The example includes its [runtime packages](go.mod) and their licenses.

With `-expect`, startup matches each manifest source to its reference in the report and selects the installed Go machine by the compiler's recorded source SHA-256. A checked copy of a player program can therefore use a different filename. A source revision requires a matching compiled machine. Each omitted peer must have been inferred in the supplied report. A report can also serve a manifest that pins more of those peers to the same names. If the report lacks a source reference or digest, run `koto link` again.

With handoff enabled, each table transfers its machine and port together to a successor goroutine after the first incoming vote commits. The table moves its ballot to `pending` before the first vote. The successor continues at the saved instruction and releases `pending` through the original ballot slot when the session ends. This exercises a live move between workers in one Go process. The proof models exclusive custody and synchronous commitments. The race-tested Go driver supplies the concrete handoff and the stream behavior.

With `-handoff=true -lose-reply`, the table’s first worker disappears after receiving a ballot and before keeping its poll acknowledgment. The owner retains the machine and wire port. A successor obtains a new ticket and tries the old one first. The owner returns `Stale` without running the receive again. The successor uses its new ticket to receive the second ballot. The room must still match the linked prediction for every frame and result. An in-process mutex serializes access to each moving table. [Recovery sequence](recovery.go) · [Ticket checks](custody/gate.go) · [Checked retry model](../../realization/execution.md#worker-retries-at-a-surviving-custodian)

To exercise the kernel network stack, add `-transport tcp` to the application command. It opens a loopback TCP connection for each edge. The receiver validates the ballot and writes a one-byte receipt. The sender advances after reading that receipt. A room exchanges 28 ballot bytes and 28 receipt bytes, in addition to TCP/IP framing. A reported transport failure aborts the room. All workers in this demonstration run in one process.

### Handing off between votes

The first vote has committed when a worker hands off the table. What still has to happen? In the [relay](table/relay.koto), `shift report` separates the work of collecting a verdict from the work of telling both children. The clause reads the first vote and calls `resume report(vote)`. The saved code receives the second vote, reports the pair’s decision to the parent and waits for the final verdict. Only then can the clause reply to the children.

Run the [comparison](relay.sh) from the repository root with Go’s race detector available.

```sh
sh examples/lobby/relay.sh
```

The script exports the [direct table](table/role.koto) and the relay as portable images. Both have 16 instructions. Each [image proof](../../realization/endpoint-ir.md#instruction-count) shows that a smaller finite table would change an offer or return value for some sequence of replies. The script checks relocation in both directions, compiles both images with the same Go host and compares the generated files byte for byte.

The live run uses the relay image. After a lost acknowledgment, a successor takes over the same machine. The host keeps the committed vote, so the successor continues with the second receive. Each lineup runs in 32 rooms with 192 handoffs. The first lineup has one away player. In the second, everyone is ready. The script replays both call histories against their linked endpoints. The equality of the generated files applies to this pair of programs and this binding.

### Handling each ballot

The referee asks a local question after each receive. Should this vote count? A shallow handler counts the first vote and resumes. The second question reaches the enclosing deep handler. When it counts the second vote too, a yes followed by a no yields a no. Changing only the enclosing policy to treat the second vote as advisory yields a yes for those same ballots. Both referees have the same session type. Lean checks the value each would send. [Referee source](referee/handler.lean)

The code following each question stays open until the handler acts. An outer frame releases the ballot after both verdict sends and the close. The extractor checks the saved frames' source obligations and derives the endpoint from the composed stack. Lean proves that counting both votes emits exactly the endpoint of one deep policy followed directly by release. From the repository root, emit the referee that counts both votes and replay its graph against the direct endpoint source embedded in the image. The multiplayer acceptance run compiles this image and installs it in the portable lobby alongside the other three roles.

```sh
lake build Proof.Audit
lake env lean --run examples/lobby/referee/handler.lean /tmp/koto-referee.kir
GOWORK=off go run ./cmd/koto check -json /tmp/koto-referee.kir
```

The two ballots also determine a peer for that conversation. For a yes and a no, the peer sends those votes, receives two negative verdicts and closes. Lean derives its endpoint from the referee’s protocol and requested word. The ordinary image checker reads its embedded source and graph.

Lean recovers the cut after the two ballots from the five session actions alone. At that cut, counting both votes and counting only the first vote leave the same two sends and close outstanding. The two policies return different decisions for a split vote, so a component that announces the decision can distinguish them. [Substitution criterion](../../correspondence.md#when-may-another-component-continue-on-the-session)

```sh
lake env lean --run examples/lobby/referee/handler.lean --peer true false /tmp/koto-ballots.kir
GOWORK=off go run ./cmd/koto check -json /tmp/koto-ballots.kir
```

The `-lobby=sess` acceptance run compiles this peer, connects it to the compiled referee over a bounded session queue and checks all four payloads in both directions. The referee releases its ballot at the end of its program. The test owns and releases the peer’s host buffer after it closes. [Peer experiment](witness_test.go) · [Finite peer synthesis](../../Proof/SessionPeer.lean)

The [repeated-round example](rounds.lean) studies a separate ballot protocol. After reading each vote the local role can request another or close. It proves when one implementation can replace another at the start of a round, even when a single recording admits two component boundaries. Run `lake env lean -DwarningAsError=true examples/lobby/rounds.lean` from the Koto root after `lake build`.

### Waiting for a receipt

Suppose a table reads a positive vote and then has to wait before it can write the receipt. That poll reports one payload byte and `wouldBlock`. Its successor still owes the receipt for **that vote**. It writes the receipt and returns `true`, even if the next player has already voted `false`. A sender waiting for the receipt likewise picks up at the receipt read. Each poll counts only the ballot bytes it moved. The port records a frame when the instruction commits.

To exercise both sides, run the following after generating the link result above. The demonstration uses loopback TCP. Its stream returns `wouldBlock` with each successful byte read and `errMore` with each successful byte write. Every table moves to its successor after reading its first ballot, before acknowledging it. Each room checks that its 28 committed messages took exactly 28 ballot writes and 28 receipt writes.

```sh
GOWORK=off go -C examples/lobby run -race -mod=vendor . -transport receipt-cuts -network inferred.json -expect /tmp/koto-lobby-split.json -rooms 32
```

The stream survives the handoff and each port has one poller. For a fixed send instruction, the successor can be waiting to write the ballot, waiting to read the receipt, or ready to report success. A receiver in either of the last two states also needs the ballot's value. That gives three distinguishable cases for a sender and five for a Boolean receiver. The proof derives the count by asking what each can return when both transfers are blocked or only the receipt can move. [Poll model and proof](receipts.lean) · [Byte-stream host](wire/port.go)

### Checking a recorded room

`-expect` compares messages and results while the room runs. For an independent check, use `-record-calls` to save the requests and replies from each participant. Start with 32 rooms on in-memory pipes. From the Koto root, check the recording against the [fully wired room](split.json) and save the Lean certificate.

```sh
work=$(mktemp -d)
GOWORK=off go -C examples/lobby run -race -mod=vendor . -transport pipe \
  -network split.json -rooms 32 -record-calls "$work/pipe.json"
GOWORK=off go run ./cmd/koto link -calls "$work/pipe.json" -emit-lean \
  examples/lobby/split.json > "$work/room.lean"
lake build
lake env lean --run "$work/room.lean" "$work/pipe.json"
```

The last command prints `verified host calls for 32 rooms`. Each room has 86 logical calls. The 28 messages each require a send and a receive, and all 15 participants close their sessions and release their ballot buffers. Lean checks these calls and each participant’s return value.

Now run the same room over loopback TCP. Each table hands off after reading its first ballot and before sending the receipt. The new worker can take more polls to finish the same logical call. Use the saved certificate to check this second recording.

```sh
GOWORK=off go -C examples/lobby run -race -mod=vendor . -transport receipt-cuts \
  -network split.json -rooms 32 -record-calls "$work/receipts.json"
lake env lean --run "$work/room.lean" "$work/receipts.json"
```

Each room uses one atomic counter to order poll entries and exits across workers. Replay checks that every send and its matching receive could have taken effect at a common point in that order. This relies on the host recording calls faithfully. Measuring duration or comparing events across machines would require additional timing evidence. [History format and assumptions](../../realization/linking.md#checking-observed-calls)

If a new worker retries a receive from the wrong table, replay identifies the poll that changed the request. If the recording ends during handoff, replay names the pending request and its original entry mark. [Locate a failed retry](../../realization/linking.md#locating-a-failed-retry)

### Bounded session transport

Run the same vote over bounded `sess` queues. The command uses Go 1.27 or newer. The [Atomix compiler](https://github.com/hayabusa-cloud/go/releases) is optional. The `-lose-reply` flag drops a worker’s poll acknowledgment after the table has received its first ballot.

The [port](wire/port.go) counts payload bytes separately from the decision to advance. A stream can report one byte and `iox.ErrMore` together. The bounded session adapter requires one terminal completion per operation. If a provider leaves a multishot tail, the port reports the byte count and `ErrLiveTail`, keeps the session at the same instruction and leaves the provider responsible for draining the tail. The [boundary test](wire/port_test.go) covers both directions, including a result that also carries `iox.ErrWouldBlock`.

```bash
GOWORK=off go run ./cmd/koto link examples/lobby/inferred.json > /tmp/koto-lobby-split.json
GOWORK=off go -C examples/lobby run -mod=vendor -tags koto_sess . -transport sess -network inferred.json -expect /tmp/koto-lobby-split.json -rooms 32 -lose-reply
```

Expect the [same totals](#run) as with the in-memory pipes, including 896 messages and 192 handoffs. A lost poll acknowledgment leaves the vote unchanged.

Each edge connects two endpoints created by `sess.New`. The [session adapter](session.go) uses a generic Go method to associate each `kont.Op[O, A]` with its reply type `A`. `takt.Step` exposes the pending operation and `sess.Advance` tries it on the queue.

If the queue is full on a send or empty on a receive, `sess.Advance` reports `iox.ErrWouldBlock`. The worker keeps the returned suspension and waits on a condition variable shared by both peers. A successful operation signals the waiting peer. Closing the pair wakes both sides.

The queue can accept a byte before the peer reads it. The [wire port](wire/port.go) records the sender’s ballot only after the peer replies with a receipt. The generated roles use the same host methods with pipes, TCP and bounded queues. [Derivation for a blocked send](../nonblocking-session-runtime-bridge.md)

## Check a revision against its peers

Run the following from the repository root.

```sh
sh examples/lobby/schedules.sh
```

The script links the unanimous and split rooms and compiles the same revised referee for both. In each room, the referee has received a positive vote from the left table and is waiting for the right table. Lean accepts the change for every schedule in the unanimous room and proves it would change the behavior of the split room. The script prints the directory containing the reference histories, candidate image, and replayable proofs.

The native check installs each referee from entry in a temporary copy. It runs 32 simultaneous rooms with table handoffs for each accepted outcome. Installing the revision in a split room gives the players a positive decision despite the away player's vote. [Referee proof](testdata/revision/schedules.lean) · [Schedule semantics](../../realization/linking.md#which-other-schedules-can-run)

## Revise the referee during a round

The original referee requires both tables to vote `true`. The revision lets the left table decide. It still receives the right vote, then discards its value. After the first vote, the driver looks up the destination in the certified resume table.

| Left vote | Can the referee switch? | What the right vote can change |
| --- | --- | --- |
| `false` | Yes | Both versions must receive the right vote, send `false` twice, close, release the ballot and return `false`. |
| `true` | No | A `false` vote on the right would stop the original referee from starting the game. The revision would start it. |

[Revised image](testdata/revision/referee.kir) · [Checked case split](../execution/referee-cut.lean) · [How relocation is checked](../../realization/endpoint-ir.md#resume-in-another-layout)

```sh
sh examples/lobby/revision.sh tcp
```

The script compiles two referee machines in a temporary directory. It checks the move through a [third policy](testdata/revision/postpone.koto) that always postpones the game. A left **no** makes all three policies agree on the remaining work. Koto [composes the two moves](../../realization/endpoint-ir.md#moving-through-several-revisions) into one table. The intermediate policy runs only in the separate queued example below.

In 32 rooms with a left-side player away, the referee moves while the right vote is outstanding. After sending both decisions it returns to the original code to close the session and release the ballot. In 32 rooms with a right-side player away, the first lookup refuses the move. Both runs check every message and participant return against the original linked room. The [driver](testdata/revision/role.go) keeps the same `wire.Port` and uses its `tempo` history to choose when to consult each table.

Use `pipe` for in-memory streams or `sess` for bounded session queues. From the `lobby` subdirectory of the printed path, repeat the deployment checks in place. They compare each certified table with the bytes selected by the Go build, including any Go overlay.

```sh
koto relocate -check -host-report referee/role_koto.go.json -via testdata/revision/postpone.koto -o referee/resume.json referee/original.kir referee/revised.kir
koto relocate -check -host-report referee/role_koto.go.json -o referee/back.json referee/revised.kir referee/original.kir
```

The `sess` run also checks when the referee can switch **before reading either vote**. A published left **no** forces both policies to reject. A published right **yes** makes both follow the left vote, even while that vote is unknown. Every other partial report permits left **yes**, right **no**, when the policies send opposite verdicts. The checker reads both compiled images and writes the selected table report or distinguishing votes for all nine cases to `lobby/queued.json` in the printed directory. The original referee first suspends on an empty bounded queue. On a permitted change, only the selected table publishes its vote before the new machine resumes the same receive. The run exercises both values of the undisclosed vote, both verdict deliveries, close and release. [Checked decisions](testdata/revision/queued.lean) · [Native replay](testdata/revision/queued_test.go)

To check a particular installation, run the following from the Koto root. The request discloses one vote from `table1`. In the split room that vote is **yes**. The counterexample is a **yes** from `table1` followed by a **no** from `table2`. When a left-side player is away, the same request discloses **no** and returns the address where the new referee may resume. The `sess` run checks both installation decisions against the actual images and polls the selected machine with each possible outstanding vote. It also runs all fifteen compiled roles on four-slot session data queues where a send commits on enqueue. The reporting table publishes its ballot at its third commitment. The referee installs the selected machine while the other table is still at entry. The run checks every frame and return against the original room. The earlier receipt scenarios acknowledge a ballot after its peer reads it. [Change request](testdata/revision/change.json) · [Certificate and file replay](../../realization/linking.md#replacing-a-role-when-some-inputs-are-already-queued)

```sh
koto link -timeout 30m -replace examples/lobby/testdata/revision/change.json examples/lobby/split.json
```

Player 1 can also change its return to a fixed **no** after voting in the split room. Table 3 sends the verdict to player 1 before it sends to player 2. The linker derives two witnesses for the queued verdict. Table 3 can report its fifth commitment, or player 2 can report its second. The `sess` run holds player 1 after its vote, listens only to player 2's count, and installs the checked Go continuation. Every player still receives the verdict and releases its ballot. [Player source](testdata/revision/declined.koto) · [Installation request](testdata/revision/player-change.json) · [Committed positions](testdata/revision/player-cut.json)

```sh
koto link -timeout 30m -replace examples/lobby/testdata/revision/player-change.json examples/lobby/split.json
```

### When either table can authorize the change

Suppose a revised referee always postpones the round. It still reads both votes, sends both verdicts and releases its ballot. A single **no** makes this change safe. The [request](testdata/revision/guard.json) leaves the choice of evidence to the linker. The [entry cut](testdata/revision/entry.json) starts every role at zero. Two yes votes are still possible, so the snapshot refuses an immediate change. The installer retains `on_pass_pc` until a progress report satisfies the guard.

In the split room, only table 2 votes **no**. Run this from the repository root to see why its third commitment suffices.

```sh
koto link -timeout 30m -replace examples/lobby/testdata/revision/guard.json examples/lobby/split.json
```

The `sess` run also puts one absent player on each side. Either table's third commitment then suffices. The test holds the other table at entry, installs the [new referee](testdata/revision/postpone.koto) without calling the linker again and checks all 28 messages and 15 results. It repeats with the tables reversed. Both tables must publish if the installer needs an immediate answer at every cut. In the player example, table 3 alone meets that stronger requirement even though player 2's later report also works. [Reading the derived guard](../../realization/role-guards.md)

### Which tables does the installer need to ask?

In [a room with twelve players](pairs.json), six tables each collect two ballots. Tables 1 and 2 form a pair, as do 3 and 4, and 5 and 6. The [referee](referee/pairs.koto) starts the round if both tables in **any one pair** vote yes.

```koto
let pass = (a && b) || (c && d) || (e && f);
```

The [replacement](referee/approved.koto) always says yes. It still reads all six votes, sends the verdict to every table and releases its ballot. A table can report its third commitment once it has queued its vote. All players in this room are ready. Until a vote is known, the referee must still handle either answer.

The manifest names each table's two players and the referee's table order. The players have no peer lists. Each table leaves its two referee bindings open. Koto [infers all 36 missing peers](../../realization/linking.md#input-and-result) and checks that every compatible matching gives the same answers.

Run the example from the repository root with the session runtime.

```sh
sh examples/lobby/pairs.sh
```

The [change request](referee/change.json) names the referee, its replacement and a cut through the room. Koto derives a [six-test program](../../realization/role-branches.md) from the game rule. If table 1 has yet to send, the installer can skip table 2. If both have sent, the installer can skip tables 3 through 6. Those skipped **reports** save work during installation. The referee still receives every **vote** in order.

The [test](testdata/pairs_test.go) runs all 729 combinations of three states per table. A table can still be waiting, have a vote in the queue, or have both queued its vote and reported the send. If an answer is late the installer can take the negative branch and try the next pair.

The test compares the report reads with the direct test, then resumes the same streams with the selected machine. In 217 rooms it switches referees. In the other 512 the original finishes the round. The test checks 26,244 messages and 13,851 returns against the original linked room, including each endpoint's order of sends and receives. These are in-process sessions with a single owner at the decision point.

### What can the regions forget?

In the [regional room](regions.json), four tables have voted and the referee has yet to read a single message. Each table speaks for two players. The referee starts the game when all four tables are ready.

A host wants to keep two revisions available. One [postpones the game](testdata/views/delay.koto). The other [starts it when both regions have a ready table](testdata/views/open.koto). The host may install a revision only if it preserves the current round. All four send counts are identical across these rooms.

Run the experiment from the repository root with Go 1.27+ and the pinned Lean toolchain installed.

```sh
sh examples/lobby/views.sh
```

The [script](views.sh) compiles the two player programs, the table, the [original referee](testdata/views/full.koto), both revisions and the referees for [three tables](#why-read-table-four-before-table-three), [five tables](testdata/views/five.koto) and [six tables](testdata/views/six.koto). The [player and table programs](testdata/views/Producers.lean) determine which votes are possible. Lean checks one order for the first 20 turns and shows that every legal order reaching the same local counts gives the same votes for a given roster. It then [compares the three referees](testdata/views/reports.lean) under those votes and produces two local tables and a decision table. A refusal means the referee's first reply would change.

Each region sends one byte over a separate session. Its table maps the two votes to one of three values. The installer learns how many tables in each region are ready. If only one is ready, its identity stays local.

The [session test](testdata/views/regions_test.go) plays all 256 player patterns with both requests. It uses the all-ready link result for the routes, chooses ready or away machines for the players, then checks the messages independently. It installs 255 postponements and 208 changes to the opening rule. The original referee handles the remaining 49 rounds. In every case the referee consumes the four queued votes and returns the original result to all players. [Why three values are necessary](../../realization/retained-reports.md)

### When can the host skip both reports?

Give the last table one invitation for two players. Either can join, so looking at the players separately tells the host little. The invitation rule tells it everything it needs for postponement. That table cannot vote yes, and the original referee already has to wait.

The four possible pairs at this table give 15 nonempty sets of permitted pairs. The other tables remain unrestricted. In seven sets the host can always postpone. Each of the other eight admits both a unanimous round and a round with a missing player. The installer needs more information in those cases.

The same script plays all 768 admitted rounds across the seven sets. The installer reads one precomputed bit for the policy and sends no regional reports. The game still delivers all 24 messages per round. The host must enforce the promised rule for this round. Silence from a player cannot establish it.

The [queue proof](../../realization/retained-reports.md#which-queue-changes-depend-on-the-votes) also shows why the original referee can share one resizing policy across all rosters, even though its decision changes.

### Who can stay silent?

Three tables are full. The fourth has sent no report to the installer. Can the host switch to a referee that always postpones?

If nobody used the last invitation, postponing is safe. If two players joined and their report is late, postponing would cancel a game that should start. Waiting longer cannot distinguish these cases. The fourth table still participates in the game in both rooms. Only its separate report to the installer is optional.

Suppose table three handles registration for its neighbor. It knows whether the invitation was used. It can include that fact in its own report without sending another message. When a single player can also join, the host may still need the fourth vote.

The [compiler](testdata/views/Invitations.lean) chooses the smallest report table three can send before the host picks either revision. The west still reports how many of its two tables are full.

| Allowed choices at table four | Policies | Report from table three | Symbols |
|---|---:|---|---:|
| Exclude the empty pair or the full pair | 11 | Its own vote | 2 |
| Allow only the empty and full pairs | 1 | Number of full tables in the east | 3 |
| Allow empty, full and at least one single player | 3 | Its vote and whether anyone joined | 4 |

For each request and pair of reports, the installer reads two answers, one for each possible fourth vote. If they agree, it acts immediately. If they differ, someone used the invitation and the installer needs the vote. A late reply can delay play for an unbounded time.

The [session test](testdata/views/invitations_test.go) in `views.sh` plays 4,096 rooms across both requests and all 15 policies. It asks for 322 fourth votes. [What does registration cost?](../../realization/retained-reports.md#when-is-silence-enough)

### Why read table four before table three?

Suppose an unused invitation removes the fourth table and both of its players. The six remaining players should get exactly the same replies as if the two missing players had voted no. The host knows which seats were taken when it wires the room. A spectator at the referee sees only committed votes. Can it tell when the game will start without asking the host for the roster?

Look at two rounds where every present player is ready. Each digit names the table whose vote the referee reads.

| Referee reads | Six players | Eight players |
|---|---|---|
| In table order | `123` | `1234` |
| Fourth before third when occupied | `123` | `1243` |

In the first row, the spectator can wait forever after `123`. The fourth vote could still arrive. In the second row, reading table three settles the question. Table four may even **send** after table three. The referee determines which vote it reads next.

The [generated plan](testdata/views/Attendance.lean) leaves both the first two reads and the reply order alone. It needs one bit of waiting state. Start at zero. Flip it on each yes before table three. A no rules out starting immediately. On a yes from table three, start exactly when the bit is set. Both successful and unsuccessful rounds can end with the same yes from table three.

`views.sh` links both layouts, including the [short referee](testdata/views/short.koto). The [session test](testdata/views/attendance_test.go) plays each of the 256 rosters against the original room and compares every retained table and player. In 64 rooms both seats at table four are empty. Each such room saves six game messages. A single occupied seat keeps the table in play. Its vote is no.

The observer reads the existing game traffic. The host still needs the roster to install the right ports before the round. The earlier installer must decide **before** those receives, so it cannot use this shortcut. [How order determines memory](../../realization/retained-reports.md#order-and-participation)

### What does one extra ordering rule cost?

Give twelve players six tables. Tables one through four always play. Five and six each disappear if both of their players are away. A single ready player at either table keeps its vote in the round, but that vote is no. The game starts only when all twelve are ready.

Keep tables one through four in order and read five before six. The spectator has one bit of waiting state and can distinguish three symbols per committed vote. The port selects a symbol from the table number and the vote. The spectator sees just the symbol.

| Additional rule | Scheduled reads | Waiting states | Symbols |
|---|---|---:|---:|
| None | `516234` | 2 | 3 |
| Read three before six | `125364` | 2 | 4 |
| Read three before six | `125364` | 3 | 3 |

For the first row, start with the bit clear. A no rules out starting immediately. A yes from table one or two checks that the bit is set, then clears it. If it was clear, an invitation went unused. A yes from any other table sets a clear bit or starts the game if the bit was already set. Only the final pair of votes, from three and four, can start the game.

Try removing table six. The referee now reads `51234`. Even if all five votes are yes, table two finds the bit clear. The spectator has its answer. The referee still finishes the round and replies to every table that played.

With the extra rule, at most one required vote can follow table six. The [order proof](../../realization/retained-reports.md#two-waiting-states-and-three-symbols) shows why no permitted order fits the first row's budget. The [planner](testdata/views/Precedence.lean) identifies the failing table. The [example](testdata/views/SixTables.lean) gives both alternatives and emits the labels, transitions and link manifests.

### Can the referee change order during a round?

Suppose the referee must now read table three before table six. Keep the opening `51` and change `516234` to `512364`. The owner can switch before any read, after slot five or after slot one. If five is absent, passing its slot consumes no vote. The referee keeps its program, replies and unread messages. Only the order of future receives changes.

The spectator has a harder problem. After two yes votes from five and one, its bit is back where it started. Compare two rounds.

| Switch point | Tables present | Remaining yes votes | Start game? |
|---|---|---|---|
| Before any read | One through four | `1234` | No |
| After five and one | All six | `2364` | Yes |

The three-state counter sees three ordinary yes votes and a final yes in both rounds. Even if the compiler can redesign all three symbols, the target needs **four waiting states** when the switch point is hidden.

[The compiler](testdata/views/LiveOrder.lean) derives a way to save one state. The owner answers a single question at the switch. **Has the referee already read table one?** That bit selects the row that translates the old state.

| Waiting states before → after | Symbols after | Signal at the switch |
|---|---:|---|
| 2 → 3 | 3 | One bit |
| 2 → 4 | 3 | None |
| 2 → 2 | 4 | None |
| 3 → 3 | 3 | None |

The last option counts votes from the start. Fixing the switch point in advance also removes the need for a signal. [How the transfer works](../../realization/retained-reports.md#changing-the-order-during-play)

### Can two safe changes fail in sequence?

Switch from the bit to the four-state counter, then immediately to the three-state counter. Each change can work on its own without a signal. In sequence, the first change can leave the four-state counter at zero after two yes votes. If it had counted those votes itself, it would be at two. The next change has to handle both ways of reaching the counter.

The owner can signal on **either** change. Signaling early puts the four-state counter at two. Signaling late lets the three-state counter recover the distinction. The compiler picks the cheaper place to ask whether the referee has read table one.

Even there, the question matters **only in state zero**. For example, on the first change, zero can mean either that voting has yet to begin or that both opening votes were yes. Every other state already tells the installer enough. A single extra table entry stores the alternative answer.

Run `sh examples/lobby/views.sh` from the repository root. The [session test](testdata/views/order_test.go) plays all 4,096 lineups in the original room, both fixed orders and each single change. For [repeated changes](testdata/views/repeated_test.go) it tries both signal placements and all three starting observers. It changes observers eight times at each of the three boundaries and finishes the round. Eight additional rooms stop switching as soon as the distinction matters. This catches an incorrect transfer that a later change could hide. Every remaining player and table must see the original messages and result.

[Which switches need a signal?](../../realization/retained-reports.md#repeated-changes)

### Replanning a round

What if the host saves the rosters before deciding which tables may change? Keep table 4 at home. The host may later select any two of the first three tables and replace them with tables from other rosters. A postponement still has to preserve the original referee's decision.

The same script checks 12,288 plans. These cover every triple of source rosters at the table level and every choice of which table to pin. It plays 768 new rounds, covering all 256 player patterns for each choice. Three rounds must keep the original referee.

A [15-value report](testdata/views/Menus.lean) suffices. If all three movable tables are missing a player, the host can forget the last table's vote. At least one incomplete table will remain. Allow one more replacement and the answer might depend on the forgotten vote.

The [replanning test](testdata/views/replan_test.go) replaces all three tables before play. It runs each of the 256 player patterns twice. In both runs, all four votes are queued and only the referee can change.

In 252 patterns, at least one of the first three tables is incomplete. The host can safely install the delay referee without asking anyone. In the other four, the answer depends on table 4.

- With a separate reporting channel, the host asks table 4 for its committed vote. Three replies allow a delay. One starts the game.
- Without that channel, the host keeps the original referee in all four cases. It reads the queued votes and reaches the same decisions.

The Go planner uses a one-byte `tempo` residual. The low three bits identify incomplete movable tables. The next two encode table 4's status as ready, incomplete or unknown. The test compares all 15 initial reports, 1,728 updates and 24 decisions with [Lean's evaluator](testdata/views/Replan.lean). [Why 24 states are necessary](../../realization/exchanges.md)

### Changing the referee and queue sizes together

Return to the split room. At the [voting cut](testdata/revision/cut.json) the referee has yet to move and both ballots are in flight. Table 2's report now passes the guard prepared at entry. The original room reserves four slots on each of 28 routes. Twelve routes are finished. Two still hold ballots and fourteen will carry the verdict.

The `sess` run asks for [branches](testdata/revision/branches.json). The [joint proof](testdata/revision/placement.lean) follows the positive edge on table 2's third commitment and applies the independently derived capacity bounds. It proves that **16 slots** suffice for the revised room and that every allocation preserving all remaining behavior needs at least that many. The count measures logical queue capacity. The native session transports keep their original buffers.

## Sharing a queue guard across versions

A player sends two answers through a one-slot queue. The moderator receives them in order. Each role also owns a scratch buffer. A new version moves a release without changing either answer. Can the host still use the same rule to decide when to add a slot?

Run the [replay](resize.sh) from the repository root with Go 1.27+, race detector support and the pinned Lean toolchain.

```sh
sh examples/lobby/resize.sh
```

First, sample both counts together. Each send, receive, release or close counts as one step for the role that performs it. Adding a slot would change the remaining behavior if it could let a blocked sender proceed.

| Version | Player releases | Moderator releases | Reachable reports |
| --- | --- | --- | ---: |
| A | Before sending | Between receives | 13 |
| B | After both sends | Before receiving | 14 |
| C | After both sends | Between receives | 16 |

At `(2, 0)`, the player in A has released the buffer and sent once. The second send is blocked. In B the player cannot take a second step until the moderator receives the first answer. Only A can produce this report. A and B agree on **all nine** reports they can both produce.

The [checked guard](testdata/resize/guards.lean) asks whether the player has taken at least two steps. If so, the moderator needs one step. Otherwise the moderator needs two. Neither count alone suffices. The script generates this test in Go and [replays every legal prefix](testdata/resize/resize_test.go) with fresh endpoint machines.

At a joint sample, C can share a rule with A. It cannot share one with B. At `(1, 1)` the moderator in C has taken the first answer. The moderator in B has only released a buffer, so the queue is still full. [How Koto finds the conflict](../../realization/retained-reports.md#when-both-rooms-can-produce-the-report)

### Can the host skip the player report?

Suppose play continues while the host gathers the two counts. Try A and C. In both versions, the moderator's first step takes the first answer out of the queue. The player has only one answer left to send. From then on, a second slot cannot help.

What if the moderator reports zero and the player reports two? The order of the samples matters, even if the messages arrive together.

- **Moderator first.** Both versions can report `(2, 0)`. In A the second send can still be blocked. In C the player has sent twice. The moderator must have taken the first answer after reporting zero. Only C can safely grow. Even the two counts together are ambiguous.
- **Player first.** In C the moderator has already taken an answer by the time the player reaches two. A later zero rules out C. A can still report `(2, 0)`, so the host must refuse.

The [planner](testdata/resize/Collect.lean) checks all four choices of who reports under each order and under independent sampling. It asks which choices preserve **every** answer the full report would give. For the player-first order, the moderator alone suffices for **every width**. The player read disappears entirely. The moderator can send one of three values before the host chooses a width.

| Moderator steps | Report | Permitted widths |
| --- | --- | --- |
| 0 | Waiting | Keep one slot |
| 1 or 2 | First answer received | Keep one slot or grow |
| 3 or 4 | Both answers received | Any width, including zero |

Step two releases a buffer. Step three takes the last answer, so the slot stays empty for the rest of the ballot. The replay generates a Go encoder and a decision method. For example, after step two the same report answers both requests.

```go
message := resize.ModeratorReport(2)
message.Allows(2) // true, add a slot
message.Allows(0) // false, the last answer still needs a slot
```

All three values occur in A alone. Merging any two loses an answer about growth or retirement. The host needs no version tag for A and C. It still needs a truthful report for this ballot. A delayed report can postpone approval, just as it could with both counts.

A and B still need a joint sample or more information to share the original rule. [How the planner checks an omission](../../realization/retained-reports.md#collecting-counts-during-play)

## Moving a queue slot

Eight desks each send five ballots clockwise, then read five from their predecessor. The fifth ballot breaks the tie and determines that desk's return value. Two desks send a different deciding vote, so sending a ballot to the wrong neighbor can change the result. With four slots on every edge, all eight senders fill their queues and wait. None can reach its first read. One extra slot on any edge lets its sender start reading and frees the next sender. [Room](testdata/ballots/ring.json) · [One desk's source](testdata/ballots/home/role.koto)

From the repository root, use Go 1.27+ and the pinned Lean toolchain to run the example.

```sh
sh examples/lobby/ballots.sh
```

With `koto link -placements`, Lean checks the result for arbitrary queue sizes. Every route needs at least one slot, and one route must hold five ballots so that its sender can reach the first read. Any desk can be that sender. All eight minimal allocations use twelve slots. Once every desk has sent five ballots and read four, each route holds one deciding vote. At that point eight slots are necessary and sufficient to preserve every remaining turn and final result. [Starting allocations](testdata/ballots/cost.lean) · [Live resize](testdata/ballots/placement.lean)

The script compiles both policies and runs the rooms under the Go race detector. The first 32 rooms start with the twelve slots chosen by the linker. Another 32 rooms start with four slots per route and a fifth slot on one route. Each hands the machines and queues to another worker while that fifth ballot is in flight. The worker refuses an early slot move. When only the eight deciding votes remain, it installs a twelve-slot placement and then shrinks the last five-slot queue to one. Every send, receive, return value and resource release is checked against the room's contract. The counts measure message slots on the directed routes. [Queue adapter](testdata/ballots/mailbox.go) · [Driver](testdata/ballots/main.go)

The script also derives the bounds for two running rooms directly from their local turn counts. With four slots per route and four sends at each desk, no desk can advance. Giving one sender a fifth slot lets it publish a fifth vote. With five slots per route, after five sends and four receives per desk, each queue holds just its last vote. Each receiver can read that vote and finish, whatever capacity its route has above zero.

The driver runs 32 rooms at each cut. At the first cut it tries the extra slot and observes the newly enabled send, rotating the chosen sender. At the second it checks the installed roles and the eight outstanding votes, hands the room to another worker, and transfers those votes into the eight one-slot queues selected by the report. Each desk must still return the vote cast by its predecessor. [Four-send cut](testdata/ballots/blocked.json) · [Published cut](testdata/ballots/published.json) · [Host check](testdata/ballots/resize.go)

The same ring can shrink from forty slots to eight using reports collected at different times. The linker derives the threshold from the eight local programs. Each desk must have sent five ballots and received at least four. A report of eight committed turns from even one desk leaves open a run in which its incoming queue still holds two votes.

In 32 further rooms, desks send reports and then continue playing. By the time the successor receives the reports, anywhere from zero to eight deciding ballots can still be in transit. It transfers those ballots, checks every player's result, and accounts for each buffer release. [Proposed layout](testdata/ballots/resize.json) · [Report collection and handoff](testdata/ballots/resize.go)

With the monitor in the same report, the worker can shrink one desk's incoming queue as soon as that desk reports its fourth read. In the 32-room run it moved 224 of 256 lanes before every desk had reached that point. At the instant of each move, the deciding vote was still due on 112 lanes, in the old queue on 59, and already received on 85.

Once per room, the worker waits after emptying the old lane and before publishing its replacement. Another desk sends its deciding ballot on a different lane during that interval. Sixteen of those transfers hold a vote that must reach its receiver after publication. Every desk checks its received ballots and final result against the linked program. [Driver](testdata/ballots/monitor.go) · [Which turns can run during a transfer](testdata/ballots/transfer.lean)

### What each desk reports

A desk sends five votes before it starts reading. To install a single slot on its incoming lane, the worker needs one notice from that desk, after its fourth read. If the worker wants to choose any width, each of the five reads can change its answer. The desk can report how many votes it has read, from zero through five. Closing or releasing the ballot adds no further report. [Desk reports](testdata/ballots/reports.go) · [Ballot proof](testdata/ballots/reports/BallotSizes.lean)

Both alphabets are minimal for a worker that must answer exactly from independent desk reports, even when a report arrives late. The worker can keep the highest symbol it has received from each desk. The desk itself can use the commitment count its port already tracks. At zero commitments and at eight, it has the same one-slot report. One more commitment at eight requires a notice. One more at zero leaves it silent. A desk supplied only with commit events needs ten local states to produce the one-slot notice and eleven to report all widths. [Report encoding and local state](testdata/ballots/reports/Alphabet.lean)

Separate lanes can need reports from different desks. The worker can shrink one lane as soon as its receiver reports four reads. Shrinking all eight at once requires that notice from every receiver. The race run checks both cases and delivers duplicate and older symbols after the fourth read. [Lane decisions](testdata/ballots/reports/Lanes.lean) · [Whole layouts](testdata/ballots/reports/Layouts.lean)

## Reviewing a pending ballot

A table can receive the same vote under eight review policies. When a worker moves, its successor chooses which review to install. The outgoing worker transfers a pending ballot question and one byte of review settings. A set bit means that the successor must resume the callback for that review. In ordinary play it gets the original vote. In the matching review mode it also closes a separate review session.

Lean derives the eight decisions from open callback code. It also proves that any report supporting all configurations of `n` independent reviews must distinguish all `2^n` configurations. The bound counts review information. The ballot, its one-shot continuation and the worker's gate ticket are separate inputs. [Checked example](referee/pending.lean) · [Recorded decisions](testdata/ballot-review.json)

From the Koto root, the following commands check the example, run the 32-room handoff with the session transport and replay its actual role calls. The session transport uses the stack's Go toolchain.

```sh
lake build Proof.Audit
lake env lean examples/lobby/referee/pending.lean
GOWORK=off go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -v -run '^TestPendingBallotHandoff$' . -args -review-calls /tmp/ballot-review-calls.json
GOWORK=off go run ./cmd/koto link -calls /tmp/ballot-review-calls.json examples/lobby/inferred.json
```

### Withdrawing a ballot

A ballot can withdraw or ask for a review. One version of the callback also saves a review behind the withdrawal. The successor can use the same stopping policy for both versions. Lean checks this for every typed replacement stack. The native test runs both callbacks through the same driver. It discards the pending `kont.Throw` on withdrawal and supplies a Boolean reply to a review. Go exposes a raw resumption for a throw, so the native guarantee depends on that driver consuming the withdrawal. [Source comparison](referee/withdrawal.lean) · [Session test](withdrawal_test.go)

For a single scheduled path of seven reviews, a successor needs nine possible receipts. Zero means no withdrawal. Slots one through eight locate the first withdrawal before, between or after the reviews. With the review count on each side of a handoff known, the workers can combine their receipts in order. A pure `tempo` residual checks the calculation at every cut of 256 schedules. [Receipt and lower bound](referee/withdrawal.lean) · [Temporal residual](withdrawal_receipt_test.go)

```sh
lake env lean examples/lobby/referee/withdrawal.lean
GOWORK=off go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -v -run '^TestWithdrawnBallotHandoff$' .
```

### Editing an unplayed ballot branch

Suppose a room offers seven reviews. Both ballot branches used to finish normally. The editor changes the second branch so a player can withdraw after the last review. A player who took the first branch saw exactly the same requests. A new worker that wants to close a review session at that last gap must still learn about the edit.

Each possible first withdrawal gets one bit. The low bit records a path that finishes without withdrawing. A source that requires a close on any branch sends zero. The edit changes the receipt from `0x001` to `0x101`. With seven reviews the 512 possible reports fit in two bytes. Every report has a source, and merging any two would change the answer for some legal installation. This bound concerns ordinary discard. The live suspension and gate ticket have their own roles. [Typed observers and minimum](../../Proof/ScheduledHandlers.lean) · [Ballot source](referee/withdrawal.lean)

The old worker computes the receipt from its two local rules and sends it over a session. After taking the gate, the successor chooses a slot. It can discard the callback when the receipt is nonzero and the slot's bit is clear. Otherwise it resumes the vote. The test compares all nine choices for eight ballot menus with Lean's installed handlers. [Native handoff](menu_test.go) · [Checked menus](testdata/review-menus.json)

```sh
GOWORK=off go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -v -run '^TestScheduledBallotHandoff$' . -args -menu-calls /tmp/koto-menus.json
GOWORK=off go run ./cmd/koto link -calls /tmp/koto-menus.json examples/lobby/inferred.json
```

### Movement and score reviews

Six questions are common to every ballot. The last question asks for a movement ruling or a score ruling. In one edition the movement branch can withdraw immediately and the score branch can withdraw after the first question. A second edition swaps those permissions. Both offer the same routes and both allow withdrawals at the same two places. A worker that needs the first question answered on the movement route can tell the editions apart. Adding an immediate withdrawal to that movement branch in the second edition preserves every ordinary-discard decision. [Ballot and typed tests](referee/routes.lean)

The issuer records which prefixes can withdraw and how far each route can get. For this schema, 262,144 choices of source alternatives produce 5,632 distinct reports. Every pair of reports differs on a legal discard test. Thirteen bits suffice, so the issuer sends two bytes before it knows which test its successor will install. A separate one-use suspension carries the vote. The example exercises both final reply types and checks each decision against Lean. [Receipt encoding](route_receipt_test.go) · [Session handoff](routes_test.go)

```sh
lake env lean examples/lobby/referee/routes.lean
GOWORK=off go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -v -run '^TestRoute(ReceiptAlphabet|BallotHandoff)$' . -args -route-calls /tmp/koto-routes.json
GOWORK=off go run ./cmd/koto link -calls /tmp/koto-routes.json examples/lobby/inferred.json
```

### Leaving or timing out during review

Suppose a player can leave, time out, or answer a review. Two ballot descriptions agree whenever the log keeps only two of these three event kinds. A handler that answers the review and then checks whether the player leaves distinguishes them. Koto returns this handler when it compares the two descriptions. [Checked example](referee/mixed.lean)

Two authors can also contribute separate alternatives. The replacement wants to include the path `leave, timeout, review` in its description of when the saved vote may be discarded. Each author reports which of the three singleton paths it offers. Taking the bitwise union and checking for all three bits answers the edit question exactly. In the session example the worker tests the proposed description, uses the permitted discard decision, and resumes the original vote whenever that decision requires continuation. The two reports travel on separate bounded sessions. [Live handoff](mixed_test.go) · [Recorded cases](testdata/mixed-ballots.json)

```sh
lake env lean -DwarningAsError=true examples/lobby/referee/mixed.lean
GOWORK=off go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -v -run '^TestMixedBallotHandoff$' . -args -mixed-calls /tmp/koto-mixed-calls.json
GOWORK=off go run ./cmd/koto link -calls /tmp/koto-mixed-calls.json examples/lobby/inferred.json
```

## Recurring reviews

A disputed score starts a repeating review schedule. For example, one referee asks for camera, camera, score. A proposed replacement asks for camera three times. Neither schedule returns. A handler can still tell them apart by answering the first two camera requests and stopping on a score request. Only the first schedule reaches that handler's session close. [Review model](referee/cycle.lean)

Koto [derives the three positions](../pure.md#recurring-calls) from the [recursive referee](referee/reviews.kir). The lobby binds each position of the [generated Go block](referee/period/review.go) to camera or score. All eight schedules run the same block. Only the third reply starts another lap.

Consider camera, camera, score again. A score-first referee would disagree at entry. After two camera replies, its opening sequence of score, camera, camera matches everything the first referee still has to ask. The replay checks this handoff again one lap later. The worker rotates the three schedule bits once per reply, keeping the next request in the low bit. Two workers agree on every future review test exactly when these rotated values agree. Even if the receiver knows how many replies have arrived, it still needs eight possible reports to distinguish all schedules. The three bits describe the requests. The worker keeps the suspended computation separately.

A referee that only checks the first camera request makes the same decision for camera, camera, score and three cameras. A check through the third request can distinguish them. For a known positive period of `n` binary requests starting at its first slot, a check of the first `k` requests reads only the first `min(k, n)` bits. Supporting every later check requires all `n` bits.

A vote takes a reply. A withdrawal has an empty reply type. A handler can answer a vote and stop at the next withdrawal. The graph checker constructs that handler and reports the request where the two ballots differ.

A deep handler can also inspect saved work during discard. Suppose the old ballot saves “withdraw, vote, wait.” The new ballot saves “withdraw, vote, withdraw, wait.” The handler answers the vote and promises to close after resumption. The final withdrawal brings the close due on the new ballot. The old ballot still waits. Lean replays both cuts with the same installed handler. [Saved ballot examples](referee/cycle.lean)

Consider a different edit that asks for a second vote and then waits. A shallow referee can forward withdrawals, answer the first vote, and stop when the second vote arrives. The old ballot can be discarded after the first vote. On the edited ballot the referee still owes its close. The graph comparison returns this receiver, and the example runs it on both saved ballots. [Repeated-vote example](referee/cycle.lean)

Now let the old ballot withdraw after one vote or wait after two. An edit permits withdrawal after the second vote as well. The checker answers the first vote quietly, then installs a deep referee that owes a close when the second vote's resumption exits. It replays both old branches and the new withdrawal. The two graphs themselves determine which vote to test. [Branched ballot and receiver](referee/cycle.lean)

A separately authored ballot stage may withdraw or keep waiting. Allow it to return and its own vote count remains zero, but another author's voting stage can now run. The checker supplies a caller that asks one vote before the edit and one afterward. The new path reaches the second vote and returns with a close due. If the original stage can already withdraw after arbitrarily many votes, the same return edit preserves every discard decision for this review receiver. [Composing voting stages](referee/cycle.lean)

The example sends the three slots in one byte over a bounded session. The successor tests the pending ballot, either discards it or resumes it once, and records each request it actually sees. Lean replays the observations from the installed handlers. A separate check transfers the report after zero, one and five replies. At each point it runs every proposed three-request schedule against the live continuation. [Session example](cycle_test.go)

```sh
lake build Proof.Audit
GOWORK=off go run ./cmd/koto check -block period -fuel 4 -target examples/lobby/referee/period/review.go examples/lobby/referee/reviews.kir
GOWORK=off go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -run '^TestCyclicBallotHandoff$' . -args -cycle-evidence /tmp/review-observations.txt
lake env lean --run examples/lobby/referee/cycle.lean /tmp/review-observations.txt
```

### Resuming a growing review

Suppose each score requires one more camera view than the last. The referee asks for a score, then a view and a score, then two views and a score. After four replies the ballot holds the first view of round two. A replacement needs to ask for just one more view before scoring. Replaying the first view would change the ballot.

The [session test](growing_test.go) keeps the current value in the suspended ballot and sends the number of answered requests over a bounded session. The receiver recovers the round and the number of views left, resumes the ballot once and runs the [generated block](referee/round/review.go) twice. The first call finishes the round. The second runs the next round in full.

Across 32 rooms the test hands off at each count from 0 through 191. The first run uses the same two operations throughout. The second starts with [one shared inspection](referee/inspect.kir) that always returns its input. At the handoff the worker switches to [camera and score](referee/growing.kir). Every suspended value is now identical, yet the next two scores still separate the cuts.

Go checks the order and values against the original slot sequence. Lean independently reconstructs the prefix under the old bindings and the suffix under the new ones from the [source recurrence](referee/growing.lean). The four-byte count covers these runs. With distinct operations and no shared history, [no fixed number of bits suffices](../pure.md#changing-role-bindings) for every future handoff.

```sh
lake build Proof.Audit
GOWORK=off go run ./cmd/koto check -block round -target examples/lobby/referee/round/review.go examples/lobby/referee/growing.kir
GOWORK=off go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -run '^TestGrowingBallotHandoff$' . -args -growing-evidence /tmp/growing-observations.txt
lake env lean --run examples/lobby/referee/growing.lean /tmp/growing-observations.txt
```

### Choosing a referee at handoff

A [referee](referee/single.kir) asks for one camera view per score. A review goes through an inspection desk before returning to that referee or continuing with a [second referee](referee/double.kir) who needs two views. The desk makes the same call every time. It must still preserve enough information for either choice.

The [test](resume_test.go) parks the current value in a one-shot suspension and sends the reply count modulo six as a byte over a session. The desk answers once and sends the updated byte. The [compiled policy](referee/resume/retention.json) lets the second referee reduce it modulo three. The original referee keeps all six possibilities because it can send the review back through inspection.

The receiver installs six callbacks once and runs the [same Go block](referee/resume/review.go) three times. Only the test log retains the absolute cut. [Lean](referee/resume.lean) uses the source rounds to check the prefix, both messages, the retained phase, the inspection, the next 18 calls and the values before and after the move.

From the repository root, run both choices at every cut from 0 through 191.

```sh
lake build Proof.Audit
src=examples/lobby/referee
GOWORK=off go run ./cmd/koto specialize -check -growth -routes "$src/routes.json" -o "$src/resume/retention.json" "$src/single.kir"
GOWORK=off go run ./cmd/koto check -block resume -routes "$src/routes.json" -target "$src/resume/review.go" "$src/single.kir"
GOWORK=off go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -run '^TestResumeBallotHandoff$' . -args -resume-evidence /tmp/resume-observations.txt
lake env lean --run "$src/resume.lean" /tmp/resume-observations.txt
```

To compare the Go and WebAssembly callbacks on those same handoffs, run the [replay](referee/resume/replay.mjs) with the observation file above. Each installation uses only the rank sent by the desk and the selected destination. Each call receives the value returned by its predecessor.

```sh
GOWORK=off go run ./cmd/koto compile -block resume -routes "$src/routes.json" -o review.wasm "$src/single.kir"
GOWORK=off go run ./cmd/koto compile -block resume -routes "$src/routes.json" -bind review.wasm -o installation.json "$src/single.kir"
node "$src/resume/replay.mjs" review.wasm installation.json /tmp/resume-observations.txt
```

A creator now wants the option to reopen a review at the [one-view referee](referee/return.json) after final inspection. Compare the policies, bind the same module at the new entry and replay the change.

```sh
GOWORK=off go run ./cmd/koto specialize -check -growth -from-routes "$src/routes.json" -routes "$src/return.json" -o "$src/resume/transfer.json" "$src/single.kir"
GOWORK=off go run ./cmd/koto compile -block resume -routes "$src/return.json" -bind review.wasm -o return-installation.json "$src/single.kir"
node "$src/resume/replay.mjs" review.wasm installation.json /tmp/resume-observations.txt return-installation.json
```

The [transfer report](referee/resume/transfer.json) tells the two-view referee to keep the six possible ranks it received. The final inspector can then project them to two. In the replay, the inspector completes a block and reopens the review. The test checks the next six callbacks and the final value against the original reply count. [How to read the report](../pure.md#changing-the-policy-mid-review)

[Install the WebAssembly callbacks](../pure.md#can-the-installed-module-stay) · [Why six slots suffice](../../correspondence.md#successive-moves)

## Reproduce acceptance

```bash
GOWORK=off go run ./cmd/koto-validate -lobby -timeout 2h
```

Use `-lobby=sess` to exercise the bounded queues. The validator stages a fresh standalone copy, verifies all four generated targets, checks the three manifests in Lean, and exercises each outcome with and without live handoff. It then exports all four policies to portable IR, compiles and installs their graphs, and links and runs the mixed vote from those images with both handoff settings. [Portable IR](../../realization/endpoint-ir.md) · [Standalone acceptance](../../validation.md) · [Link semantics](../../realization/linking.md)
