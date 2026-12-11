# Multiplayer ready check

Eight players vote on whether to start a game. Six tables collect votes in pairs and pass them up to a referee. The decision then travels back down the same tree. All fifteen participants return the same Boolean after fourteen votes go up and fourteen replies come back. [Unanimous room](unanimous.json) · [One player away](split.json) · [Room with inferred peers](inferred.json)

Four endpoint programs make up the room. A ready player votes `true` and an away player votes `false`. Each table sends `left && right` upstream and waits for the final decision. The referee computes `let ready = left && right;` once, sends that value to both children, and returns it. Koto compiles each program to a Go machine. [Ready player](ready/role.koto) · [Away player](away/role.koto) · [Table](table/role.koto) · [Referee](referee/role.koto)

The default host runs the participants concurrently over one `net.Pipe` per edge and sends one byte per Boolean. Each participant owns a ballot buffer until its session closes. The host uses `tempo.Both` to track session progress and ballot lifetime, and `cove` to check both before exchanging a ballot or releasing the buffer. The application vendors its runtime packages and their licenses. [Host](wire/port.go) · [Module versions](go.mod)

## Run

With Go 1.27 or newer and the pinned Lean toolchain installed, run both commands from the Koto repository root.

```bash
GOWORK=off go run ./cmd/koto link examples/lobby/inferred.json > /tmp/koto-lobby-split.json
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect /tmp/koto-lobby-split.json -rooms 32
```

The first command predicts the room’s messages and results. The second runs 32 rooms, checks the peer, direction, and Boolean of every participant’s frames and compares each return value with that prediction. The run ends with `rooms=32 participants=480 messages=896 handoffs=192 all_ready=false`. Use `unanimous.json` in both commands to see everyone vote to start. With `-handoff=false`, the same messages and results must appear with zero handoffs.

The inferred manifest names children at the referee and tables. The six
tables omit their parent slots and the eight players omit their entire
routes. Those 28 supplied names determine all 56 peer slots. The explicit
`split.json` gives the same messages and returns. The host fills the routes
once at startup from the checked message history supplied with `-expect`.
Fully wired manifests can also run directly.

With `-expect`, startup matches each manifest source to its reference in the
report and selects the installed Go machine by the compiler's recorded source
SHA-256. A checked copy of a player program can therefore use a different
filename. A source revision requires a matching compiled machine. Each
omitted peer must have been inferred in the supplied report. A report can
also serve a manifest that pins more of those peers to the same names. Older
link reports carry the source digests needed for fully wired manifests using
the four original source names.

With handoff enabled, each table transfers its machine and port together to
a successor goroutine after the first incoming vote commits. The table moves its ballot to `pending` before the first vote. The successor
continues at the saved instruction and releases `pending` through the original
ballot slot when the session ends. This
exercises a live move between workers in one Go process. The proof models
exclusive custody and synchronous commitments. The race-tested Go driver
supplies the concrete handoff and the stream behavior.

With `-handoff=true -lose-reply`, the first table worker receives one ballot and loses its acknowledgment. A new worker obtains a grant from the surviving owner and retries the old ticket. The owner keeps the reached machine and wire port. It suppresses the retry before another byte can be read. The role finishes from the second receive, and every participant’s frames and result must match the linked prediction. This scenario uses an in-process mutex per moving table. [Grant and poll implementation](custody/gate.go) · [Checked retry model](../../realization/execution.md#worker-retries-at-a-surviving-custodian)

To exercise the kernel network stack, add `-transport tcp` to the application
command. It opens a loopback TCP connection for each edge. The receiver
validates the ballot and writes a one-byte receipt. The sender advances after
reading that receipt. A room exchanges 28 ballot bytes and 28 receipt bytes,
in addition to TCP/IP framing. A reported transport failure aborts the room. All workers
in this demonstration run in one process.

### Handling each ballot

The referee asks a local question after each receive. Should this vote count? A shallow handler counts the first vote and resumes. The second question reaches the enclosing deep handler. When it counts the second vote too, a yes followed by a no yields a no. Changing only the enclosing policy to treat the second vote as advisory yields a yes for those same ballots. Both referees have the same session type. Lean checks the value each would send. [Referee source](referee/handler.lean)

The code following each question stays open until the handler acts. An
outer frame releases the ballot after both verdict sends and the close.
The extractor checks the saved frames' source obligations and derives the
endpoint from the composed stack. Lean proves that counting both votes
emits exactly the endpoint of one deep policy followed directly by release.
From the repository root, emit the referee that counts both votes
and replay its graph against the direct endpoint source embedded in the image.
The multiplayer acceptance run compiles this image and installs it in the
portable lobby alongside the other three roles.

```sh
lake build Proof.Audit
lake env lean --run examples/lobby/referee/handler.lean /tmp/koto-referee.kir
GOWORK=off go run ./cmd/koto check -json /tmp/koto-referee.kir
```

The two ballots also determine a peer for that conversation. For a yes and
a no, the peer sends those votes, receives two negative verdicts and closes.
Lean derives its endpoint from the referee’s protocol and requested word.
The ordinary image checker reads its embedded source and graph.

Lean recovers the cut after the two ballots from the five session actions
alone. At that cut, counting both votes and counting only the first vote
leave the same two sends and close outstanding. The two policies return
different decisions for a split vote, so a component that announces the
decision can distinguish them. [Substitution criterion](../../correspondence.md#when-may-another-component-continue-on-the-session)

```sh
lake env lean --run examples/lobby/referee/handler.lean --peer true false /tmp/koto-ballots.kir
GOWORK=off go run ./cmd/koto check -json /tmp/koto-ballots.kir
```

The `-lobby=sess` acceptance run compiles this peer, connects it to the
compiled referee over a bounded session queue and checks all four payloads
in both directions. The referee releases its ballot at the end of its
program. The test owns and releases the peer’s host buffer after it closes.
[Peer experiment](witness_test.go) · [Finite peer synthesis](../../Proof/SessionPeer.lean)

The [repeated-round example](rounds.lean) studies a separate ballot
protocol. After reading each vote the local role can request another or
close. It proves when one implementation can replace another at the start
of a round, even when a single recording admits two component boundaries.
Run `lake env lean -DwarningAsError=true examples/lobby/rounds.lean` from
the Koto root after `lake build`.

### Waiting for a receipt

Suppose a table reads a positive vote and then has to wait before it can
write the receipt. That poll reports one payload byte and `wouldBlock`.
Its successor still owes the receipt for **that vote**. It writes the receipt
and returns `true`, even if the next player has already voted `false`.
A sender waiting for the receipt likewise picks up at the receipt read.
Each poll counts only the ballot bytes it moved. The port records a frame
when the instruction commits.

To exercise both sides, run the following after generating the link result
above. The demonstration uses loopback TCP. Its stream returns `wouldBlock`
with each successful byte read and `errMore` with each successful byte
write. Every table moves to its successor after
reading its first ballot, before acknowledging it. Each room checks that its
28 committed messages took exactly 28 ballot writes and 28 receipt writes.

```sh
GOWORK=off go -C examples/lobby run -race -mod=vendor . -transport receipt-cuts -network inferred.json -expect /tmp/koto-lobby-split.json -rooms 32
```

The stream survives the handoff and each port has one poller. For a fixed
send instruction, the successor can be
waiting to write the ballot, waiting to read the receipt, or ready to report
success. A receiver in either of the last two states also needs the ballot's
value. That gives three distinguishable cases for a sender and five for a
Boolean receiver. The proof derives the count by asking what each can return
when both transfers are blocked or only the receipt can move.
[Poll model and proof](receipts.lean) · [Byte-stream host](wire/port.go)

### Checking a recorded room

From the Koto root, capture 32 mixed-vote rooms while each table transfers
between its first ballot read and its receipt. Then check the file offline
against the source manifest.

```sh
GOWORK=off go -C examples/lobby run -race -mod=vendor . -transport receipt-cuts -network split.json -rooms 32 -record-calls /tmp/koto-room-calls.json
GOWORK=off go run ./cmd/koto link -calls /tmp/koto-room-calls.json -emit-lean examples/lobby/split.json > /tmp/koto-room-calls.lean
lake build
lake env lean --run /tmp/koto-room-calls.lean /tmp/koto-room-calls.json
```

The capture records the actual host methods and replies. Each room uses one
atomic counter to order poll entries and exits across its workers.
Measuring duration or comparing events across machines would require
additional timing evidence. The certificate checks all recorded
roles, including each ballot release and the value each role returned.
[History format and assumptions](../../realization/linking.md#checking-observed-calls)

### Bounded session transport

Select the Go 1.27+ Atomix compiler on `PATH` for the bounded queues used by
`sess`. If you set `GOROOT`, point it at the same installation. From the Koto
root, run the checked mixed vote with a lost acknowledgment.

```bash
GOWORK=off go run ./cmd/koto link examples/lobby/inferred.json > /tmp/koto-lobby-split.json
GOWORK=off go -C examples/lobby run -mod=vendor -tags koto_sess . -transport sess -network inferred.json -expect /tmp/koto-lobby-split.json -rooms 32 -lose-reply
```

Each edge owns a pair from `sess.New`. A Go 1.27 generic method ties a
`kont.Op[O, A]` to its reply type. `takt.Step` exposes its pending operation,
and `sess.Advance` attempts the queue action. Both ends use one condition
variable per edge. A full or empty queue keeps its suspension while the
worker waits for peer progress. Closing the pair wakes both sides. A sender
records its ballot after receiving the receiver's receipt.
The generated roles use the same host methods on all three transports.
[Session adapter](session.go) · [Atomix compiler releases](https://github.com/hayabusa-cloud/go/releases)

## Check a revision against its peers

Run the following from the repository root.

```sh
sh examples/lobby/schedules.sh
```

The script links the unanimous and split rooms and compiles the same revised
referee for both. In each room, the referee has received a positive vote from
the left table and is waiting for the right table. Lean accepts the change
for every schedule in the unanimous room and proves it would change the
behavior of the split room. The script prints the directory containing the
reference histories, candidate image, and replayable proofs.

The native check installs each referee from entry in a temporary copy. It
runs 32 simultaneous rooms with table handoffs for each accepted outcome.
Installing the revision in a split room gives the players a positive
decision despite the away player's vote.
[Referee proof](testdata/revision/schedules.lean) · [Schedule semantics](../../realization/linking.md#which-other-schedules-can-run)

## Revise the referee during a round

The original referee requires both table votes. The revision lets the left table decide. It still receives the right vote and discards its value. The driver consults its certified resume table after the first vote. A false vote permits the switch across the two receive instructions. Both referees must receive once more, send false twice, close, release the ballot and return false. A true vote keeps the original referee because a negative right vote would change the result. The driver gets its destination from the table. [Revised image](testdata/revision/referee.kir) · [Checked case split](../execution/referee-cut.lean) · [How relocation is checked](../../realization/endpoint-ir.md#resume-in-another-layout)

```sh
sh examples/lobby/revision.sh tcp
```

From the product root, the script builds both referee machines in a temporary copy and prints the location of their images, change certificate and link reports. In 32 rooms with a left-side player away, every referee switches while its right vote is outstanding. In 32 rooms with a right-side player away, every referee finishes on its original policy. Both runs check every message and participant return against the original linked network. The driver keeps the same `wire.Port`, including its streams and tempo-tracked ballot ownership. Use `pipe` for in-memory streams. [Run script](revision.sh) · [Switch between polls](testdata/revision/role.go)

With the Atomix compiler selected, `sh examples/lobby/revision.sh sess` exercises
both changes on the bounded queues. From the `lobby` subdirectory of the
printed path, repeat the deployment check in place. It replays both images and
compares the certified table with the bytes selected by the Go build, including
any Go overlay.

```sh
koto relocate -check -host-report referee/role_koto.go.json -o referee/resume.json referee/original.kir referee/revised.kir
```

The `sess` run also checks when the referee can switch **before reading
either vote**. A published left **no** forces both policies to reject.
A published right **yes** makes both follow the left vote, even while
that vote is unknown. Every other partial report permits left **yes**,
right **no**, when the policies send opposite verdicts. The checker reads
both compiled images and writes the selected table report or distinguishing
votes for all nine cases to `lobby/queued.json` in the printed directory.
The original referee first suspends on an empty bounded queue. On a
permitted change, only the selected table publishes its vote before the
new machine resumes the same receive. The run exercises both values of
the undisclosed vote, both verdict deliveries, close and release.
[Checked decisions](testdata/revision/queued.lean) · [Native replay](testdata/revision/queued_test.go)

To check a particular installation, run the following from the Koto root.
The request discloses one vote from `table1`. In the split room that vote
is **yes**. The counterexample is a **yes** from `table1` followed by a
**no** from `table2`. When a left-side player is away, the same request
discloses **no** and returns the address where the new referee may resume.
The `sess` run checks both installation decisions against the actual images
and polls the selected machine with each possible outstanding vote. It
also runs all fifteen compiled roles on four-slot session data queues
where a send commits on enqueue. The reporting table publishes its ballot
at its third commitment. The referee installs the selected machine while
the other table is still at entry. The run checks every frame and return
against the original room. The earlier receipt scenarios acknowledge a
ballot after its peer reads it.
[Change request](testdata/revision/change.json) · [Certificate and file replay](../../realization/linking.md#replacing-a-role-when-some-inputs-are-already-queued)

```sh
koto link -timeout 30m -replace examples/lobby/testdata/revision/change.json examples/lobby/split.json
```

Player 1 can also change its return to a fixed **no** after voting in the
split room. Table 3 sends the verdict to player 1 before it sends to
player 2. The linker derives two witnesses for the queued verdict.
Table 3 can report its fifth commitment, or player 2 can report its second.
The `sess` run holds player 1 after its vote, listens only to player 2's
count, and installs the checked Go continuation. Every player still
receives the verdict and releases its ballot.
[Player source](testdata/revision/declined.koto) · [Installation request](testdata/revision/player-change.json) · [Committed positions](testdata/revision/player-cut.json)

```sh
koto link -timeout 30m -replace examples/lobby/testdata/revision/player-change.json examples/lobby/split.json
```

## Moving a queue slot

Eight desks each send five ballots clockwise, then read five from their
predecessor. The fifth ballot breaks the tie and determines that desk's
return value. Two desks send a different deciding vote, so sending a ballot
to the wrong neighbor can change the result. With four slots on every edge,
all eight senders fill their queues and wait. None can reach its first read.
One extra slot on any edge lets its sender start reading and frees the next
sender. [Room](testdata/ballots/ring.json) · [One desk's source](testdata/ballots/home/role.koto)

From the repository root, use the Atomix Go compiler and the pinned Lean
toolchain to run the example.

```sh
sh examples/lobby/ballots.sh
```

With `koto link -placements`, Lean checks the result for arbitrary queue sizes.
Every route needs at least one slot, and one route must hold five ballots so
that its sender can reach the first read. Any desk can be that sender. All
eight minimal allocations use twelve slots. Once every desk has sent five
ballots and read four, each route holds one deciding vote. At that point
eight slots are necessary and sufficient to preserve every remaining turn
and final result. [Starting allocations](testdata/ballots/cost.lean)
· [Live resize](testdata/ballots/placement.lean)

The script compiles both policies and runs the rooms under the Go race
detector. The first 32 rooms start with the twelve slots chosen by the
linker. Another 32 rooms start with four slots per route and a fifth
slot on one route. Each hands the machines and queues to another worker
while that fifth ballot is in flight. The worker refuses an early slot move.
When only the eight deciding votes remain, it installs a twelve-slot
placement and then shrinks the last five-slot queue to one. Every send,
receive, return value and resource release is checked against the room's
contract. The counts measure message slots on the directed routes.
[Queue adapter](testdata/ballots/mailbox.go) · [Driver](testdata/ballots/main.go)

The script also derives the bounds for two running rooms directly from
their local turn counts. With four slots per route and four sends at each
desk, no desk can advance. Giving one sender a fifth slot lets it publish
a fifth vote. With five slots per route, after five sends and four receives
per desk, each queue holds just its last vote. Each receiver can read that
vote and finish, whatever capacity its route has above zero.

The driver runs 32 rooms at each cut. At the first cut it tries the extra
slot and observes the newly enabled send, rotating the chosen sender. At
the second it checks the installed roles and the eight outstanding votes,
hands the room to another worker, and transfers those votes into the eight
one-slot queues selected by the report. Each desk must still return the
vote cast by its predecessor. [Four-send cut](testdata/ballots/blocked.json)
· [Published cut](testdata/ballots/published.json) · [Host check](testdata/ballots/resize.go)

The same ring can shrink from forty slots to eight using reports collected
at different times. The linker derives the threshold from the eight local
programs. Each desk must have sent five ballots and received at least four.
A report of eight committed turns from even one desk leaves open a run in
which its incoming queue still holds two votes.

In 32 further rooms, desks send reports and then continue playing. By the
time the successor receives the reports, anywhere from zero to eight
deciding ballots can still be in transit. It transfers those ballots,
checks every player's result, and accounts for each buffer release.
[Proposed layout](testdata/ballots/resize.json) · [Report collection and handoff](testdata/ballots/resize.go)

With the monitor in the same report, the worker can shrink one desk's
incoming queue as soon as that desk reports its fourth read. In the
32-room run it moved 224 of 256 lanes before every desk had reached that
point. At the instant of each move, the deciding vote was still due on
112 lanes, in the old queue on 59, and already received on 85.

Once per room, the worker waits after emptying the old lane and before
publishing its replacement. Another desk sends its deciding ballot on a
different lane during that interval. Sixteen of those transfers hold a
vote that must reach its receiver after publication. Every desk checks
its received ballots and final result against the linked program.
[Driver](testdata/ballots/monitor.go) · [Which turns can run during a transfer](testdata/ballots/transfer.lean)

### What each desk reports

A desk sends five votes before it starts reading. To install a single slot
on its incoming lane, the worker needs one notice from that desk, after its
fourth read. If the worker wants to choose any width, each of the five reads
can change its answer. The desk can report how many votes it has read, from
zero through five. Closing or releasing the ballot adds no further report.
[Desk reports](testdata/ballots/reports.go) · [Ballot proof](testdata/ballots/reports/BallotSizes.lean)

Both alphabets are minimal for a worker that must answer exactly from
independent desk reports, even when a report arrives late. The worker can
keep the highest symbol it has received from each desk. The desk itself can
use the commitment count its port already tracks. At zero commitments and
at eight, it has the same one-slot report. One more commitment at eight
requires a notice. One more at zero leaves it silent. A desk supplied only
with commit events needs ten local states to produce the one-slot notice
and eleven to report all widths. [Report encoding and local state](testdata/ballots/reports/Alphabet.lean)

Separate lanes can need reports from different desks. The worker can shrink
one lane as soon as its receiver reports four reads. Shrinking all eight at
once requires that notice from every receiver. The race run checks both
cases and delivers duplicate and older symbols after the fourth read.
[Lane decisions](testdata/ballots/reports/Lanes.lean) · [Whole layouts](testdata/ballots/reports/Layouts.lean)

## Reviewing a pending ballot

A table can receive the same vote under eight review policies. When a worker moves, its successor chooses which review to install. The outgoing worker transfers a pending ballot question and one byte of review settings. A set bit means that the successor must resume the callback for that review. In ordinary play it gets the original vote. In the matching review mode it also closes a separate review session.

Lean derives the eight decisions from open callback code. It also proves that any report supporting all configurations of `n` independent reviews must distinguish all `2^n` configurations. The bound counts review information. The ballot, its one-shot continuation and the worker's gate ticket are separate inputs. [Checked example](referee/pending.lean) · [Recorded decisions](testdata/ballot-review.json)

From the Koto root, the following commands check the example, run the 32-room handoff with the session transport and replay its actual role calls. The session transport uses the stack's Go toolchain.

```sh
lake build Proof.Audit
lake env lean examples/lobby/referee/pending.lean
go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -v -run '^TestPendingBallotHandoff$' . -args -review-calls /tmp/ballot-review-calls.json
go run ./cmd/koto link -calls /tmp/ballot-review-calls.json examples/lobby/inferred.json
```

### Withdrawing a ballot

A ballot can withdraw or ask for a review. One version of the callback also saves a review behind the withdrawal. The successor can use the same stopping policy for both versions. Lean checks this for every typed replacement stack. The native test runs both callbacks through the same driver. It discards the pending `kont.Throw` on withdrawal and supplies a Boolean reply to a review. Go exposes a raw resumption for a throw, so the native guarantee depends on that driver consuming the withdrawal. [Source comparison](referee/withdrawal.lean) · [Session test](withdrawal_test.go)

For a single scheduled path of seven reviews, a successor needs nine possible receipts. Zero means no withdrawal. Slots one through eight locate the first withdrawal before, between or after the reviews. With the review count on each side of a handoff known, the workers can combine their receipts in order. A pure `tempo` residual checks the calculation at every cut of 256 schedules. [Receipt and lower bound](referee/withdrawal.lean) · [Temporal residual](withdrawal_receipt_test.go)

```sh
lake env lean examples/lobby/referee/withdrawal.lean
go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -v -run '^TestWithdrawnBallotHandoff$' .
```

### Editing an unplayed ballot branch

Suppose a room offers seven reviews. Both ballot branches used to finish normally. The editor changes the second branch so a player can withdraw after the last review. A player who took the first branch saw exactly the same requests. A new worker that wants to close a review session at that last gap must still learn about the edit.

Each possible first withdrawal gets one bit. The low bit records a path that finishes without withdrawing. A source that requires a close on any branch sends zero. The edit changes the receipt from `0x001` to `0x101`. With seven reviews the 512 possible reports fit in two bytes. Every report has a source, and merging any two would change the answer for some legal installation. This bound concerns ordinary discard. The live suspension and gate ticket have their own roles. [Typed observers and minimum](../../Proof/ScheduledHandlers.lean) · [Ballot source](referee/withdrawal.lean)

The old worker computes the receipt from its two local rules and sends it over a session. After taking the gate, the successor chooses a slot. It can discard the callback when the receipt is nonzero and the slot's bit is clear. Otherwise it resumes the vote. The test compares all nine choices for eight ballot menus with Lean's installed handlers. [Native handoff](menu_test.go) · [Checked menus](testdata/review-menus.json)

```sh
go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -v -run '^TestScheduledBallotHandoff$' . -args -menu-calls /tmp/koto-menus.json
go run ./cmd/koto link -calls /tmp/koto-menus.json examples/lobby/inferred.json
```

### Movement and score reviews

Six questions are common to every ballot. The last question asks for a movement ruling or a score ruling. In one edition the movement branch can withdraw immediately and the score branch can withdraw after the first question. A second edition swaps those permissions. Both offer the same routes and both allow withdrawals at the same two places. A worker that needs the first question answered on the movement route can tell the editions apart. Adding an immediate withdrawal to that movement branch in the second edition preserves every ordinary-discard decision. [Ballot and typed tests](referee/routes.lean)

The issuer records which prefixes can withdraw and how far each route can get. For this schema, 262,144 choices of source alternatives produce 5,632 distinct reports. Every pair of reports differs on a legal discard test. Thirteen bits suffice, so the issuer sends two bytes before it knows which test its successor will install. A separate one-use suspension carries the vote. The example exercises both final reply types and checks each decision against Lean. [Receipt encoding](route_receipt_test.go) · [Session handoff](routes_test.go)

```sh
lake env lean examples/lobby/referee/routes.lean
go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -v -run '^TestRoute(ReceiptAlphabet|BallotHandoff)$' . -args -route-calls /tmp/koto-routes.json
go run ./cmd/koto link -calls /tmp/koto-routes.json examples/lobby/inferred.json
```

### Leaving or timing out during review

Suppose a player can leave, time out, or answer a review. Two ballot descriptions agree whenever the log keeps only two of these three event kinds. A handler that answers the review and then checks whether the player leaves distinguishes them. Koto returns this handler when it compares the two descriptions. [Checked example](referee/mixed.lean)

Two authors can also contribute separate alternatives. The replacement wants to include the path `leave, timeout, review` in its description of when the saved vote may be discarded. Each author reports which of the three singleton paths it offers. Taking the bitwise union and checking for all three bits answers the edit question exactly. In the session example the worker tests the proposed description, uses the permitted discard decision, and resumes the original vote whenever that decision requires continuation. The two reports travel on separate bounded sessions. [Live handoff](mixed_test.go) · [Recorded cases](testdata/mixed-ballots.json)

```sh
lake env lean -DwarningAsError=true examples/lobby/referee/mixed.lean
go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -v -run '^TestMixedBallotHandoff$' . -args -mixed-calls /tmp/koto-mixed-calls.json
go run ./cmd/koto link -calls /tmp/koto-mixed-calls.json examples/lobby/inferred.json
```

## Recurring reviews

A disputed score starts a repeating review schedule. For example, one referee asks for camera, camera, score. A proposed replacement asks for camera three times. Neither schedule returns. A handler can still tell them apart by answering the first two camera requests and stopping on a score request. Only the first schedule reaches that handler's session close. [Review model](referee/cycle.lean)

A referee that only checks the first camera request makes the same decision for both schedules. A check through the third request can distinguish them. For a known positive period of `n` binary requests starting at its first slot, a check of the first `k` requests reads only the first `min(k, n)` bits. Supporting every later check requires all `n` bits.

A vote takes a reply. A withdrawal has an empty reply type. A handler can answer a vote and stop at the next withdrawal. The graph checker constructs that handler and reports the request where the two ballots differ.

A deep handler can also inspect saved work during discard. Suppose the old ballot saves “withdraw, vote, wait.” The new ballot saves “withdraw, vote, withdraw, wait.” The handler answers the vote and promises to close after resumption. The final withdrawal brings the close due on the new ballot. The old ballot still waits. Lean replays both cuts with the same installed handler. [Saved ballot examples](referee/cycle.lean)

Consider a different edit that asks for a second vote and then waits. A shallow referee can forward withdrawals, answer the first vote, and stop when the second vote arrives. The old ballot can be discarded after the first vote. On the edited ballot the referee still owes its close. The graph comparison returns this receiver, and the example runs it on both saved ballots. [Repeated-vote example](referee/cycle.lean)

Now let the old ballot withdraw after one vote or wait after two. An edit permits withdrawal after the second vote as well. The checker answers the first vote quietly, then installs a deep referee that owes a close when the second vote's resumption exits. It replays both old branches and the new withdrawal. The two graphs themselves determine which vote to test. [Branched ballot and receiver](referee/cycle.lean)

A separately authored ballot stage may withdraw or keep waiting. Allow it to return and its own vote count remains zero, but another author's voting stage can now run. The checker supplies a caller that asks one vote before the edit and one afterward. The new path reaches the second vote and returns with a close due. If the original stage can already withdraw after arbitrarily many votes, the same return edit preserves every discard decision for this review receiver. [Composing voting stages](referee/cycle.lean)

The example sends the three slots in one byte over a bounded session. The successor tests the pending ballot, either discards it or resumes it once, and records each request it actually sees. Lean replays the observations from the installed handlers. [Session example](cycle_test.go)

```sh
lake build Proof.Audit
go -C examples/lobby test -mod=vendor -tags=koto_sess -race -count=1 -run '^TestCyclicBallotHandoff$' . -args -cycle-evidence /tmp/review-observations.txt
lake env lean --run examples/lobby/referee/cycle.lean /tmp/review-observations.txt
```

## Reproduce acceptance

```bash
GOWORK=off go run ./cmd/koto-validate -lobby -timeout 2h
```

Use `-lobby=sess` with Atomix Go to exercise the bounded queues.
The validator stages a fresh standalone copy, verifies all four generated
targets, checks the three manifests in Lean, and exercises each outcome with and
without live handoff. It then exports all four policies to portable IR, compiles
and installs their graphs, and links and runs the mixed vote from those images
with both handoff settings. [Portable IR](../../realization/endpoint-ir.md) · [Standalone acceptance](../../validation.md) ·
[Link semantics](../../realization/linking.md)
