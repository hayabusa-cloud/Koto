# Linking finite endpoints

Each local session says what its participant may send or receive next. The linker combines those declarations with any supplied peer names. It infers a missing name only when [every compatible matching](#which-peers-follow-from-the-declarations) assigns that action to the same peer.

For a room that can finish, the linker reports the messages and return values for one execution. Independent messages may also arrive in [other orders](#which-other-schedules-can-run). The host binds the peers to [concrete transports](network.md).

When players can arrive or leave before a round begins, use [peer discovery](discovery.md) to check whether a player must still use the original partner across all permitted assignments.

For participants that keep playing, see [recurring composition](roles.md#recurring-composition). The same manifest supplies the peers for `koto link -repeat`.

## Input and result

`koto link network.json` accepts a manifest with `format` equal to `koto/link/1` and a nonempty `roles` array. Each entry has a unique `name`, a `source` path and an optional `peers` array in local session order. Reusing a source under another name creates a separate participant. Each role must return with its session closed and all declared resources released. Each send or receive binds a peer distinct from the acting role. Close and release consume no peer binding.

Koto resolves relative references from the directory of the file that names them. For example, `rooms/round.json` can refer to `../roles/keeper.koto`. The linker and the replay checker both simplify `.` and `..` in the joined path before opening the file. For absolute references and filenames supplied on the command line, the filesystem follows the path as written.

Omit `peers` or set it to `null` to infer a whole route. In an array, give one entry per send or receive. A name fixes the peer and `null` asks for inference at that position. For example, `["table1", null]` fixes the first peer and leaves the second open. An empty array declares zero wire actions. If a slot has two possible peer roles, the diagnostic identifies the action and two candidates. Supply a name to disambiguate it.

By default, a sender can commit when the named recipient is ready to receive from it. Both endpoints advance on the same typed value. A bound Boolean receive selects its continuation from that value. If all remaining endpoints wait, the command reports their outstanding actions. A successful JSON report contains the source reference and SHA-256 for each participant, delivered messages, per-role return values and proof identity. Use `-emit-lean` to print the checked certificate.

A participant's optional `inferred_actions` lists the one-based send or receive positions whose peers the certificate inferred. An absent list is empty. An installation can reuse the result for the same participants and sources when every omitted peer appears in that list and every supplied name agrees with the checked route. Adding an agreeing pin preserves the result. Removing a pin used by the original check requires linking the new manifest.

## Which peers follow from the declarations?

Pair each send with one receive of the same type at a different role, respecting the hints on both ends. A complete matching uses every occurrence once. Two Boolean sends at one role and two Boolean receives at a single other role admit two occurrence matchings. Both give each action the same peer. Split those receives across two roles and the sender must distinguish them. This criterion uses the declared types and hints. Source order and branch values enter the subsequent execution check.

For an inferred network the certificate exhibits a complete matching and proves that **every** complete matching agrees with the emitted peers. The linker assigns a rank to each slot. Lean checks that no compatible edge decreases rank and that the sums of the send and receive ranks agree. Any complete matching must therefore use equal-rank edges throughout. Lean checks both peer names on all such edges against the same vectors used by the joint execution proof. The Go search proposes the matching and ranks. The kernel checks these finite witnesses directly. [Wiring theorem](../Proof/Wiring.lean)

## Joint execution

Let `sᵢ` and `fᵢ` be an endpoint's initial and final states. For a proposed ordered history `h`, the following equivalence holds for any finite role set.

```text
Run(s, h, f) ↔ legal(h) ∧ ∀i. follow(i, sᵢ, h) = some fᵢ
```

A local event advances one role. A wire event advances the sender and the receiver together with the same payload. The other roles keep their states. To read the reverse implication, replay the same history at each role. After each event the local states together give the next state of the network. Independent events can change order.

The source model assigns zero progress to a successful reply. A host trace also records bytes moved and polls that leave the instruction pending. Each accepted role projection runs the original source program to its reported return with its resources and sessions discharged. The endpoint graph consumes the same replies and reaches the corresponding return. The compiler checks the emitted Go against that graph and checks both arms of a conditional before specialization. [Lean model](../Proof/Link.lean) · [Source typing](../Proof/SurfaceTyping.lean)

**When did an exchange happen?** Suppose the player enters a send at time one and returns at two. The table enters receive at three and returns the same vote at four. Both logs contain the vote, yet there is no instant at which both calls were active. If the player instead waits for a receipt and returns at five, the source can place the exchange between three and four. The interval extends from the first poll through the successful return, including any retries on a successor worker.

For a finite, checked history, match each occurrence to its position in each participant's local sequence, including the peer, direction, and payload of every exchange. Assume the roles issue one logical call at a time and the recorded times are comparable. The entire history admits a source execution consistent with those times exactly when every occurrence has a common instant. In such a history, an exchange must have happened by the time either side returns. Once both sides have entered, it can have happened. The two-table example checks all four possibilities when two independent ballots are still open. After `lake build`, replay it with `lake env lean examples/lobby/rendezvous.lean`. [Call intervals and source executions](../examples/lobby/rendezvous.lean)

### Checking observed calls

`koto link -calls calls.json network.json` reads completed rooms. Each role reports its installed source digest, result, and polls in local order. The first poll opens the logical call. A `wouldBlock` or `errMore` reply keeps it open for the same request. A successful reply closes it. For example, a receive can finish between two polls of the matching send.

Lean binds the kth completed call of a role to the kth linked occurrence involving it. This binding is unique on participating roles, including when one player sends the same vote twice to the same table. Lean replays the actual request, peer and value, distinguishes close from releasing a particular resource, and checks the returned value and the final endpoint. For each wire occurrence it intersects the two call intervals. Acceptance of the file means every recorded room admits an execution of the linked source with a commitment in each such intersection.

The file has format `koto/calls/1` and a nonempty `rooms` array. A room lists its roles in manifest order. A role supplies `role`, `source_sha256`, `result` and `polls`. Each poll supplies natural-number `enter` and `leave` marks, a request and a reply. Each role needs one active instruction at a time and a faithful record of its calls. Marks must be comparable across the roles of that room.

| Request | Successful reply |
| --- | --- |
| `["send","table",true]` | `["ok",null]` |
| `["recv","player","Bool"]` | `["ok",true]` for that vote |
| `["close"]` | `["ok",null]` |
| `["release","buffer",0]` | `["ok",null]` |

Unit uses JSON `null`. A release names the resource kind (`"buffer"` or `"fd"`) and its source ID. After either control reply, `["wouldBlock"]` or `["errMore"]`, the next poll must repeat the entire request.

#### Locating a failed retry

Rooms start at zero. Within each role, polls and calls start at one. Suppose `tx` sends two identical votes to `rx`. The first send blocks once. Polls 1 and 2 belong to call 1, and poll 3 starts call 2.

If the vote changes on poll 2, the retry contradicts the request already in progress.

```text
room 0: tx: poll 2: expected retry of send true to rx, got send false to rx
```

If the retry succeeds with the original vote and the vote changes on poll 3, replay can assemble the calls. It finds the disagreement with the linked source at the second send.

```text
room 0: tx: call 2: expected send true to rx, got send false to rx
```

For a `poll` error, inspect the named poll and the preceding request in that role. After parsing the JSON document, replay decodes and checks each poll in order. If poll 2 changes the vote and poll 3 names an unknown peer, replay reports poll 2 first. Fixing poll 2 exposes the error in poll 3.

An `after poll` message means the recording ended with a request still pending. Look for the remaining polls of that request, including any on a successor worker. The entry mark identifies where the request began.

For a `call` error, count successful replies, including close and release. `end of calls` marks a missing or extra call. If the calls agree but the result differs, replay shows the expected and recorded returns.

#### When two calls cannot meet

Suppose `rx` releases a buffer between the two votes. The second vote is now call 2 for `tx` and call 3 for `rx`. Both roles can record the right vote and still disagree on when it could have changed hands.

```text
room 0: occurrence 3: rx call 3 (receive) returned at 13 before tx call 2 (send) entered at 14
```

The occurrence number counts steps in the linked execution, including local releases and closes. Use the two call numbers to find the exchange in the recording. Compare each call’s first entry with the other call’s successful return. If the send had started at 13, the calls could have met at that mark. A retry at 14 would still belong to the same send.

Replay reports the first such gap in the linked order. Check that both roles recorded all attempts and used comparable marks. The gap rules out a shared commitment for these calls. It does not identify the cause.

#### Checking another recording

The JSON result includes the digest of the exact file checked. With `-emit-lean`, the saved certificate can check another history against the same manifest and sources. Both the CLI and the [standalone reader](../Proof/ReplayJSON.lean) reject repeated field names within one object. Two players can each report a `result`. If either player reports it twice, replay fails even when both values agree.

[Reader and file theorem](../Proof/CallHistory.lean) · [Occurrence binding](../Proof/CallWindow.lean) · [Capture and replay](../examples/lobby/README.md#checking-a-recorded-room)

## Which other schedules can run?

A successful link certificate contains one complete history `h`. To check a different history `w`, project it onto each role. Keep that role's local actions and its sends and receives, including the peer and the value. Write this port sequence as `πᵢ(w)`. Then

```text
(∃u. Run(s, w, u)) ↔ legal(w) ∧ ∀i. πᵢ(w) is a prefix of πᵢ(h)
```

For example, two players can vote in either order if they send to different ready tables. Changing a vote's value can invalidate the history even when the order and peers agree. The legality check also rejects a local action by a nonexistent player, which every real player's projection would miss.

The reason one history suffices is that each sender fixes its peer and payload. Each receiver fixes its peer, even when its next instruction depends on the received Boolean. Two enabled events that share a role must therefore agree on the whole event. Distinct enabled events can exchange order. Every executable prefix extends to the reported returns with the same total number of commitments. The certificate exposes these results as `possible` and `maximal`. [Schedule proofs](../Proof/LinkSchedule.lean)

## Replacing a role with its peers fixed

At a joint cut, let `h` be a complete remaining history and `fᵢ` the final state of role `i`. To check a candidate at that role, replay only `πᵢ(h)` from the candidate's current state. Reaching `fᵢ` is necessary and sufficient to preserve every possible commitment prefix of the room and the final state after each maximal history. The `replacement` theorem in a link certificate applies this test at its initial state. Apply `Link.replacement_iff` to the remaining run to check a later cut.

The same test composes across roles. A set of replacements preserves the room's behavior exactly when each replacement would preserve it on its own against the original room. Each role can check its own projected word. `independentReplacements` justifies installing all accepted changes together at that cut, even if their programs differ on other inputs.

For an installation, also check the candidate's source and the resources and session state it inherits. For example, releasing handles `a` and `b` in either order produces two local commitments and the same empty final state. After the first release, the two executions own different handles. A host contract that observes this difference needs the resource trace.

The referee example checks a change from “both tables vote yes” to “the left table votes yes.” After the same positive left vote, the change is valid in the unanimous room. In the split room the right table will vote no, so the revised referee would send the wrong result. Both verdicts use the same candidate image. The proof runs during checking. A physical switch with a pending request still requires its host and ownership evidence. [Replay the two rooms](../examples/lobby/README.md#check-a-revision-against-its-peers)

## Buffered delivery

`koto link -fifo network.json` gives each directed pair of peers its own queue. A send appends one typed value when the queue has room. A receive removes the head when it has the expected type. The sender can advance before the receiver does. The report records both turns and their payloads.

The field `minimum_uniform_capacity` gives the smallest number of message slots per queue that lets every role return with all queues empty. Lean checks a complete execution at that width. For a positive minimum it also checks a deadlock at the width immediately below and proves that no smaller width can finish. A room that only performs local actions needs zero slots. To replay the certificate independently, add `-emit-lean`. [Certificate checker](../Proof/BufferedCheck.lean)

### How much space does each queue need?

`koto link -placements network.json` lists every minimal allocation of message slots. Each row in `minimal_allocations` gives the widths in `routes` order. Reducing one positive entry while keeping the others fixed prevents a minimal placement from finishing. An allocation works exactly when it has at least the listed width on every route of some row. If the room needs no queues the result is `[[]]`. If no allocation can deliver all messages and let every role return, the result is `[]`.

The `requirements` field gives another way to check a proposed allocation. For each group, at least one route must have the indicated number of slots. Each group comes from an execution that got stuck. Any successful allocation must give some blocked sender room to enqueue its next message, even if it shrinks another queue. Lean checks these requirements, replays each reported placement and proves that the list covers every feasible allocation. If the cost never decreases when a queue grows, a host can minimize it over the reported rows. [Placement proof](../Proof/BufferPlacement.lean)

In the eight-desk ballot room every route needs one slot, and some route needs five. There are eight ways to choose that route. Each needs twelve slots in total. Once every desk has sent five ballots and received four, one slot on each route suffices to preserve every remaining sequence of turns. [Ballot example](../examples/lobby/README.md#moving-a-queue-slot)

### Which local positions can occur together?

Choose how far each participant has advanced in a certified complete execution. For each queue, count the sends `S` and receives `R` in those local prefixes. If the queue started with `q` messages and has capacity `B`, the selected positions occur together in some execution exactly when every queue satisfies

```text
R ≤ q + S ≤ R + B
```

The left inequality prevents receiving a message before it exists. The right one prevents writing past the end of the queue. The order and values also follow from the reference execution. Append the selected sends to the initial queue and remove the selected receives from the front. What remains is the exact sequence of messages still in flight. The certificate's `checkCut` checks one such selection by replaying its turns in reference order. [Reachable cuts](../Proof/BufferedCut.lean) · [FIFO order](../Proof/QueueWord.lean)

### Changing roles or queue sizes during execution

Both `-resize` and `-replace` use a FIFO cut to reconstruct the room. Suppose a sender has sent two votes and the reader’s first two actions receive them. Before the first receive, both votes must survive the change. After one receive, only the second vote remains, and a replacement reader must resume at its second receive.

Use `0` only for a known zero count. Omitting a role from `positions` also sets its count to zero. If the count is unknown, obtain it before checking the cut. Koto rejects `null` anywhere in a FIFO cut or role change request and identifies the field, for example `/positions/reader`. A network manifest can still use `null` to request peer inference.

At a cut with a returning reference execution, keep each queue's contents in order. Each replacement role must be able to replay its remaining local actions and reach the original final endpoint state. Check the new size of each queue against two requirements.

- It must hold every depth reachable from the cut under the old sizes.
- If the old queue can fill while its sender is ready to write again, the new size must also block that write. A larger queue would admit an extra observable send.

Together these conditions are necessary and sufficient to preserve every finite sequence of successful turns and every final state at which no turn can run. When a changed route has sent its last value, checking that its outstanding messages fit is enough. Other routes may continue sending. The `change` theorem states the conditions for changing both roles and queue sizes. [Capacity and replacement](../Proof/BufferCapacity.lean) · [Eight-desk example](../examples/lobby/README.md#moving-a-queue-slot)

### Replacing a role when some inputs are already queued

`koto link -replace change.json network.json` checks one role against a replacement at a reachable FIFO cut. A change request names the role, the replacement source or portable image and a FIFO cut file. Paths in the request are relative to the request file. Set `"derive": true` to [derive the progress condition and minimum publishers](role-guards.md) from the roles. Add `"branches": true` to [compile the condition into short-circuit tests](role-branches.md). To check a specific disclosure, use `reports` to give the number of messages each sender has disclosed. Unlisted senders disclose zero entries in that mode. [Referee change request](../examples/lobby/testdata/revision/change.json) · [Cut with two ballots in flight](../examples/lobby/testdata/revision/cut.json)

The linker reconstructs the messages in FIFO order from the existing network. Lean checks that every execution reaching the requested local positions has these same messages and local histories. The candidate inherits the role's peer bindings. It must admit the same initial resources, session and result type and agree on each action already committed. At the cut, a decision of `accepted: true` includes the candidate's `resume_pc`. A refusal carries the sequence of committed ports that distinguishes the two residual roles. An empty sequence means they already offer different actions or results. The JSON envelope also identifies the participants, both endpoint inputs and the checked proof.

In a request with `reports`, each disclosed sender also has a `required_position`. While the receiver stays at its certified position, this is the first local commitment count at which the sender has supplied the reported prefix. At any reachable cut of the same installation, meeting all these thresholds is necessary and sufficient for those words to be present. An accepted revision therefore works while other roles continue. In the referee example, the first table has sent its ballot at its third commitment. The other table can still be playing. The host must tie each observed count to the same installation.

The `requirements` field gives every way to establish those words from participant progress. Each inner list is a set of alternatives. At least one report in each list must reach its `position`. An empty outer list means that holding the receiver at the certified position suffices. Reports may arrive at different times because each gives a lower bound on the participant's current progress.

For example, a table sends the same verdict to player 1 and then player 2. While player 1 waits, either the table's fifth commitment or player 2's second commitment establishes that the first verdict has been enqueued. The installer can act on the sibling's count alone. To derive a clause, the checker holds the sender below the required send and caps the receiver at its stated position. Running all other enabled actions gives the greatest reachable cut under both limits. If that cut reaches the held receiver and meets the available reports, it is a concrete counterexample to the proposed evidence. [Proof](../Proof/Disclosure.lean) · [Deriving the same alternatives from the roles](role-guards.md#reading-the-decision)

Use `-emit-lean` to save the certificate. From a built Koto checkout, replay it with `lake env lean --run change.lean network.json change.json result.json`. The reader checks the bytes of both manifests, the cut, every role input and the candidate. It also checks each portable image against its graph. A `.koto` input uses the same layout as `koto compile` on that source. For a machine compiled from a portable image, supply the `.kir` file so the linker uses its installed addresses. A live installer must match the deployment's images, establish the receiver position and the reported progress, and retain host custody during the change.

A receiver can sometimes change implementation before reading its next message. Give `QueuedReplacement.distinguish` the two endpoints and any known prefix of each incoming FIFO, listed oldest first. It returns `none` exactly when every permitted sequence of committed ports observes the same current action or return, peer offer, owned resources and session state. Otherwise it returns a sequence that distinguishes the roles. A receive uses evidence only from its own sender. Both installations still perform the receive, even when its value is already known.

This open-role check permits arbitrary future inputs behind the known prefixes. More information at the same cut preserves a successful check. If each changed role passes, the whole room can take exactly the same future turns at its existing capacities. After each prefix, its FIFO contents and observed roles agree. A particular wired peer can further restrict the available inputs. The host must supply authentic prefixes and retain the queues and their ownership across installation. [Decision and composition proof](../Proof/QueuedReplacement.lean) · [Two referee policies](../examples/lobby/testdata/revision/queued.lean)

A rejected check has a witness in a bounded room. Koto constructs a source-checked test program for each peer. It consumes outgoing values and supplies missing inputs as the role asks for them. Both candidates can run the same schedule up to a point where their observed states differ. For a finite collection of published FIFO words, passing the open check is equivalent to agreement in every such room. This compares continuations from the supplied cut. A fixed application's peers can rule out inputs that the constructed peers can send. [Construction and contextual characterization](../Proof/QueuedContexts.lean)

The witness also tells the host which further reports could matter. Compare its incoming values with each sender's actual FIFO in order. To exclude that witness, one sender must report through its first differing entry. A word that ends before the first difference can still occur. `alternatives` computes the sender and minimum prefix length for each option. A collection of reports suffices exactly when it excludes every word that distinguishes the original roles. [Report characterization](../Proof/QueuedReports.lean)

`Collection.collect` derives a sequence of disclosures for a finite snapshot. Start with the prefix lengths already known. For each distinguishing word, the senders that occur in it can offer their first disagreements. Accept one offer and reveal the new suffix. If no sender can rule out the word, it remains possible even with the whole snapshot known. Every choice of offered suffix terminates with the same safety decision. Each disclosed queue entry is counted once. The choice of sender can change how many entries are needed. Query messages and acknowledgments have their own transport costs. [Report collection and cost](../Proof/ReportCollection.lean)

### Resizing the queues of a running room

With the roles fixed, `koto link -resize cut.json network.json` checks which queue sizes preserve every remaining sequence of committed turns and every stopped state, including a deadlock and the values still in transit. The cut file gives the old capacities and the number of turns each role has committed since entry. For example, this cut places the sender just after its third turn and the reader just after its first.

```json
{
  "format": "koto/fifo-cut/1",
  "default_slots": 1,
  "routes": [{"sender": "sender", "recipient": "reader", "slots": 2}],
  "positions": {"sender": 3, "reader": 1}
}
```

Each successful send, receive, or local action such as close or release counts as one turn. A blocked poll leaves the count unchanged. An omitted role starts at zero. An omitted route uses `default_slots`, which defaults to zero. The linker replays the selected positions under the old widths and rejects a cut that the roles could never reach together.

For each route, the report gives the ordered `queued` values, the installed `old_slots`, and the least safe `minimum_slots`. If `fixed` is true, the route must keep its old width. Otherwise any width at or above the minimum works. Choices satisfying these conditions can be installed together. The host must match the named roles, their positions, their installed widths, and the queued values before applying the report.

To find the bounds, the linker delays one receiver at a time. Other roles advance until only that receiver can move or the room has stopped. While the receiver waits, each incoming queue can only grow. Every reachable depth can be matched or exceeded on this schedule. If a sender is held at a full queue, that same send can still be observed waiting on the schedule. This gives both bounds. A queue filled by its sender's *last* send may grow safely. A queue holding back the sender's *next* send cannot grow without enabling a new commitment.

Add `-emit-lean` to export the certificate. It replays one remaining schedule per receiver and proves `everyResize` for every proposed assignment of capacities. The schedules and proof are used during checking. A host that moves a live queue still has to transfer its outstanding values in order. [Receiver schedules](../Proof/LiveCapacity.lean) · [Certificate checker](../Proof/ResizeCheck.lean)

### Resizing from progress reports

A worker may receive one desk's progress before another's. To ask when those reports justify a particular change, add a `proposed` layout to the cut file. For example, this requests one slot per route in a room that started with five.

```json
{"format":"koto/fifo-cut/1","default_slots":5,"proposed":{"default_slots":1}}
```

Both layouts use the same `default_slots` and `routes` fields. The proposal specifies the new widths in full. A missing default is zero. The linker's `authorization` object gives the proposed slots in route order and the maximum reachable turn counts in participant order. To use its `requirements`, meet at least one threshold in each inner list. For example, the alternatives `{"role":1,"position":1}` and `{"role":8,"position":4}` in one list mean that either report satisfies that requirement. An empty outer list permits the change immediately. An empty inner list means that progress reports can never authorize this change.

Use committed counts from the same room under the original layout. A report remains a lower bound as its sender advances. When the test passes, every current state compatible with the reports admits the change. If it fails, some compatible execution would change behavior or overflow a queue. The host still needs exclusive custody of the actual queues and must move their current contents in order. A desk may already have received a ballot since it sent its report. Collecting the counts, comparing them with the thresholds, and moving the outstanding values are costs of the handoff. [Guard theorem](../Proof/ReportGuard.lean) · [Ballot ring](../examples/lobby/README.md#moving-a-queue-slot)

### Choosing a width after the reports arrive

Add `"monitor": true` to the cut to leave the choice of width open. It can accompany a fixed proposal. For example, a host with five slots per route can request just the monitor.

```json
{"format":"koto/fifo-cut/1","default_slots":5,"monitor":true}
```

Use committed counts from the named participants in this room. A missing report can contribute zero. Each count must lie between zero and its entry in `monitor.maximum_positions`. Reports may arrive at different times. For each route, two checks determine whether the requested width is safe.

1. For width `k`, look up index `k` in `depth_requirements`. If the entry exists, meet at least one of its thresholds. An index beyond the end already has enough space for every queue the roles can reach.
2. For a width above the installed width, also check `growth_requirement`. A `null` value permits growth immediately. A list requires at least one listed threshold to be met. An empty list can never be satisfied.

In the eight-desk ballot, desk 1 sends five votes and then receives five from desk 0. At eight committed turns it has received three votes, so the queue may still need two slots. Its ninth turn guarantees that one slot suffices, even if the report arrives late. A host can move that queue before hearing from the other desks. The table has a depth entry for each slot that reachable messages can occupy. A billion-slot queue that can hold only two reachable messages needs two depth entries. [Monitor and width proof](../Proof/CapacityMonitor.lean)

Each lane can use its own earlier reports. The installation proof allows committed turns between any two changes. During a physical move, the host must take custody of the affected lane, preserve its current FIFO word in order, and publish the replacement before polling that lane again. Desks using other lanes can continue playing. [Installation theorem](../Proof/LiveInstallation.lean) · [Transfer example](../examples/lobby/testdata/ballots/transfer.lean)

To check a delivered report, regenerate it from the same cut and participant sources and compare the bytes. To inspect the separately replayable Lean certificate, use the same inputs with `-emit-lean`. Its `monitorMatches` theorem checks the published table, and `oneWidth` establishes the test for one lane and width. Run the Lean commands from the matching Koto checkout.

```sh
koto link -resize cut.json network.json > expected.json
cmp expected.json delivered.json
koto link -resize cut.json -emit-lean network.json > Monitor.lean
lake build Proof
lake env lean -DwarningAsError=true Monitor.lean
```

## Cost and execution boundary

Each send or receive consumes one entry in the acting endpoint's peer list. A rendezvous consumes two entries in one step. With a FIFO, the sender uses its entry when it enqueues the value. The receiver uses its entry when it removes that value. When every role has returned and the queues started and ended empty, the initial peer lists contain exactly two entries per delivered payload. Close and release consume no entries.

The certificate and the global schedule run during checking. Compiled participants call their bound Go host directly. The application supplies message delivery, exclusive polling and the correspondence of host actions to commitments. The theorem counts logical deliveries. Network bytes, goroutine placement, allocations, latency, retransmissions and failures depend on the concrete host.

The multiplayer lobby exercises both delivery modes with compiled endpoints, two different vote outcomes and live worker handoff. Both models cover finite endpoint programs. Liveness for unbounded asynchronous execution, arbitrary protocol upgrades and correctness of a concrete host each require further evidence. [Multiplayer lobby](../examples/lobby/README.md)
