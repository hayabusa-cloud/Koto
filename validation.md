# Standalone Acceptance

Run these commands from the repository root with Go 1.27 or newer. Choose the check that covers your change.

| What changed? | What to run |
| --- | --- |
| Documentation or formatting | [Static check](#static-check) — `GOWORK=off go run ./cmd/koto-validate -static` |
| Proofs in progress | [Replay the supporting proofs](#replay-the-supporting-proofs) — `GOWORK=off go run ./cmd/koto-validate -proofs` |
| Saved Go examples | [Check or refresh a saved example](#refresh-a-saved-go-example) with the compiler from the same checkout. |
| Go dependencies or bundled sources | [Check the Go modules](#check-the-go-modules) — `bash examples/check-modules.sh` |
| Compiler, proofs or distribution | [Full acceptance](#full-acceptance) — `GOWORK=off go run ./cmd/koto-validate -timeout 2h` |
| Multiplayer host or transport | [Include the lobby](#multiplayer-host) by adding `-lobby`, `-lobby=tcp` or `-lobby=sess` to full acceptance. |
| A particular runtime behavior | Run the [focused checks](#running-acceptance) below to inspect a single scenario. |
| A recurring role bound to Go I/O | [Check the gate](examples/framed/README.md#compile-and-run-the-gate) against its compiled graph and run three visits over TCP. |

Static checks need no Lean installation. Full acceptance requires the [pinned Lean toolchain](lean-toolchain), a native Go target with race detection and a C compiler. By default, all subprocesses share a [two-hour budget](#options-and-environment). [Troubleshooting](#troubleshooting)

## Check the Go modules

The [compiler](go.mod), [framed sender](examples/framed/go.mod) and [lobby](examples/lobby/go.mod) each select their own dependencies. A shared Go workspace can change those versions. Run the [module check](examples/check-modules.sh) from the repository root on Linux.

```sh
bash examples/check-modules.sh
```

The script disables workspace mode, runs `go mod tidy -diff` and `go mod verify` in each module, and generates a fresh copy of the lobby dependencies in a temporary directory. It compares `modules.txt` and every Go and assembly source with the bundled copy, including files for other architectures. The first run needs access to a Go module proxy unless the dependencies are already cached.

## Executable release contract

| Surface | What Lean checks | What the host or toolchain supplies |
|---|---|---|
| [Recurring roles](realization/roles.md) | Normalized turn contracts, reentry invariants, the exact set of safe resume rows and preservation of a linked period across local changes. | Nominal schemas and their bit representation, route inference, host commitments and custody. [Live series](examples/penalty-kick/series/play.mjs) · [Cross-target demo](examples/beacon/README.md) |
| [Recorded roles](realization/roles.md#combine-independent-recordings) | A common history or a refusal, the exact FIFO capacity threshold, pending bits and per-role ownership. For a [measured slot](realization/execution.md#one-measured-frame-slot), reconstruction of each loan and its terminal. | Nominal messages and their field layout, actual peer identities and faithful polls and provider counters. |
| [Staged execution](correspondence.md#from-a-source-argument-to-a-running-endpoint) | Preservation, progress, reconstruction across worker changes and exact dispatch reads for admitted prefixes. | Slot kinds, complete event reporting, continuous custody and the same loan assignment at replacement. |
| Finite sequencing (`F_seq`) | Typed send, receive, close and release, the exact residual and lowering, and an additive logical action cost. | Go identifier validation, the target compiler and the meaning of each host commitment. [Compiler contract](compiler.md#evidence-and-trust-boundary) |
| Finite branching (`F_branch`) | All-arm source typing, Boolean specialization, runs under the same replies, exact branch returns and [instruction count bounds](examples/branching/README.md#portable-image). | The independent reader checks the encoding. The host supplies the observed replies and preserves uncommitted work. [Branch correspondence](realization/branching.md#control-graph-and-proofs) |
| [Finite protocols](realization/ports.md#replay-the-peer-assignments) | Rank bounds, ordered peers, [peer codes and exchange numbers](realization/ports.md#bind-a-custom-transport) at both ends, [output indices](realization/ports.md#run-a-role-inside-a-go-service) at the sender, token locations at each prefix and conditional poll bounds. Replay checks the manifest and endpoint files. | Source elaboration, schema fingerprints, stable inputs and faithful delivery to the designated peer. [Address tests](internal/link/ports_test.go) |
| [Local decisions](realization/ports.md#choose-from-one-observation) | The least common answer at every tag, its use at each send and return, and agreement with the linked plan and compact register layout. | The author supplies the possible cases. The frontend resolves names and groups the rows. [Substitution tests](internal/lang/protocol_choice_test.go) and [linked replay](internal/link/port_cut_test.go) |
| [Conflicting rows](realization/ports.md#when-the-player-knows-too-little) | [For any finite answer type](examples/ports/Conflict.lean), the selected rows exclude every rank and each is necessary within the group. | The frontend maps positions and constructor names to the normalized rows. [The tests](internal/lang/protocol_choice_test.go) check all 343 triples of nonempty subsets of three answers. |
| [Native buffer transfer](examples/framed/README.md#follow-a-buffer-across-a-handoff) | Transfer addresses, loan clearance and [physical accounting](examples/framed/flow.lean) for a player and a [table with overlapping sends](examples/framed/README.md#two-connections-one-award). The [route checks](examples/framed/testdata/physical/routes.lean) cover both completion orders for a target and its cancellation, token reuse and the return of connection capacity. | Run `sh examples/framed/transfer.sh` on Linux with io_uring and loopback. The host supplies serialized access, correct peer bindings, truthful completion records and ordered delivery. |
| [Route changes](realization/ports.md#change-routes-with-a-reply-in-flight) | Erasure, reconstruction of the logical view, transfer of future calls, single consumption, persistent loan retirement and [exact copy capacity](Proof/TransportCapacity.lean). The [replay tests](internal/link/transport_test.go) check dropped and delayed replies at a partial cut. | The host authenticates the session, preserves retry data, retains the named owners and reports every attempt. Run [both seat orders](examples/framed/README.md#retry-an-award-on-a-new-route) with `sh examples/framed/award.sh`. |
| [Local protocol histories](realization/ports.md#replay-one-participant) | Input bytes, classified events, loans and optional retry credit. The [replay test](cmd/koto/trace_test.go) changes both the history and its embedded copy to test agreement with the checked run. | The frontend supplies the normalized program and slot names. The host reports events faithfully. |
| [Report updates](realization/ports.md#derive-a-handoff-table) | Alternate runs, exact tag and packet budgets, delivery after cell reuse and the [least repair](examples/ports/testdata/Repair.lean) after a transport change. The [replay test](cmd/koto/updates_test.go) changes the third input independently and together with its embedded bytes. | Complete population, surviving values, matching tables, truthful acknowledgments, intact repairs and owner custody. The [client script](examples/ports/clients.sh) tests the compiled offers, three bindings and a switch from TCP to a session queue. |
| [Joint handoff](examples/ports/handoff.md) | Kernel checks of the [original two-port optimum](examples/ports/testdata/Triangle.lean) and the [decoder for fresh and delayed messages](examples/ports/testdata/InFlight.lean). [Generated clients](examples/ports/clients.sh) compare local saves, delivery, feasibility, minimum range and least information with exhaustive enumeration across 22 populations. The [CLI test](cmd/koto/handoff_test.go) changes a pending number and its embedded copy. | The host lists every fresh turn, supplies the possible delayed arrivals or their [ordered history](examples/ports/handoff.md#which-replies-can-still-arrive), preserves label meanings and agrees on the cut and tables. The Go test queues old bytes on TCP and sends fresh replies through a session queue. The allocation check covers local computation on the original population. |
| [Retirement reports](examples/ports/handoff.md#which-replies-can-still-arrive) | [Lean](Proof/PortReceiptReplay.lean) checks exactly which old sends can survive a legal replay and proves a consistent history admits a certificate with one pair per report. The [enumerator](internal/trace/receipts/receipts_test.go) explores all 97,656 histories of length zero through seven over two sends and three retirement masks. The CLI tests change the proof order and a pinned number independently. | Reports must retire distinct earlier sends irreversibly. A local buffer release alone gives no such assurance. |
| [Live monitor](examples/ports/handoff.md#follow-replies-after-the-cut) | The [CLI test](cmd/koto/handoff_test.go) checks the Go digest and rejects a corrupt split. The [generated monitor test](cmd/koto/testdata/monitor_test.go) follows every hidden choice through seven events from empty and five from the checkpoint, stopping at the first impossible prefix. It compares whole tables after counted and repeated steps on both menus and checks duplicate entries, uncovered turns, word limits and allocations. [Worker tests](examples/ports/testdata/handoff_test.go) compare two observers as old replies arrive. | [Lean](Proof/PortMonitor.lean) checks the schedule and arbitrary finite continuations over the declared menu. [Batch proofs](Proof/PortBatch.lean) cover repeated events, stable input rows and regrouping uninterrupted retirements. Rendering, word arithmetic, transport facts and continuity of the observation point remain host or implementation obligations. |
| [Adding reports](examples/ports/handoff.md#change-the-reports-while-replies-are-in-flight) | [Exact conversion](Proof/PortExtension.lean) preserves the table and every later observation. The [grouped case](Proof/PortGroups.lean) decides total conversion. The [CLI tests](cmd/koto/handoff_test.go) check both Boolean answers, compare [fixed reads](cmd/koto/testdata/balance_test.go) with replay through six events, retry a [refused conversion](cmd/koto/testdata/crossing_test.go) and distinguish [two possible histories](cmd/koto/testdata/survivor_test.go) with the same old table. The [scan criterion](Proof/PortRecovery.lean) applies to component schedules. [Generated tests](cmd/koto/testdata/monitor_test.go) compare accepted conversions with replay through five events from empty and from the checkpoint, including refusal, retry and allocation checks. The [packing test](cmd/koto/testdata/packing_test.go) checks 256 populations and retires one of five replies after a change. The CLI rejects an incomplete conversion. | Switch between events, preserve report numbers and keep the old monitor on refusal. The check can decline a recoverable state. |
| [Linked histories](realization/ports.md#check-a-running-game) | Agreement with the linked calls, reachable positions, outstanding deliveries, ticket custody and remaining poll credit. The [prefix test](internal/link/port_cut_test.go) checks all 88 pairs of stopping points, including each unfinished role's missing producers, blocking loans and retry balance at every reachable pair. | Each host must report its own observations and loans faithfully. The ordering proof assumes no queue capacity limit. Physical completion and future service remain host obligations. |
| [Parallel calls](realization/ports.md#how-far-can-play-continue) | Earliest rounds for the linked suffix under the recorded loans. The [schedule test](internal/link/port_rounds_test.go) compares every reachable pair with independent exploration and follows a delayed delegation across three roles. Tag and manual CI runs also [replay eight matches](realization/ports.md#play-eight-matches) on generated Go workers. | At most one successful call per role per round, with no new owner events between checks. Producers must finish before their consumers' round. |
| Typed joins | Both arms supply the continuation's scalar values and owned resources. Reuse of a continuation preserves the operations on each path, including the identity and order of releases. | The physical binding must identify the corresponding owners. [Join rules](realization/branching.md#passing-arguments-to-a-common-continuation) |
| Portable endpoint (`.kir`) | The independent reader checks the file, its graph and its correspondence to the encoded source. A different graph can implement the same source. | Replay assumes a trusted certificate, the matching proof library and correct evaluation of the reader. [Artifact replay](realization/endpoint-ir.md#export-and-replay) |
| Direct Go and five host-driven targets | Direct Go checks calls recovered from the emitted code against the source. Projection checks offered operations and next addresses and reproduces each selected artifact. | Go, C++17, C#, TypeScript and WebAssembly execute through their own compilers or engines. Native probes exercise their entry points. [Target contract](realization/endpoint-ir.md#project-to-a-host-driven-target) |

For one framed sender, Lean follows the accepted receipt across worker handoffs and an arbitrary finite sequence of release polls. The first matching, settled record lets the sender return its buffer. The example supplies an independent proof export and a Linux execution. [Framed send](examples/framed/README.md) · [Broader calculus obligations](metatheory/properties.md)

The [recurring exchange](examples/framed/README.md#generate-both-sides-of-round) runs both generated participants over framed and stream connections. Its [provider check](realization/lifetime.md#derive-the-inventory-from-the-provider) derives the outstanding sends from queue operations. The loopback tests compare direct and generated control and check block returns separately from receipt charges.

The [native table](examples/framed/README.md#generate-the-table-and-both-players) checks generated commands against direct Go and kills a worker before and after send admission. A successor recovers the unresolved poll at the original owner. The [service test](examples/framed/testdata/native/service_test.go) rotates grants after each poll. The [inventory test](examples/framed/testdata/native/owner_test.go) exercises every subset of the two retries and checks the live receipt charges before and after release.

Tag and manual CI runs also [regroup 64 players](examples/framed/README.md#regroup-64-players) across generated processes. The tree proof covers all finite groupings with the same seat order under the stated readiness and merge costs. The [launcher](examples/framed/testdata/award/tree.mjs) tests equal totals with different host limits, rejects a split that leaves no room for the table and checks the selected assignment before launch. It partitions local processes by budget. Physical host isolation, transport behavior and address assignment remain deployment assumptions.

The same runs [change routes during a round](examples/framed/README.md#change-routes-with-an-award-in-flight) on both native providers. The generated Go table sends an award before worker replacement. The original owner dispatches its completion after the north group receives the award. The [replay](examples/framed/testdata/physical/Live.lean) checks the surviving loan, the actual table inputs, all 127 results and the 125 remaining protocol sends. The two table links use loopback. The portable endpoints exchange ranks in memory.

The [client](examples/framed/testdata/award/regroup.mjs) also changes the tree after three private bids and again after eight players finish. Each time it proposes two trees with the same roster and winner. Only one preserves every completed exchange. The [phase replay](examples/framed/testdata/physical/LiveProgress.lean) checks the positions against the observed history, including a delivery order that differs from the tree traversal. It checks the actual remaining sends against the derived schedule. This relies on atomic private exchanges, a fixed roster and faithful reports of the generated endpoints’ positions.

To [replay a saved round](examples/framed/README.md#replay-a-saved-round), use the matching checkout and a trusted recording. Both providers have the same logical roles, but each Lean `Lineup` module embeds a different Go program. The [driver](examples/framed/regroup.sh) builds the two sets of imports separately and checks each recorded execution against its own table and the shared manifest. The summary for each provider reports counts from the checked histories. Recordings that start after bidding support only the table, route, reply and settlement checks. Replay assumes faithful event capture.

## Running acceptance

The scripts that invoke `koto` directly expect the [CLI](README.md#installation) on `PATH`. Choose the behavior you want to inspect.

| Area | Focused runs |
| --- | --- |
| Rooms and participants | [Membership changes](#membership-changes) · [Multiplayer host](#multiplayer-host) |
| Delivery and resource limits | [Queue capacity](#queue-capacity) · [Delivery and copy capacity](#delivery-and-copy-capacity) |
| Worker changes | [Scoreboard history](#scoreboard-history) · [Receipt matching](#receipt-matching-at-a-handoff) · [Live replacements](#live-replacements) |
| Ordering | [Regional reports and changes of order](#regional-reports-and-changes-of-order) |
| Protocol benchmarks | [Certificate generation](#protocol-certificate-generation) · [History replay](#protocol-history-replay) |
| Generated code and proofs | [Native targets](#native-targets) · [Replay the supporting proofs](#replay-the-supporting-proofs) |

### Membership changes

The [discovery tests](realization/discovery.md) compare small rosters with individual assignments. They enumerate every choice of waits between two withdrawals and two publications, then check the order in which changes become visible.

```sh
KOTO_REQUIRE_LEAN=1 go test -timeout 30m -count=1 -run 'Test(Discovery|Handoff|Rollout)' ./internal/link ./cmd/koto
sh examples/gallery/play.sh
```

- **Which change can happen next?** The tests compare every ordered subset of four distinct events with direct checks at each prefix. For each legal log, they try every pending event and compare the accepted extensions with [the enabled list](realization/discovery.md#what-can-the-host-do-next). Lean must reject an already visible change on that list.
- **Can a new plan drop all waits?** For each intermediate roster the tests enumerate all remaining subsets and compare the possible assignments with [one replay of pending publications](realization/discovery.md#can-the-host-drop-the-remaining-waits). Lean must reject a certificate that substitutes the current roster for a different replay result.
- **Does the proof describe this log?** The tests alter proofs and input bytes. In the [file replay](realization/discovery.md#replay-the-log-in-lean), they replace a file and its embedded bytes together. Lean must reject both a different legal log of the same length and a changed departure rule.
- **Can several rules run together?** The [rollout tests](internal/link/discovery_rollout_test.go) enumerate histories authorized one event at a time by pairs of rules, including a leave that publishes a spare. They check every returned conflict against the actual competing assignments. A separate three-rule example passes every pairwise test but fails as a family. The [CLI tests](cmd/koto/discovery_rollout_test.go) exercise both verdicts and require rejection of an extra release condition and a substituted family.
- **Can a publisher switch rules?** The tests withhold one notice at a time and compare the changes in individual permissions with the [derived routes](realization/discovery.md#which-notices-must-reach-a-publisher). Lean must reject deletion of a route even when the combined guard is unchanged. The gallery checks every pair of snapshot cuts and subscription starts at positions 0, 1 and 2 for two departures. It tries every placement of the departures, including absence, and checks that a gap can delay admission while an overlap preserves both answers.
- **When can a replacement publish?** The [gallery tests](examples/gallery/testdata/publication_test.go) compare delayed and fresh replies for 4,096 histories of six withdrawals. Separate sessions exercise empty and full words, identical counts from different moves, publication during transfer and reuse of a retired binding. The allocation check covers merging, counting and accepting a reply. It excludes session setup and message transport.
- **Can the host choose a room after the reply arrives?** The [shared reply test](examples/gallery/testdata/shared_test.go) exercises all 1,215 pairs of observer and owner views with inclusion on the selected row. It compares the decoder with each room's individual plan answers and measures allocations for packing and checking a reply. The gallery script imports the emitted rollout in [Lean](examples/gallery/Shared.lean), checks the 16-label bound and compares the 32 native outputs with the proved encoder.
- **How small can a shared reply be?** The [linker tests](internal/link/discovery_receipts_test.go) check all 343 assignments of nonempty audiences to three withdrawals across three publishers with all eight choices of eligible sources. They enumerate actual reports, containing histories and snapshot subsets to price partitions independently of the grouped search. The [proof tests](cmd/koto/discovery_rollout_test.go) remove a group, merge incompatible labels, truncate the lower witness and exchange two snapshot sources with the same audience.
- **When does a label expire?** The [gallery](examples/gallery/testdata/receipts_test.go) checks each label against every possible future report on the fixed coordinates. It compares all 32 sender outputs with [Lean](examples/gallery/Derived.lean) for each of eight tables. The [irregular rollout](examples/gallery/Gap.lean) needs 26 labels even though at most 25 reports are pairwise distinguishable.
- **Can the owner choose a snapshot later?** The gallery compares the missing notices and each eligible snapshot with the individual plan decisions. The [session test](examples/gallery/testdata/shared_test.go) moves four observers with one snapshot and two replies. The [word proof](examples/gallery/Admission.lean) covers key selection, missing notices and the coverage test. The allocation check covers encoding, one notice and a comparison after setup.
- **Does an old reply still suffice?** The [recheck test](examples/gallery/testdata/recheck_test.go) sends labels from six tables into two plan families. It compares all four results, the least refresh and the confirmation question with direct replay for every room, local view and subset supplied. One original table omits Aster entirely. [Lean](examples/gallery/Shared.lean) replays five native decisions and requests, including a joint observation by two rooms. The session test exercises both answers to Court's question and rejects a second installation and publication. The allocation measurement covers classification with prepared masks.
- **Can several publishers share one later answer?** The [linker tests](internal/link/discovery_receipts_test.go) independently compute the minimum with at most two reports per label for all 343 layouts and eight snapshot choices. The [certificate test](cmd/koto/discovery_rollout_test.go) changes the second key while keeping the original labels intact. The gallery compares all 32 bits with Lean for each of two tables. Its [session test](examples/gallery/testdata/followup_test.go) switches Court or Deck on the same label and checks that each room publishes once. The allocation measurement covers encoding and key recovery.
- **Can two rooms share one answer?** The [placement test](examples/gallery/testdata/placement_test.go) tries both placements for all 1,024 pairs from two checked tables. [Lean](examples/gallery/Placement.lean) recomputes every joint message and bit. In two sessions the same first message leads to opposite handoffs. Each room must publish once. The allocation check covers packing and recovery after setup.
- **Which observer should keep the answer?** The gallery checks all 4,096 triples of independent reports. [Lean](examples/gallery/Observers.lean) checks the selection rule for any finite roster. The [package tests](receipt/receipt_test.go) exercise ties, unequal report counts and products larger than a word.
- **Can the host enforce the order?** The gallery script compiles the visitor and guide, runs both departure orders and replays the visible changes and native host polls. For up to 64 distinct notices, the [gallery proof](examples/gallery/Admission.lean) characterizes exactly the orders possible with truthful local reports and a single 64-bit state word. The native test exercises overlapping alternatives, stale, duplicate and reordered notices and checks allocations in the update loop.

### Queue capacity

The [relay](realization/roles.md#when-everyone-sends-first) compares three minimal queue layouts and one stalled layout against generated Go machines and WebAssembly images. The Node.js run changes capacity during play. The shell script exercises the Go hosts on session queues.

```sh
node examples/relay/play.mjs
sh examples/relay/sessions.sh
KOTO_REQUIRE_LEAN=1 go test -count=1 -run '^TestRecurringFIFO$' ./internal/link
KOTO_REQUIRE_LEAN=1 go test -count=1 -run '^TestPool' ./internal/link
```

The FIFO test checks the [baton proof](examples/relay/testdata/Baton.lean) against the generated certificate. It explores every reachable position for one to three turns with zero to three slots per route. Lean must reject changes to a peer, direction or capacity.

The shared pool tests compare progress with exhaustive schedules. The Go driver exercises three decisions a host makes while a participant is paused.

| Scenario | What the host needs | What the driver checks |
| --- | --- | --- |
| [Gates](realization/roles.md#when-a-player-pauses) | A local plan names the queue, direction and admission test for each bit. | Across 300 pauses, the host checks phases, depths and spare slots at each installation. A pending send at the old queue width succeeds when retried after the worker grants the spare. |
| [Detour](realization/roles.md#when-one-queue-is-insufficient) | When the depth of the queue to Cy leaves the decision open, Ada checks whether her queue to Bo is empty. | The driver runs 300 pauses. The linker tests check the rule at every cut and reject changes to the route or threshold interval. |
| [Finals](realization/roles.md#one-comparison-for-several-players) | With six slots the rule compares one depth. With seven, it compares a sum of two depths. | The driver runs 300 pauses for each budget. Across the two budgets it installs the rule at five different cuts and checks every mark delivered to Board. |

A separate [ring test](internal/link/pool_test.go) checks two capacities. With five slots, a player needs the worker’s spare count. With six slots, a comparison on the incoming queue suffices.

The tests recompute total occupancy for every proposed send. For each enabled move they compare the rendered plan with the graph’s change in depth, advance in phase and withheld keys. Lean must reject a missing parent, a cycle in the discovery tree, a wrong actor or row offset, and edits to the graph, admission rule or least threshold.

Every withheld move needs a reachable example where it loses progress. Replacing that example with an optimal or disabled move at the same local observation must fail. Replay must also reject a missing permission, a changed route or a losing move with a different spare count. The tests cover a budget for which no sum works and a prefix where the exact depth suffices but a comparison fails.

### Scoreboard history

Full acceptance checks the [memory bound for a pending change and the tracking invariant](examples/penalty-kick/series/Memory.lean). To reproduce the [scoreboard experiment](realization/role-memory.md) separately, run the following with Node.js and `koto` on `PATH`.

```sh
lake build Proof.Audit
lake env lean -DwarningAsError=true examples/penalty-kick/series/Memory.lean
node examples/penalty-kick/series/memory.mjs
```

The driver checks all 32 poll transitions across the eight reachable cells of the [history table](realization/roles.md#move-to-the-state-reached-by-this-match). Both WebAssembly keepers must offer the same action, and the table must recover the exact score keeper address after every poll. The driver then exercises three cancellation policies. The [CLI test](cmd/koto/history_test.go) separately changes a successor tag in a proof and checks that Lean rejects it.

Run `node examples/penalty-kick/series/play.mjs` to check [address recovery](realization/roles.md#recover-the-compact-address) during live changes. Before the match, the driver checks that two offers distinguish the compact addresses. At each reachable address of either replacement, it checks the current offer and both possible replies. Applying the return table before or after a committed poll must lead to the same compact address. A blocked poll must preserve the installed address. The driver then plays 400 kicks using the return tables and one score bit.

### Protocol certificate generation

The [player benchmark](internal/lang/protocol_test.go) repeats the [turn exchange](examples/ports/player.koto) 1, 32 or 128 times. Each turn uses a fresh frame and the same message types. One iteration reads the source from memory, checks the protocol and generates the Lean certificate text. It excludes Lean execution and network I/O.

```sh
GOWORK=off go test -run '^$' -bench '^BenchmarkProtocolCertificate$' -benchmem -benchtime=200ms -count=10 -cpu=1 -timeout 300s ./internal/lang
```

Compare time and allocated bytes per operation at the same turn count, Go version and CPU settings. To see how costs grow, divide each measurement by the number of turns.

### Protocol history replay

The [replay benchmark](internal/trace/port_test.go) follows one buffer through successive generations of a request token. Each request reports a result and a cancellation. The last completion has `more: true`, so the next worker can close the session but must wait before releasing the buffer.

```sh
GOWORK=off go test -run '^$' -bench '^BenchmarkPortReplay$' -benchmem -benchtime=200ms -count=10 -cpu=1 -timeout 300s ./internal/trace
```

Each iteration checks one participant’s decoded history and prepares its part of the Lean certificate. JSON parsing, Lean execution and network I/O are outside the measurement. Compare allocated bytes per generation at 32, 256 and 2,048 generations using the same Go version and CPU settings.

### Worker handoff

The [handoff benchmark](internal/trace/cutover_test.go) checks the same [nine physical events](examples/execution/cutover.json) twice. The `handoff` case also replays the worker schedule, including stale tickets and releases blocked by outstanding loans. The `physical` case omits only that schedule.

```sh
GOWORK=off go test -run '^$' -bench '^BenchmarkCutoverReplay$' -benchmem -benchtime=200ms -count=10 -cpu=1 -timeout 300s ./internal/trace
```

Each iteration decodes the recording, checks the endpoint and generates the Lean certificate. Compare time and allocated bytes per replay with the same Go version and CPU settings. The measurement excludes file reads, Lean execution and network I/O.

### Compiling permission checks

The [issuer benchmark](internal/refine/issuer_test.go) checks two groups of grants for the same request. One version tests both groups inline. The other names each group before testing it. Both yield one [borrowing route](realization/admission.md#deriving-routes-from-a-go-issuer).

```sh
GOWORK=off go test -run '^$' -bench '^BenchmarkReadIssuer$' -benchmem -benchtime=200ms -count=10 -cpu=1 -timeout 120s ./internal/refine
```

Compare time and allocated bytes at 32, 256 and 1,024 sites per group with the same Go version and CPU settings. Each iteration parses and type-checks the Go issuer, compiles its conditions and derives the route. It excludes file reads, Lean execution and network I/O.

### Replaying permissions before release

In the [admission benchmark](internal/trace/admission_test.go), a request needs grants from both East and West to borrow a buffer. East grants odd generations of one token and West grants even generations. Once both sites report, the checker must rule out every possible match before it can [approve the release](realization/admission.md#checking-a-host-trace).

```sh
GOWORK=off go test -run '^$' -bench '^BenchmarkAdmissionReplay$' -benchmem -benchtime=250ms -count=10 -cpu=1 -timeout 300s ./internal/trace
```

Each iteration decodes the binding and trace, checks the grants and release, and prepares the Lean certificate. Compare time and allocated bytes per trace at 32, 256 and 2,048 grants per site on the same machine and Go version. The measurement excludes Lean execution and network I/O.

### Receipt matching at a handoff

The [matcher](internal/trace/receipts/receipts.go) assigns each receipt to a distinct earlier send and finds which sends could still arrive. The [benchmarks](internal/trace/receipts/receipts_test.go) exercise four histories. Shared receipts can name either of two classes. Distinct receipts each name their own class. In a chain, the last receipt forces every earlier receipt to move to a different send. The sparse case uses 64 classes from a catalog of 4,096.

```sh
GOWORK=off go test -race -count=1 -timeout 120s ./internal/trace/receipts
GOWORK=off go test -run '^$' -bench '^BenchmarkDerive' -benchmem -benchtime=200ms -count=10 -cpu=1 -timeout 120s ./internal/trace/receipts
```

Compare the same workload and size under the same Go toolchain and CPU settings. Each operation derives one witness from an already decoded history. The measurements exclude Lean replay, code generation and the live monitor’s `Step` method.

### Native targets

Select the installed toolchains by extension. To run all five, use Go, a C++17 compiler, a .NET SDK and a version of Node.js that supports TypeScript type stripping and WebAssembly.

```sh
GOWORK=off KOTO_NATIVE_TARGETS=go,hpp,cs,ts,wasm go test -count=1 -timeout 90m ./examples/targets
```

The [endpoint probes](examples/targets/target_test.go) visit every address in the Boolean echo, the [trap room](examples/branching/trap.koto), a Unit endpoint, a recurring keeper and the dungeon gate. They cover pending replies, both received bits, terminal values, resource indices and invalid addresses. When `tsc` is on `PATH`, the TypeScript probe also checks these programs with `--strict` and `--noUncheckedIndexedAccess`.

The [exit probes](examples/targets/choice_test.go) start from the [same protocol](examples/ports/exit.koto) on each target. With the east exit open, the two rules have only East in common. When it closes, both North and West are allowed. Each probe checks that the program sends North in that case and that the return agrees with the send in both cases.

The [linked probes](examples/targets/choice_test.go) use one three-party lineup for all five targets. They try all nine bid pairs, wrong senders, stale exchange numbers, local actions and malformed replies. The same two Go endpoints run with a [connection](examples/ports/testdata/linked_test.go) and a [mailbox](examples/ports/testdata/exchange_test.go). Both exercise a worker change while a buffer is on loan. The mailbox delivers a transfer before the turn and repeats the turn before acceptance. Run `go test -run 'TestNativeTargets/(linked|pair)' ./examples/targets` with the same environment to select these cases.

With Node.js 24 and `koto` on `PATH`, run `node examples/ports/channels.mjs` for the [message port example](realization/ports.md#bind-a-custom-transport). The south player sends first. The table and both players must still return the north player's award.

The [utility probes](examples/targets/utility_test.go) exercise a closed identity function and a higher-order body that calls one callback twice and leaves a declaration unused. They check return identity, callback order, propagation of fresh answers and a host exit inside the second call. The C++ probe moves an exclusively owned pointer through the sequence.

The [growing-round tests](examples/targets/round_test.go) compare every count from 0 through 23 with direct calls. A WebAssembly binding must work for every count. Moving a call from the increment to the finish preserves round one and changes round zero. The binding check must reject it. The [session handoff](examples/lobby/README.md#resuming-a-growing-review) checks the request trace and value at 192 cuts with stable bindings and at the same cuts after splitting a shared operation.

The [compiler tests](cmd/koto/tooling_test.go) change from four phases to six. They check the three extra values, twelve joint phases and four shared callback slots. They compare the report and module certificates, read back both callback tables and reject a change to the program body, the arity or either certified input.

The [resume tests](cmd/koto/resume_test.go) reject a block that spells the next calls but ends in a different phase. They also check silence and a module whose shared import works at only one of three phases. The route tests reject invalid sites, changes to either certified input and a fixed block when a reachable referee needs the exact reply count. The [native probes](examples/targets/resume_test.go) run one block compiled from the [move policy](examples/lobby/referee/routes.json) under both camera schedules and repeat it on the returned value. With WebAssembly selected, the probes also permute the imports of a six-call module and execute every allowed move at each retained rank.

The [installation check](examples/pure.md#can-the-installed-module-stay) accepts a module with repeated and unused imports after the last fork and rejects the same bytes before it. Its companion rejects changes to any of the three inputs. In the [session lobby](examples/lobby/README.md#choosing-a-referee-at-handoff), Lean replays 384 two-step handoffs from source rounds. With `-lobby=sess` and `wasm` in `KOTO_NATIVE_TARGETS`, the validator also compares the next 18 callbacks and the returned value of each handoff with the [WebAssembly execution](examples/lobby/referee/resume/replay.mjs). It then follows the allowed path to final inspection and reuses the same bytes under the [return policy](examples/lobby/referee/return.json). A separate check exercises the prepared Go report at every cut within one six-call block.

The WebAssembly tests check the original bytes as well as the behavior of the loaded module.

| Input | Expected result |
| --- | --- |
| Two calls exchanged or one import renamed | The engine executes both modules. The decoder reports the changed order in the first and rejects the second import table. |
| One callback bound to two imports | An uncalled import may remain free. Conflicting requests for a repeated slot fail. |
| Five-byte integer fields and metadata before, between and after standard sections | The engine executes the calls. The certificate checks the original file, including metadata. |
| Identity module without an import section | The module returns the caller’s exact reference. Its proof rejects an encoding with an explicit empty import vector. |

### Multiplayer host

Full acceptance checks principal constructor inference and three fifteen-role lobby manifests, including one with half its peers named. It also replays and traces the [saved echo image](realization/endpoint-ir.md) and requires Lean to reject an altered return independently.

To include the [native lobby](examples/lobby/README.md), choose one transport. The validator runs the selected lobby checks within the same time budget as the rest of full acceptance.

```sh
GOWORK=off go run ./cmd/koto-validate -lobby -timeout 2h
```

| Option | Transport | Additional exercise |
| --- | --- | --- |
| `-lobby` or `-lobby=pipe` | Pipes | Compare each worker’s messages and results with the linked room. |
| `-lobby=tcp` | Loopback TCP | Move a table between reading a ballot and writing the [receipt](examples/lobby/README.md#waiting-for-a-receipt). Compare unanimous and split votes with the linked results and count the bytes sent. |
| `-lobby=sess` | [Bounded session queues](examples/lobby/README.md#bounded-session-transport) | Compile both ballot policies and exercise queue resizing and handoff in the [ballot ring](examples/lobby/README.md#moving-a-queue-slot). |

Every transport checks four generated hosts and runs the vendored application under the race detector. With handoff both enabled and disabled, the test compares each role’s wire frames with the Lean predictions. A mixed vote loses each table’s first receive acknowledgment and retries the spent ticket. The test repeats that vote with all four machines installed from portable images, including the referee derived from two ballot handlers and a final release frame.

The validator records every poll in the inferred room with a lost worker reply. The TCP run also records the mixed and unanimous rooms, forcing a yield after each byte. Lean independently reads the [recordings](examples/lobby/README.md#checking-a-recorded-room) and checks the source calls, releases, returns and joint call intervals. The race suite replays the proof for a ballot that spans several polls.

The race suite also replays FIFO certificates for idle rooms, undelivered messages, portable endpoints and the eight-desk ring. The session run includes 32 rooms for each of these scenarios.

1. Start with twelve slots.
2. Resize to eight slots while the deciding votes are in flight.
3. Add one slot to a stopped room and observe the send it enables.
4. Move published votes from forty slots into eight at a successor worker and check every desk’s return.
5. Collect progress reports before handoff. Check the change with empty queues and with deciding ballots still in transit.

The third and fourth scenarios check two reports against the installed roles at the point of change.

### Live replacements

To change endpoint code while votes are in flight, run the scripts below from the repository root with Go 1.27+ and the pinned Lean toolchain. `KOTO_PROOF_TIMEOUT` sets the limit for each fresh certificate build.

```sh
KOTO_PROOF_TIMEOUT=30m sh examples/lobby/revision.sh sess
KOTO_PROOF_TIMEOUT=30m sh examples/lobby/views.sh
KOTO_PROOF_TIMEOUT=30m sh examples/lobby/resize.sh
```

| Script | What to check |
| --- | --- |
| [Pending native release](examples/framed/revision.sh) | With the [framed runtime](examples/framed/README.md#run), move the release to another address and back while the final byte is on loan. Check the ordered changes, blocked polls and settlement in both drain and stop cases. |
| [Role changes](examples/lobby/revision.sh) | Compose two referee moves through a third policy. Check both embedded tables, the refused move, and the return to the original code after both sends. Compile the candidate player. Compare each participant’s messages and return value with the original room under the Go race detector. A report from the player’s sibling permits the player change. |
| [Regional reports](examples/lobby/views.sh) | For the original six images, check reachability of every combination of table votes. Derive the least regional reports for two revisions and test every pattern of eight player votes. |
| [Shared queue guard](examples/lobby/resize.sh) | Compile four ballot roles, check the snapshot guard and derive a three-valued report for [ordered reads](examples/lobby/README.md#can-the-host-skip-the-player-report). |

The queue guard has an independent Go replay. It enumerates legal prefixes and every pair of sample times on each prefix. It compares reachability, growth and retirement with Lean for all 225 combinations of version, sampling rule and count pair. It exercises the generated report at zero, one, two and the largest unsigned width.

### Regional reports and changes of order

The regional script checks all 15 nonempty admission policies at the last table and plays the 768 rounds that require no regional reports. Lean checks the effect of authorized queue changes through the last release. The script also checks new rosters after two or three table exchanges, including the cases where the owner must supply a fresh vote.

For [optional reports](examples/lobby/README.md#who-can-stay-silent), `views.sh` checks all nine role images, compiles the reports for every admission policy and replays both revisions on bounded sessions. The Go test checks each immediate answer and each wait against the admitted player choices. It also checks the original game messages and returns. The proof of arbitrary finite delay runs independently of the session replay.

The same script links the [two roster layouts](examples/lobby/README.md#why-read-table-four-before-table-three). It tests the two-state observer against the original game on all 256 player choices, including 64 with an unused invitation. The [Lean example](examples/lobby/testdata/views/Attendance.lean) checks every legal interleaving and preservation under authorized changes of FIFO capacity. The session test keeps capacities fixed.

The [six-table test](examples/lobby/testdata/views/order_test.go) links thirteen more rooms. It plays each of the 4,096 lineups in the full room, two fixed orders and three live changes of order. For each single change it compares four observer designs on the same votes. The owner can change only future reads between settled polls. The test checks the generated programs, labels, transition tables and [transfer tables](examples/lobby/testdata/views/LiveOrder.lean), then compares the surviving peers’ messages and results with the full room.

Reading table three before table six changes [what the observer needs](examples/lobby/README.md#what-does-one-extra-ordering-rule-cost). The [fixed-order proof](examples/lobby/testdata/views/SixTables.lean) rules out the original combination of two waiting states and three symbols. The host can keep two states by using four symbols, or keep three symbols by using three states.

For [repeated changes](examples/lobby/testdata/views/repeated_test.go), the script checks two price schedules, three initial observers and all 4,096 lineups. The [transfer tables](examples/lobby/testdata/views/OrderTables.lean) have 30 base entries and four alternatives per price schedule. The test checks the length of each row.

- In 24,576 rooms the owner takes every directed edge at each of the three switch points, then makes two more changes before reading again.
- Eight more rooms finish after a short path. With only table six absent, the referee switches from the bit to the modular counter directly or through the four-state counter. With both optional tables absent, the referee switches from the modular counter to either other observer. Each of these rooms must reject.

The proof of [installed changes](examples/lobby/testdata/views/OrderRoom.lean) covers arbitrary finite histories. The session test exercises these particular paths through the generated tables.

### Replay the supporting proofs

Run `GOWORK=off go run ./cmd/koto-validate -proofs` to check the proof library while editing it. In a fresh copy, the validator runs the static checks, confirms the module identity and uses `koto doctor` to check the installed tools. It builds `Proof.Audit` and [checks the imported modules](cmd/koto-validate/Inventory.lean) against the Lean sources in `Proof/`. A file left out of the import graph fails this check even if the audit builds successfully.

Lean reads the imports of every `.lean` file directly in `examples/`. The validator checks dependencies before their users and rejects import cycles. It also requires the [listed entry points](cmd/koto-validate/proofs.go) and checks selected witnesses in subdirectories.

Three examples run with `--run`. The [causal certificate](examples/causal.lean) and [retirement schedule](examples/retirement.lean) programs enumerate finite cases. The [two-site example](examples/facet-run.lean) compares three launch rules with the same placement options.

`PASS proofs` covers this replay. You can run it before [refreshing saved Go examples](#refresh-a-saved-go-example). Run [full acceptance](#full-acceptance) to check the records, Go tests, generated history and target correspondence.

The standalone validator checks the following groups of claims.

- **Participation.** [Which inputs can occur](examples/port-support.lean), [when a missing report matters](examples/optional-reports.lean) and [how participation affects memory](examples/participation.lean).
- **Ordering.** [Which orders fit a joint budget](examples/lobby/testdata/views/Order.lean), [how to choose an order](examples/lobby/testdata/views/Precedence.lean), [which switch points can share an entry](examples/lobby/testdata/views/Switch.lean) and [where to place signals](examples/lobby/testdata/views/SignalCut.lean).
- **Queues and partners.** [Which rooms can share queue decisions](examples/resize-equivalence.lean), [which partners are legal](examples/exchange-support.lean) and [what later exchanges require](examples/replanning.lean).
- **Page guards.** [When one finite formula decides both branches](realization/page-guards.md#when-can-one-finite-test-decide-both-branches) and [why nonemptiness alone falls short](examples/page-check.lean).
- **Service handoff.** [How many symbols a handoff needs](realization/service-handoff.md#keeping-the-promised-receipt) to preserve a deadline and the possible final receipts. The [verdict example and audit](examples/service-check.lean) check the principal theorems of the four service modules.
- **Recovery.** [Which local evidence must survive a pending effect](realization/cut-evidence.md) and [the audit of the writer, composition and scheduling results](examples/cut-check.lean).

To check these examples separately, run `lake build Proof.Audit` first. The following commands use the pinned toolchain.

```sh
lake env lean -DwarningAsError=true examples/port-support.lean
lake env lean -DwarningAsError=true examples/optional-reports.lean
lib=.lake/build/lib/lean
lake env lean -DwarningAsError=true -o "$lib/Participation.olean" examples/participation.lean
lake env lean -DwarningAsError=true -o "$lib/Order.olean" examples/lobby/testdata/views/Order.lean
lake env lean -DwarningAsError=true examples/lobby/testdata/views/Precedence.lean
lake env lean -DwarningAsError=true examples/lobby/testdata/views/Switch.lean
lake env lean -DwarningAsError=true examples/lobby/testdata/views/SignalCut.lean
lake env lean -DwarningAsError=true examples/resize-equivalence.lean
lake env lean -DwarningAsError=true examples/exchange-support.lean
lake env lean -DwarningAsError=true examples/replanning.lean
for n in PageGuard PageDecision \
         ServiceHandoff ServicePath ServiceContext ServiceReceipts \
         CutEvidence CutLocal CutProduct CutSchedule
do
    lake env lean -DwarningAsError=true -R examples -o "$lib/$n.olean" "examples/$n.lean" || exit 1
done
lake env lean -DwarningAsError=true examples/page-check.lean
lake env lean -DwarningAsError=true examples/service-check.lean
lake env lean -DwarningAsError=true examples/cut-check.lean
```

### Delivery and copy capacity

Run [the capacity check](examples/ports/capacity.sh) with the matching `koto` on your path. It checks the [saved history](examples/ports/routes.json) against the two roles, checks that the [generated script](realization/ports.md#plan-a-route-change) attains the [minimum peak](Proof/TransportCapacity.lean) for every legal ordering with the same target positions, and [calculates the two answers](examples/ports/testdata/Provision.lean) before and after a lost reply. The optional argument saves the proofs for independent replay.

```sh
proof=$(mktemp -d)/Transport.export
sh examples/ports/capacity.sh "$proof"
lake check --from-export "$proof" --paranoid
```

The exported theorems refer to the embedded calls. Run the script again to check the current input files. The [live game](examples/framed/README.md#check-the-cost-of-the-retry) can export a separate proof for each seating order. Its [traffic bound](examples/framed/testdata/award/Traffic.lean) counts new copies. Its [application proof](examples/framed/testdata/award/Contest.lean) checks the winner, replay, minimum traffic and minimum peak for the recorded continuation. The lower bound on traffic allows earlier loans to settle. The peak comparison retains the inherited loan.

## Continuous integration

The [CI workflow](.github/workflows/ci.yml) runs on pushes and pull requests to `main`, tags beginning with `v` and manual requests. The native runtime job [checks the Go modules](#check-the-go-modules) once. Both Go jobs vet and race-test the compiler and multiplayer host, check the pinned Lean proofs and run all four [shot and dive combinations](examples/penalty-kick/README.md) through the generated Go referee. They replay recorded calls against the inferred protocol after a lost acknowledgment and a worker handoff.

| Job | What it exercises |
| --- | --- |
| Go 1.27 | Runs 32 lobby rooms over pipes. |
| Stable Go | Runs the same rooms over loopback TCP and executes all five targets. Checks TypeScript in strict mode and [switches workers during a pending TCP close](examples/branching/README.md#switch-on-a-live-connection). Plays [400 kicks with live changes](realization/roles.md#carry-a-decision-into-the-next-turn) with and without [score recovery](#scoreboard-history) and changes relay capacity during play in WebAssembly. The [prize round](examples/prize/play.mjs) explores every reachable transfer and refusal between WebAssembly and TypeScript. |
| Native runtime | Uses the Atomix Go toolchain selected by the framed example’s urex release. Checks the [gate rule](examples/framed/README.md#compile-and-run-the-gate), runs the gate and compares generated and handwritten senders on Linux 6.18+ with io_uring. Checks a [live rule change with two loans outstanding](examples/framed/README.md#change-a-tie-breaker-during-play), replays a [lost award](examples/framed/README.md#retry-an-award-on-a-new-route) over QUIC, plays 32 rooms over bounded session queues and runs the gallery and relay scripts. Tag and manual runs also compare [published web providers](examples/framed/README.md#try-different-transports) with native I/O in both seat orders. |
| Receipt proof | Checks the receipt proof against the same urex sources and publishes `framed-receipt-proof`. Tag and manual runs [replay the artifact](examples/framed/README.md#check-the-receipt-proof) with the pinned Lean kernels on a fresh runner. |

On branch pushes and pull requests the proof audit checks that the library passes and that an unapproved axiom or missing theorem fails. Tags and manual runs exercise the same controls through full standalone acceptance, including the TCP lobby.

## Go statement coverage

Open a CI run to read the coverage table for each Go version. Each table reports two percentages, one for the root module and one for the nested lobby module. The race tests instrument all packages in their module, so a lobby test also counts the code it exercises in the player or referee package. The proof audit and framed runtime have their own checks. [CI runs](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)

Download and unpack the run’s `go-coverage-1.27.x` or `go-coverage-stable` artifact. From the corresponding Koto source tree, inspect either profile by function. Use the absolute path to the unpacked files so the lobby command can change directories.

```sh
GOWORK=off go tool cover -func=/path/to/koto.cover
GOWORK=off go -C examples/lobby tool cover -func=/path/to/lobby.cover
```

## A Pending Exception

The [suspension example](examples/suspension.lean) distinguishes exposing an operation, answering it and disposing of its saved close. In `Worker.resumed`, a replacement changes the address of a release while the original host still owes a buffer. `Worker.reject` checks an old resume token, a backward world change, an invalid answer and a premature release. `Worker.empty_answer` rules out dropping a pending close even when the operation cannot return an answer.

In the same example, `Worker.Late.safe` checks every accepted schedule for a callback chosen on resumption. The returning callback leaves the release blocked until settlement. The other callback loops even after settlement. `Worker.Late.restricted` proves the difference between admitting every callback and allowing only the identity function. `Worker.Late.pending` shows why a well-typed computation alone cannot fill a value slot. The [CLI walkthrough](examples/pure.md#a-budget-for-every-callback) checks the pure part independently.

Standalone acceptance also generates a fresh trace certificate for the [round role](examples/execution/round.koto). [A second reader](examples/execution/Checked.lean) reconstructs the role from the original bytes and checks the resource names used to replay the two local histories. The [native round](examples/framed/README.md#two-rounds-share-one-frame-slot) goes on to check the printed Go switch and exercise both turns with a live provider.

Five supporting proofs check the same [execution model](correspondence.md#open-programs-and-saved-work).

- [Entry](examples/entry.lean) follows distinct handles through local bindings and compares the histories of named endpoints with their tables.
- [Borrowing](examples/borrowing.lean) derives [which caller handles to keep](correspondence.md#which-handles-a-replacement-worker-needs) for one recording or for every possible future. `Example.missing` shows how a replay can succeed with a live loan left uncovered. `Reuse.after_issue` finds two fresh requests when both starting keys are spent. `Singleton.tight` checks the witness count for every inventory size. `Singleton.unseen` shows why probing individual keys cannot always identify the least inventory.
- [Relations](examples/relations.lean) compares visible decisions across two representations even when the worker and owner steps occur in different orders.
- [Families](examples/families.lean) checks a bounded abstraction before specializing it and follows ownership through every finite reduction of the specialized body.
- [Trampoline](examples/trampoline.lean) compares the stack machine with the source interpreter and checks when repeated world tests can be erased.

Run the proofs and transitive axiom checks from the repository root with the pinned toolchain.

```sh
lake build Proof.Audit
lake env lean -DwarningAsError=true examples/suspension.lean
lake env lean -DwarningAsError=true examples/entry.lean
lake env lean -DwarningAsError=true examples/borrowing.lean
lake env lean -DwarningAsError=true examples/relations.lean
lake env lean -DwarningAsError=true examples/families.lean
lake env lean -DwarningAsError=true examples/trampoline.lean
```

For an independent check, [export the execution proofs](examples/suspension.sh) with their dependencies. The export includes the two source counterexamples, preservation and progress for the checked fragment, [argument capacity and step counts](correspondence.md#from-a-source-argument-to-a-running-endpoint), reconstruction across worker changes and the count of table reads. The [native receipt proof](examples/framed/README.md) covers the separate loan ledger.

```sh
proof=$(mktemp -d)/Execution.export
sh examples/suspension.sh "$proof"
lake check --from-export "$proof" --paranoid
```

With the same built library, run `lake env lean -DwarningAsError=true examples/environment.lean` to check the open-environment criterion and its single-message witness. [Observable inputs](examples/environment.lean)

Standalone acceptance checks these examples. To run the consumer test and its source typing witness separately, use `lake env lean -DwarningAsError=true examples/indices.lean`. [Proof and separating sender](examples/indices.lean)

## Static Check

Run the static check after editing documentation or formatting. It checks the structure of the guides. Run any commands you change separately to verify their behavior.

```bash
GOWORK=off go run ./cmd/koto-validate -static
```

The validator checks Go and Koto source formatting, closed code fences and reachability of every Markdown document from the README. It checks inline links to local files and headings one line at a time. For a linked badge, it checks the image and the destination independently. Keep each link’s label and destination on the same source line so the validator can see it.

Targets must belong to the checked distribution. The validator rejects absolute paths and paths outside the distribution. Excluded metadata and caches cannot satisfy links. External URLs are never fetched. This check follows Koto’s Markdown conventions and covers a subset of CommonMark.

Heading anchors use the first available numeric suffix when names collide, including collisions with numbered headings. Custom HTML anchors remain link targets and do not affect automatic heading numbering, following [GitHub's section-link rules](https://docs.github.com/en/get-started/writing-on-github/getting-started-with-writing-and-formatting-on-github/basic-writing-and-formatting-syntax#section-links).

## Full Acceptance

Run full acceptance after changing an implementation, a proof or a distribution. Install the exact version in [lean-toolchain](lean-toolchain) and use a native Go target with race detection and a C compiler.

```bash
GOWORK=off go run ./cmd/koto-validate -timeout 2h
```

The command copies the distribution into a temporary directory, excluding `.git`, `.lake`, and `.beam` entries within it, including linked-worktree `.git` files. Static checking uses the same file selection. Both reject remaining symlinks and special files before reading their contents.

Keep the temporary directory outside the source tree. The validator resolves symlinks in parent directories and rejects a nested staging directory before copying any files. If necessary, set `TMPDIR` to an external directory.

The validator runs the checks in this order.

1. Go/Koto formatting and local documentation checks. Koto formatting checks frontend syntax; it does not imply source typing or proof acceptance.
2. Module identity through `go mod edit -json`, which parses the staged `go.mod` without rewriting it. The module must be `code.hybscloud.com/koto`; comments, directive order, and quoted paths follow Go's module syntax.
3. `koto doctor -json` checks the installed Go and pinned Lean/Lake tools. The validator compares the [saved Go records](#refresh-a-saved-go-example) for the exchange, echo, framed sender, gate and four lobby roles with the selected compiler's proof inputs and the files in the distribution.
4. `go vet ./...` runs once the records match. If a host method was renamed, the previous step can show how to regenerate the affected code before vet encounters the old call.
5. `go test -race -count=1 ./...` with Lean required and the remaining validation time as the test timeout. CLI tests pass their remaining test budget to each fresh proof build.
6. `koto infer` on a pair of injections and `koto check -json` on the sequencing and branching examples.
7. `koto check -target` on both saved compiler examples and `koto ir -check` on the saved echo image and proof against its current source. The [named execution example](examples/branching/Named.lean) imports that certificate to check a blocked send across a worker change, a wrong payload and a premature release.
8. `koto trace` on cancellation, release through an owned local, branching receives, and the checked release table for a pending two-buffer borrower. The gate also specializes the [pure utility](examples/pure.md), rechecks the emitted result and proof, and compares the projected argument and two removed calls with the expected output. The [recurring referee](examples/pure.md#recurring-calls) must identify all three positions in four steps. The [growing referee](examples/pure.md#when-rounds-grow) must reach its fourth round after six answers and nineteen local calls. Its structural report must name the increment and finish and rule out a finite report for distinct names. Lean checks both source files and the corresponding handoff bounds.
9. `koto specialize` rechecks the [retention report](examples/lobby/referee/resume/retention.json) against the role body and the move policy. `koto check -target` checks the [saved Go lap](examples/lobby/referee/period/review.go), [growing round](examples/lobby/referee/round/review.go) and [resume block](examples/lobby/referee/resume/review.go) with their source-bound proofs before the lobby uses them. The validator also compiles and rechecks WebAssembly for the saved echo image, one referee lap and one growing round. The native suite runs the stem, period, counted round and resume block on each selected target. With WebAssembly selected, it also runs a stem and two laps through one module with different import tables. The default race suite uses Go. Source-refinement tests check the supported Go operations and require Lean rejection of altered inputs.
10. `koto relocate` verifies the true branch of the revised echo, derives its nine-row resume table and rechecks the saved files. Tests distinguish direct moves from a sequence through another referee, reject substituted intermediate inputs and propagate a refusal in the middle. They also cover converging paths, a changed future return, a wrong path to an equal continuation, substituted source bytes, edits to either saved artifact and a host that embedded a different table.
11. `koto link` on two multiplayer vote outcomes with explicit and inferred wiring. The validator compares the checked participant digests, returns and messages of the two mixed-vote manifests. The optional `-lobby` gate also checks the native Go realizations and transferred workers.
12. The [proof replay](#replay-the-supporting-proofs), the generated execution history and the referee examples. With `-lobby=sess`, the referee checks also replay the recorded observations.

The FIFO tests check how a host can choose individual queue widths from delayed reports. The Lean replay includes a stopped room, an increase that would enable a waiting sender, and a wide queue whose roles can send only two messages. It also checks that turns on other lanes can run while a worker holds a queue for transfer. The `-lobby=sess` gate exercises these moves with the compiled eight-desk ballot. [Reading a monitor](realization/linking.md#choosing-a-width-after-the-reports-arrive)

The suite checks standalone Lean inputs, the transitive axiom audit, rejection of invalid claims, source and target recognition, host bindings, artifact tampering and agreement between generated and direct execution. It checks source actions against loans and rejects false final states. It also covers formatter round trips, comment preservation, rejection without writes, help without toolchains and JSON reports.

For polling budgets, the tests check the exact credit and bounds, including values larger than 64 bits. Lean must reject altered counts, changed credit and bounds that wrap around.

The pinned Lean toolchain must already be installed. Child checks disable Go workspaces, automatic toolchain selection, proxy downloads, user `GOENV` and caller `GOFLAGS`. The copy has no repository metadata, so the validator disables version-control stamping. It excludes the checkout’s `.lake` directory. Go and Lake can reuse local build artifacts. Each endpoint check runs Lean on its own certificate. The validator removes the temporary copy when it finishes.

`PASS static` confirms only formatting and documentation checks. Full success ends with `PASS standalone acceptance: ...`. A failure stops the gate. For a subprocess failure, inspect the last `RUN` line and its diagnostic.

### Refresh a saved Go example

Changing a Go host method can leave the generated endpoint unchanged. Before running vet, the validator compares each `_koto.go.json` record with the selected compiler's Lean toolchain and proof inputs. It checks the Koto source and binding, the recorded Go sources and embedded files, and the generated Go file and Lean certificate.

The validator compares the saved target with `go env GOOS GOARCH`. For matching targets, it uses `go list -find` to check each host's import path, selected Go sources and embedded files. A module rename can change the import path even when the files stay the same.

If you replace a map with a directory of tiles under `//go:embed maps`, the validator lists the old map as removed and the tiles as added. If the generated machine is the only Go file left, the validator checks whether the endpoint now supplies the host in a [Go block](compiler.md#embedding-go).

The validator and `koto compile` use the same JSON reader for saved records. If a record is truncated or contains an unknown field, the validator names the record and continues checking the other examples. Restore the matching record before rebuilding.

If the host embeds its own record through `//go:embed *.json`, even an extra newline changes the bytes in the Go program. The validator and `koto check -target` both check the exact encoding in this case. They also distinguish the report, the generated Go file and the Lean certificate when the host embeds any of them.

If the OS or architecture differs, check which target you intended before regenerating anything. For an intentional package or input change, review the suggested rebuild and run it from the root of the selected distribution.

For example, after an intentional change to the [echo endpoint](examples/branching/echo.koto), rebuild it and check the saved result.

```sh
GOWORK=off go run ./cmd/koto compile -binding examples/branching/host.json \
  -host examples/branching examples/branching/echo.koto
GOWORK=off go run ./cmd/koto check -binding examples/branching/host.json \
  -host examples/branching -target examples/branching/echo_koto.go examples/branching/echo.koto
```

Omitting `-o` lets the compiler check the previous Go file and certificate against their record before replacing them. Each shipped example needs all three files. If a generated file differs or the set is incomplete, [recover the matching files](tooling.md#generate-code) first.

Run `koto check -target` after rebuilding. It regenerates the method, type-checks the host package and replays the proof.

## Options and Environment

Use `-root directory` to select another Koto distribution in any mode. Choose at most one of `-static`, `-proofs` and an enabled `-lobby`.

Proof replay and full acceptance each share a two-hour budget across all subprocesses. The clock starts after copying the source and completing static checks. Each Go test command and each Koto command receives only the time left. Set `-timeout` on `koto-validate` to change the total budget.

The validator allows up to one additional second per subprocess to close captured output pipes. Cancellation targets the immediate subprocess. Descendants may continue running. [Timeout behavior](tooling.md#timeouts)

`-h` and `--help` print usage to standard output and exit successfully without reading the distribution or starting tools. Invalid flags, positional arguments, and nonpositive timeouts fail with status 1 and a diagnostic on standard error before validation begins. A built validator can run `-static` without Go or Lean on PATH; the full gate requires both. See [developer tools](tooling.md) for building the binary and selecting a source distribution from another directory.

Acceptance leaves original source and saved artifacts unchanged. Successful working-tree checks do not establish that all files have been included in a published distribution.

The saved examples target Linux/amd64. To verify a host on another supported platform, [regenerate its files](#refresh-a-saved-go-example) on that platform first. The target check rejects mismatched build environments. The [framed example](examples/framed/README.md#run) exercises `urex` separately. Standalone acceptance makes no claim about kernel execution, network performance or physical costs.

## Troubleshooting

| Diagnostic or symptom | Next step |
|-----------------------|-----------|
| `Koto source needs formatting` | Run `koto fmt -w` on the named file; formatting changes require recompilation of any source-bound evidence. |
| `staging directory must be outside source` | Set `TMPDIR` to a directory outside the selected distribution, including after resolving symlinks. |
| `distribution entry must be a regular file` | Check the named entry. Supply regular files and directories in the distribution; selected symlinks and special files are rejected. |
| `required toolchain ... is not installed` | Run in an environment with the exact version in `lean-toolchain`; the gate does not install it. |
| `check the saved Go examples` | Review the changed paths. [Refresh the affected examples](#refresh-a-saved-go-example) if the input changes were intentional. |
| A command times out | Check the last `RUN` line. The validator reports `context deadline exceeded` alongside the child status when the [shared deadline](#options-and-environment) expires during a failed command. For a direct `go test` run, check its own `-timeout`. A partial run cannot establish acceptance. |
| `evidence mismatch: ...` | Review the named changed input and follow the [compiler recovery guidance](compiler.md#diagnostics). Regenerate the saved example for the current native target when required. |
