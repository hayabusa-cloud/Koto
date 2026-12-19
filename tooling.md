# Developer Tools

After [installing Koto](README.md#installation), run `koto guide` to print a self-contained example. It takes you from one participant’s source file to a complete round. The CLI embeds the Lean project, so you can check endpoints and link participants outside the Koto checkout.

Use the [command reference](#workflow) to choose a check or generate code. For a live Go server, [install the runtime](AGENTS.md#install-the-host-runtime) in the server’s own module. To check a Koto source distribution, use [`koto-validate`](validation.md) with `-root` set to the directory containing the sources, proofs and examples.

[Build from source](#build) · [Read a JSON report](#machine-readable-results) · [Set a timeout](#timeouts)

## Inference and protocol linking

Choose the link mode from the programs named in the manifest. Run these examples from the repository root.

| Programs | Command | What to look for |
| --- | --- | --- |
| One round of local sessions | `koto link examples/penalty-kick/round.json` | Compare the referee’s two replies with the players’ results. |
| Finite `protocol` endpoints with named peers | `koto link -protocol examples/framed/testdata/award/round.json` | Follow the bids and the table’s decision by seat. |
| Recurring `role` programs | `koto link -repeat examples/penalty-kick/series/series.json` | Find the initial rounds and the schedule that repeats. |

For [finite protocols](realization/ports.md), `-max-noncommitting` sets the retry allowance for each action. It defaults to zero. The reported poll bound counts both ends of each exchange. Add `-emit-lean` to [replay the peer assignments](realization/ports.md#replay-the-peer-assignments) against the manifest and endpoint files.

Add `-calls histories.json` to [check a running game](realization/ports.md#check-a-running-game). Participants may report different stopping points. The `execution` object lists their positions, results so far, outstanding requests, held resources, messages and tickets in flight, and remaining poll budget. Inspect [`execution.next`](realization/ports.md#which-call-can-commit-next) to see which calls can commit and which still need a peer or a final completion.

### Compile a linked role

Use `-role` to select one participant from a checked protocol. For example, generate the north player for a browser and the table for an existing Go service. Both use the same [seat assignments](examples/framed/testdata/award/round.json).

```sh
export LAKE_ARTIFACT_CACHE=true
out=$(mktemp -d)
round=examples/framed/testdata/award/round.json
koto link -timeout 30m -protocol -role north -o "$out/north.ts" "$round"
koto link -protocol -role table -transport stream -package award -o "$out/table.go" "$round"
koto link -protocol -role table -transport stream -package award -check -o "$out/table.go" "$round"
```

The [portable endpoint](realization/ports.md#portable-linked-endpoints) checks the peer reported by the host. The host identifies the sender from the connection. Choose `.go`, `.cs`, `.hpp`, `.ts` or `.wasm` for the output.

For a [native Go role](realization/ports.md#compile-a-linked-role), select `-transport framed` or `-transport stream`. Koto emits a standalone command by default. Add `-package` to [embed the role in a service](realization/ports.md#run-a-role-inside-a-go-service).

Each role comes with a Lean certificate. Repeat the generation command with `-check` to compare both saved files with a fresh build. Run history replay, poll budgeting and `-emit-lean` separately from role generation.

### Infer a value type

`koto infer 'inl ()'` prints `∀ a0. (Unit + a0)`. The constructor grammar accepts `()`, Booleans, pairs, `inl` and `inr`. Each unchosen alternative gets a fresh type variable. Lean checks that the scheme's ground instances are exactly the declaratively valid types of the supplied expression.

### Link one round

`koto link examples/lobby/inferred.json` recovers missing peers from the local session types and declared names, then prints the checked wire history and returned values as JSON. Add `-emit-lean` before the path to inspect the proof of peer uniqueness and joint execution. [Link input and semantics](realization/linking.md)

If every queue has the same capacity, `-fifo` finds the smallest size that lets the room finish. If queues can differ, `-placements` lists every minimal allocation by route. Run these checks separately.

### Change the roster

`koto link -discover examples/gallery/preview.json examples/gallery/pair.json` checks whether the same peer is required for one roster and for every population the policy admits. A different legal assignment comes with a witness. Use [handoff.json](examples/gallery/handoff.json) in place of `preview.json` to derive the minimum number of changes that must coordinate.

Add `-applied log.json` to [check each visible change](realization/discovery.md#did-the-host-follow-the-plan) against the selected plan. Read [`applied.enabled`](realization/discovery.md#what-can-the-host-do-next) for the changes the plan allows next in any order. Read [`applied.publications_first.forced`](realization/discovery.md#can-the-host-drop-the-remaining-waits) to see whether a replacement plan could drop every remaining wait.

When several rules may be live together, use the same command with a [`koto/rollout/1` log](realization/discovery.md#can-publishers-follow-different-rules). Check `applied.rollout.compatible` before installing the rules. A negative decision gives an allowed history that changes the peer. On success, `enabled` lists the next changes and `guard` tests whether any rule allows a publication. Use [`routes`](realization/discovery.md#which-notices-must-reach-a-publisher) to deliver the withdrawals each publisher needs to choose among individual rules.

To let the host choose which publication to move after it receives a single reply, add [`-receipts N`](realization/discovery.md#how-small-can-the-reply-be). For a compatible rollout, Lean checks the minimum number of distinct replies and emits the table in `applied.rollout.receipts`. Start with `-receipts 32`. The limit counts combinations of reported withdrawals after grouping them by audience. The exact search can still be expensive.

If the owner can advance its snapshot after the reply is sent, set [`snapshot_sources`](realization/discovery.md#what-if-the-snapshot-changes-after-the-reply) in the rollout log. Each listed withdrawal has its own digit. The same reply then identifies the notices the snapshot must supply or tells the owner to wait for a new report.

If the plans change while a reply is in flight, [recheck the original label](realization/discovery.md#can-a-reply-survive-a-change-of-plans) against the new dependencies. The proof emitted with `-receipts` exposes `oldReply`, `replyRecheck` and `replyLeast`. The host keeps the original table, binds the report to its candidate and supplies the new observation.

To retain just one answer per attempt, add [`-followup`](realization/discovery.md#can-the-sender-keep-just-one-bit) to `-receipts N`. The bound now counts all subsets of routed withdrawals. The `followup` table gives two keys per label. The sender keeps one bit identifying the key, so a single answer can settle different questions at several publishers.

For [two independent rooms](realization/placement.md), read each `applied.rollout.receipts` into a [`receipt.Table`](receipt/receipt.go). Call `receipt.Compose` to encode both reports at one site, or use the result’s `Split` method to assign the two senders before the reports arrive.

### Link recurring roles

For [recurring roles](realization/roles.md), run `koto link -repeat examples/penalty-kick/series/series.json`. The result separates the initial rounds from a nonempty repeating schedule. Use `-emit-lean` with `-repeat` to inspect the proof of arbitrary repetitions.

For [recurring FIFO links](realization/roles.md#when-everyone-sends-first), `koto link -repeat -fifo examples/relay/relay.json` finds the minimum uniform queue capacity in bits. Replace `-fifo` with `-placements` to list all minimal directed allocations and their schedules.

For a [shared budget](realization/roles.md#when-a-player-pauses), run `koto link -repeat -pool examples/relay/pause.json examples/relay/gates.json`. It finds how many commits remain possible and the least depth threshold that lets the players preserve that progress. Add [`-local`](realization/roles.md#installing-a-local-plan) to get just the instructions a host needs. If the next queue alone is insufficient, the command fails without emitting a plan. Its diagnostic may suggest one extra comparison for [one player](realization/roles.md#when-one-queue-is-insufficient) or [several players](realization/roles.md#one-comparison-for-several-players). If individual comparisons fail, the worker can sometimes use the [sum of two queue depths](realization/roles.md#adding-a-seventh-slot). Use `-emit-lean` without `-local` for the certificate. The host applies any suggested exceptions to the full report's `withhold` list.

## Build

From the repository root, with Go 1.27+ installed:

```bash
GOWORK=off GOTOOLCHAIN=local GOPROXY=off GOSUMDB=off go build -o /tmp/koto ./cmd/koto
GOWORK=off GOTOOLCHAIN=local GOPROXY=off GOSUMDB=off go build -o /tmp/koto-validate ./cmd/koto-validate
/tmp/koto help
/tmp/koto doctor
/tmp/koto-validate -h
```

Choose another output directory as needed. These builds use the standard library and bundled proof sources, with toolchain and module downloads disabled. Formatting and help work without Lean. Checking, compilation, verification, and traces require `elan` and the installed toolchain in [lean-toolchain](lean-toolchain). No command installs missing tools.

## Workflow

| Task | Command |
|------|---------|
| Print the [bundled guide](AGENTS.md) | `koto guide` |
| Diagnose installed tools | `koto doctor` or `koto doctor -json` |
| Preview formatted source | `koto fmt source.koto` |
| Format a file explicitly | `koto fmt -w source.koto` |
| Check formatting in CI | `koto fmt -check source.koto` |
| Format standard input | `koto fmt -` |
| Check source and inspect obligations | `koto check -json source.koto` |
| Inspect the messages and return values of [one round](#link-one-round) | `koto link network.json` |
| [Generate a linked endpoint](#compile-a-linked-role) | `koto link -protocol -role north -o north.ts network.json` |
| [Generate an importable Go service](#compile-a-linked-role) | `koto link -protocol -role table -transport stream -package award -o table.go network.json` |
| Find the smallest uniform queue capacity for [one round](realization/linking.md#buffered-delivery) | `koto link -fifo network.json` |
| Find the initial rounds and [repeating schedule](#link-recurring-roles) | `koto link -repeat series.json` |
| Find the smallest uniform queue capacity for a [recurring FIFO link](realization/roles.md#when-everyone-sends-first) | `koto link -repeat -fifo network.json` |
| Check whether arrivals or departures can change a peer | `koto link -discover policy.json pair.json` |
| Check every prefix of a recorded handoff | `koto link -discover policy.json -applied log.json pair.json` |
| Find the minimal starting queue allocations that let a room finish | `koto link -placements network.json` |
| Check recorded host polls and returns against linked sources | `koto link -calls calls.json network.json` |
| Derive the [parallel calls possible with outstanding loans](realization/ports.md#how-far-can-play-continue) | `koto link -protocol -max-noncommitting 2 -calls examples/ports/calls.json examples/ports/pair.json` |
| Plan a new route at a running cut | Include `transport` in the history and read [`execution.transport.continuation`](realization/ports.md#plan-a-route-change) for the proposed events and their minimum peak loan count. |
| Check [delivery, retries and old owners](realization/ports.md#change-routes-with-a-reply-in-flight) | `koto link -protocol -max-noncommitting 2 -calls examples/ports/routes.json examples/ports/pair.json` |
| Find every queue size that preserves behavior from a running cut | `koto link -resize cut.json network.json` |
| Check disclosed inputs or derive [clauses](realization/role-guards.md) or [branches](realization/role-branches.md) for a role change | `koto link -replace change.json network.json` |
| Export a portable graph and its Lean proof | `koto ir -o endpoint.kir source.koto` |
| Add or refresh the proof without rewriting an [existing image](realization/endpoint-ir.md#export-and-replay) | `koto ir -o endpoint.kir endpoint.kir` |
| Verify a saved graph and proof against the current source | `koto ir -check -o endpoint.kir source.koto` |
| Check an image on its own | `koto check -json endpoint.kir` |
| Compile endpoint source or a portable image for a host event loop | `koto target -o endpoint.wasm endpoint.koto`. Use a `.kir` file for a specific layout, or `-` to read either format from standard input. |
| [Check a generated endpoint and its certificate](realization/endpoint-ir.md#project-to-a-host-driven-target) | `koto target -check -o endpoint.wasm endpoint.koto`. Use the same source or graph you supplied when generating the endpoint. |
| Compile a pure utility to native calls | `koto target -fuel 3 -o utility.go examples/roles.kir` |
| Inspect the next callback in a utility supplied on standard input | `koto specialize -prefix -fuel 2 -o prefix.json - < examples/roles.kir`. [Read the result](examples/pure.md#callable-roles) |
| Derive an initial sequence and a repeating sequence | `koto specialize -cycle -fuel 4 -o reviews.json examples/lobby/referee/reviews.kir`. [Recurring calls](examples/pure.md#recurring-calls) |
| Find the fewest distinct reports for growing rounds | `koto specialize -growth -o schedule.json examples/lobby/referee/growing.kir`. [Handoff decision](examples/pure.md#when-rounds-grow) |
| Decide what to retain before changing role bindings | `koto specialize -growth -from old.kir -o change.json new.kir`. [Sharing a report](examples/pure.md#changing-role-bindings) |
| Compile one round for both installations | `koto target -block round -from old.kir -o shared.wasm new.kir`. [Callback order](examples/pure.md#compile-once-for-both-bindings) |
| Compile one round with a repetition count | `koto target -block round -o review.go examples/lobby/referee/growing.kir`. [Invocation and bindings](examples/pure.md#run-one-round) |
| Resume a growing review at any reply | `koto target -block resume -from old.kir -o review.wasm new.kir`. Omit `-from` for one binding. [Example](examples/pure.md#resume-after-any-reply) |
| Keep a review ready for successive moves | `koto specialize -growth -routes routes.json -o retention.json review.kir`. Use the same `-routes` with `koto target -block resume`. [Policy and phases](examples/pure.md#keeping-a-review-ready-for-another-move) |
| Check a deployed module at every reachable phase | `koto target -block resume -routes routes.json -bind review.wasm -o installation.json review.kir`. The [installation report](examples/pure.md#can-the-installed-module-stay) gives import offsets and per-site role schedules. |
| Change the route policy | `koto specialize -growth -from-routes old.json -routes new.json -o transfer.json review.kir`. The [transfer report](examples/pure.md#changing-the-policy-mid-review) gives the minimum rank to keep at each old site before switching. |
| Install the current phase | `koto target -block resume -bind review.wasm -phase 1 -o imports.json new.kir`. The phase defaults to zero. |
| Compile a repeating sequence for the host | `koto target -block period -fuel 4 -o review.go examples/lobby/referee/reviews.kir`. Select `-block stem` for the initial sequence. |
| Bind an existing WebAssembly module to a utility | `koto target -bind utility.wasm -o bindings.json program.kir`. [Example and replay](examples/pure.md#binding-an-existing-module) |
| Check a WebSocket masking operation and save the proof | `koto refine -o mask.lean websocket examples/protocol/mask.go` |
| Derive the minimum exclusions for a resource across issuer versions | `koto refine -layout ranges.json -o proof.lean issuer original.go revised.go` |
| Check WebSocket text continuation and frame admission | `koto refine -o text.lean websocket-text examples/protocol/text.go` |
| Derive a resume destination or refusal for every old address | `koto relocate -o resume.json old.koto new.koto`. Either endpoint can also be a `.kir` image. Use `-` for one input on standard input. |
| Retain the exact state of a recurring replacement from the first poll | [`koto relocate -history -o history.json old.koto new.kir`](realization/roles.md#move-to-the-state-reached-by-this-match). Use the same command with `-check` to verify the table and proof. |
| Recheck an installed resume table and companion in place | `koto relocate -check -o resume.json old.koto new.koto` |
| Compare the certified table with a Go host's embedded input | `koto relocate -check -host-report target.go.json -o resume.json old.kir new.kir` |
| Check a live address in an installed image against a revised client source | `koto relocate -pc 2 -o change.lean old.kir new.koto` |
| Compile for a concrete Go host | `koto compile -binding host.json -host directory -o target.go source.koto` |
| Recheck saved artifacts | `koto verify -binding host.json -host directory -target target.go source.koto` |
| Check a reported execution | `koto trace -events trace.json source.koto` |
| Derive [handoff tables and delivery requirements](realization/ports.md#derive-a-handoff-table) | `koto trace -events score-events.json -updates score-updates.json score.koto` |
| Determine the [minimum message between workers](examples/ports/handoff.md) from retained views and any [delayed traffic](examples/ports/handoff.md#which-replies-can-still-arrive) | `koto handoff -proof Joint.lean handoff.json` |
| Generate a [Go monitor for later retirement reports](examples/ports/handoff.md#follow-replies-after-the-cut) from `traffic.reports` | `koto handoff -proof Pending.lean -monitor monitor.go live.json` |
| Check a successor's retry policy at a recorded handoff | `koto trace -events trace.json -retry-policy policy.json source.koto` |
| Check distribution formatting and documentation | `koto-validate -static -root directory` |
| Validate a source distribution | `koto-validate -root directory` |

A `.kir` image fixes the instruction addresses used by `target`, `compile`, `verify`, `trace` and the linker. You can [replay the image independently](realization/endpoint-ir.md#export-and-replay) with its Lean companion. Use `link -repeat` for a network of recurring roles. The `trace` command accepts only finite endpoints.

`check`, `ir`, `compile`, `verify`, and `trace` accept `-` to read one endpoint from standard input. For example, `koto ir -o referee.kir - < referee.koto` exports a checked graph, and `koto check -json - < referee.kir` checks the supplied instruction addresses. The JSON report names the input `-` and hashes the exact bytes it received.

`refine` accepts single-file iox, HTTP/2, WebSocket and QUIC operations. For a WebSocket text receiver, pass any additional Go files that define its continuation opcode after the receiver file. The urex mode follows the completion flag through stream publication and retirement across four Linux build inputs. An optional fifth file checks when the backend hands back a completed context with outstanding control references. [Operation inputs](refs/protocols.md#supported-go-operations) · [Stream and custody inputs](refs/lifetimes.md#stream-completion-refinement)

Use `koto help <command>` or `koto-validate -h` for flags. Put flags before the source path. The validator takes no positional arguments. Both commands print help to standard output and exit successfully without inspecting sources or starting tools.

Koto requires a nonempty path for each file flag you supply. For example, `koto link -calls "$log" network.json` fails before reading the manifest if `$log` is empty. Omit `-calls` to link the room without checking a recording.

Keep reports and proofs separate from the files needed to replay them. For example, use `-routes routes.json -o installation.json` when binding a module. When compiling to `server.go`, reserve `server.go.proof.lean` and `server.go.json` for the proof and receipt. Before publishing any file, `ir`, `specialize`, `target`, `compile`, `relocate`, `refine` and `trace` check each file they will write against the explicit inputs. They reject paths that refer to the same file, including a file redirected to standard input.

Successful commands write their reports to standard output. Errors produce a diagnostic on standard error and exit with status 1. `koto doctor -json` also writes a report on a failed tool check. [Compiler and host contract](compiler.md)

## Formatting

`fmt` emits one statement per line, normalizes whitespace and preserves comment contents and token order. It needs a complete parse. You can format a [finite protocol](realization/ports.md) while a message type is unresolved or a buffer still needs a release. In a [recurring role](realization/roles.md#source-forms), you can format a turn before its sends and receives match the session declaration. Run `check` to validate the types, session order, resource obligations and Lean certificate.

The default writes only standard output. `-w` replaces a regular file after formatting succeeds, preserves its permission bits, and rejects symlinks. `-check` writes nothing and fails when a change is needed. These modes are mutually exclusive; `-w` cannot consume standard input. Syntax errors leave the source unchanged. Formatting changes source bytes, so previously compiled evidence must be regenerated even when meaning is preserved.

## Machine-Readable Results

Read the top-level `format` before decoding a report. The same endpoint can produce different reports depending on whether you supplied source or a saved graph. For `koto compile`, read the evidence in the `.go.json` file beside the generated Go code.

| Input | `koto check -json` | Go evidence | `koto trace` |
| --- | --- | --- | --- |
| Finite sequence (`F_seq` source) | `koto/check/1` | `koto/F_seq/1` | `koto/execution/1` |
| Finite branching (`F_branch` source) | `koto/check/2` | `koto/F_branch/3` | `koto/execution/2` |
| Sequence or branching graph (`koto/ir/1` image) | `koto/check/2` | `koto/ir-go/1` | `koto/execution/2` |
| Finite protocol (source or image) | `koto/protocol/1` | `koto/protocol-go/1` | `koto/protocol-trace/1` |
| Recurring role (source or image) | `koto/check-role/1` | `koto/role-go/1` | Unsupported |

For example, the [exchange](examples/compiler/exchange.koto) has four actions. Export it and check the image to see how the same work appears as five graph instructions. The fifth instruction returns the result.

```sh
out=$(mktemp -d)
koto check -json examples/compiler/exchange.koto
koto ir -o "$out/exchange.kir" examples/compiler/exchange.koto
koto check -json - < "$out/exchange.kir"
```

### Reading a check report

`check -json` writes a success record only after the frontend and Lean checks pass. Each check uses a fresh workspace and runs the proof library’s axiom audit. Lake can reuse compiled modules from its local artifact cache. The command saves no artifacts. Each format identifies the input (`source`, `source_sha256`), required operations (`required_bindings`), proof inputs and certificate (`proof`), checked claims and assumptions. For an image, the input digest covers the entire `.kir` file.

- `koto/check/1` gives the action count in `actions` and the constant return value in `result`. Read `result.Bool` only when `result.Type` is `Bool`.
- `koto/check/2` gives `fragment: F_branch`, `graph_nodes` including returns, and `result_type` (`Unit` or `Bool`). The result may depend on replies. The conditional poll bound uses the maximum path length and assumes a bound on noncommitting replies. [Branching](realization/branching.md)
- `koto/protocol/1` gives the normalized `interface`, the number of host actions in `actions` and the declared `result_type`. Each binding key appears once in sorted order. For example, the [court](examples/ports/court.koto) sends a move using a buffer, so the host must bind `send.Move.packet`. The final return is local.
- `koto/check-role/1` gives the role name, `reachable_entries`, `graph_nodes` and `retained_resources`. Read `wire_fields` for the message layout and `wire_actions_per_turn` for its bit count. The [Beacon referee](examples/beacon/referee.koto) receives one three-bit event and sends one two-bit reply, so each turn has five wire actions. [Recurring roles](realization/roles.md#checking-a-cycle)

Finite endpoints report outstanding obligations in `residual`. Each entry in `Resources` has a `Kind`, `Name` and declaration-order `ID`. Each entry in `Session` has a `Send` direction and a `Type`. An empty list may encode as `null`. If no messages remain, `HasSession` distinguishes an owned `end` endpoint from a closed or absent session. A finite protocol must close and account for every slot before returning, so its terminal residual is empty.

If `choose` reports a missing view, add a row for that tag. If it reports [incompatible cases](realization/ports.md#when-the-player-knows-too-little), each listed location names an answer the other listed rows allow. Check whether the participant needs another observation to tell those cases apart.

### Reading a trace

For `koto/execution/1` and `koto/execution/2`, read `execution.source_done` to see whether the endpoint returned and `execution.requests_drained` to see whether all admitted requests finished.

For `koto/protocol-trace/1`, read the top-level fields. The presence of `returned` means the endpoint returned, even when the rank is zero. Check `live_requests` separately for outstanding I/O. An empty list or `null` means no requests remain. With [`-updates`](realization/ports.md#derive-a-handoff-table), the same report also includes `updates` and `updates_sha256`.

Read each rank in the type of its message or result. In the [exit example](realization/ports.md#choose-from-one-observation), rank 1 means `true` on receive and `North` on send. If a committed value disagrees with the program, replay reports the expected and recorded ranks. For Booleans and enumerations it also names the values. A [linked replay](realization/ports.md#check-a-running-game) checks the peer and the complete message, including any payload.

The [trace checker](realization/execution.md#acceptance-and-output) checks only the reported prefix, its loans and any supplied polling budget. The host supplies the events and remains responsible for future I/O.

### Checking the toolchain

`doctor -json` prints one `koto/doctor/1` object on both availability success and failure. `ready` is true only when Go 1.27+ and the pinned Lean and Lake version queries succeed. `checks` reports each result; the report also identifies the binary's Go compiler and embedded proof inputs. Failure still exits with status 1. `-timeout` bounds the combined queries (default `10s`), with up to one additional second for subprocess pipe cleanup per query. See [timeout behavior](#timeouts).

Diagnosis runs the installed Go command with automatic toolchain selection disabled, and checks the exact Lean pin without installing it. A successful diagnosis establishes tool availability. Use [standalone acceptance](validation.md) to check the distribution, proof library, and saved examples. Concrete host behavior, physical I/O, timing, and general cost guarantees need their own evidence.

## Timeouts

Go and Lean subprocesses share the command's `-timeout` deadline. After a subprocess exits or the deadline expires, Koto allows one second for captured output pipes to close. A child that retains an output pipe cannot keep that wait open indefinitely. Incomplete pipe cleanup is an error; captured output alone never establishes a successful check.

Cancellation targets the immediate subprocess. Descendants may continue running; the pipe limit does not establish their termination. In-process parsing, type checking, and filesystem work are outside this cancellation mechanism. These limits bound subprocess waiting, not the entire command's elapsed time.
