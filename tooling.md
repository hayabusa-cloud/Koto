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
| Independent recordings of those roles | `koto link -repeat -fifo -calls examples/penalty-kick/series/cut.json examples/penalty-kick/series/series.json` | Recover a common history, its minimum queue capacity and the bits still in flight. |

Use `-max-noncommitting` only with `link -protocol` to set the retry allowance for each action in a [finite protocol](realization/ports.md). With the default allowance of zero, every recorded poll must commit. For example, a `wouldBlock` followed by `ok` on the same action needs an allowance of at least one. The reported poll bound counts both ends of each exchange. Add `-emit-lean` to [replay the peer assignments](realization/ports.md#replay-the-peer-assignments) against the manifest and endpoint files.

Add `-calls histories.json` to [check a running game](realization/ports.md#check-a-running-game). Participants may report different stopping points. The `execution` object lists their positions, results so far, outstanding requests, held resources, messages and tickets in flight, and remaining poll budget. Inspect [`execution.next`](realization/ports.md#which-call-can-commit-next) to see which calls can commit and which still need a peer or a final completion.

For [recorded roles](realization/roles.md#combine-independent-recordings), `-repeat -calls` checks whether the reports could describe a single point in the match. Each file starts at entry and can end between polls. Omit `-fifo` to require a rendezvous for every bit. Add `-emit-lean` to save the checked proof, including a proof of impossibility when valid local recordings disagree.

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

For a [portable endpoint](realization/ports.md#portable-linked-endpoints), omit `-transport` and choose `.go`, `.cs`, `.hpp`, `.ts` or `.wasm`. On Go, `-package` names the generated package and defaults to `koto`.

To [bind your transport](realization/ports.md#bind-a-custom-transport), run `koto link -protocol "$round"` and look up each named peer's `peer_code` in `schedule`. Both ends of a message or transfer share an `exchange` number. When a completion arrives, give the endpoint the peer you observed on the route and the exchange from the delivery or original request.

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

To [generate both participants](examples/framed/README.md#generate-both-sides-of-round) in a Boolean exchange, use `koto link -repeat -role server -package server -transport framed -o server.go room.json`. Compile the peer with the same transport and record width. [Supported exchanges](realization/roles.md#compile-a-recurring-exchange)

For [recurring FIFO links](realization/roles.md#when-everyone-sends-first), `koto link -repeat -fifo examples/relay/relay.json` finds the minimum uniform queue capacity in bits. Replace `-fifo` with `-placements` to list all minimal directed allocations and their schedules.

For a [shared budget](realization/roles.md#when-a-player-pauses), run `koto link -repeat -pool examples/relay/pause.json examples/relay/gates.json`. It finds how many commits remain possible and the least depth threshold that lets the players preserve that progress. Add [`-local`](realization/roles.md#installing-a-local-plan) to get just the instructions a host needs. If the next queue alone is insufficient, the command fails without emitting a plan. Its diagnostic may suggest one extra comparison for [one player](realization/roles.md#when-one-queue-is-insufficient) or [several players](realization/roles.md#one-comparison-for-several-players). If individual comparisons fail, the worker can sometimes use the [sum of two queue depths](realization/roles.md#adding-a-seventh-slot). Use `-emit-lean` without `-local` for the certificate. The host applies any suggested exceptions to the full report's `withhold` list.

## Build

To build the tools without downloading modules or toolchains, run these commands from the repository root with Go 1.27 or newer.

```sh
bin=$(mktemp -d)
GOWORK=off GOTOOLCHAIN=local GOPROXY=off GOSUMDB=off go build -o "$bin/" ./cmd/koto ./cmd/koto-validate
export PATH="$bin:$PATH"
koto help
koto doctor
koto-validate -h
```

The commands place both tools on `PATH` for this shell. Formatting and help work without Lean. To check programs, generate code or replay traces, install [elan and the matching Lean toolchain](README.md#installation).

## Workflow

Run `koto help` to find a command by task. Use `koto help <command>` for its input forms, required arguments and flags. Put flags before the input path. The filenames below stand for your own files unless the path starts with `examples/`.

[Check an endpoint](#check-an-endpoint) · [Link participants](#link-participants) · [Generate code](#generate-code) · [Replay and hand off work](#replay-and-hand-off-work) · [Replace a running program](#replace-a-running-program) · [Specialize a utility](#specialize-a-utility) · [Check an implementation](#check-an-implementation)

### Check an endpoint

| Task | Command |
| --- | --- |
| Print the [bundled guide](AGENTS.md) | `koto guide` |
| Diagnose installed tools | `koto doctor` or `koto doctor -json` |
| Preview formatted source | `koto fmt source.koto` |
| Format a file explicitly | `koto fmt -w source.koto` |
| Check formatting in CI | `koto fmt -check source.koto` |
| Format standard input | `koto fmt -` |
| Check source and inspect obligations | `koto check -json source.koto` |
| Limit a [recurring role](realization/roles.md#bound-internal-work) to two consecutive internal reductions | `koto check -max-silent 2 source.koto` |
| Check a revision against the [original service contract](realization/roles.md#change-an-implementation) | `koto check -against original.koto revised.koto` |

For a recurring role or service, `check` and `compile` accept `-max-silent n` on source or a saved image. Choose a nonnegative integer. Zero excludes even the initial call. If the limit is too low, Koto reports the minimum and [shows how the first turn reaches it](realization/roles.md#bound-internal-work) before writing any output files. For records and enums, the example names each received field and shows the available bits of any incomplete field.

Use the same limit with `check -target` to replay a saved target. Raising the limit leaves the generated code and certificate unchanged.

To write a Go host, start with the [required method signatures](#reading-a-check-report) in `koto check -json`. If the endpoint includes a [Go block](compiler.md#embedding-go), `check` parses the declarations. Use [`koto compile`](#generate-code) to type-check them with the host package. [Build diagnostics](compiler.md#diagnostics) distinguish errors in your source from errors in generated calls.

### Link participants

| Task | Command |
| --- | --- |
| Inspect the messages and return values of [one round](#link-one-round) | `koto link network.json` |
| Find the initial rounds and [repeating schedule](#link-recurring-roles) | `koto link -repeat series.json` |
| Find the smallest uniform queue capacity for [one round](realization/linking.md#buffered-delivery) | `koto link -fifo network.json` |
| Find the minimal starting queue allocations that let a room finish | `koto link -placements network.json` |
| Find the smallest uniform queue capacity for a [recurring FIFO link](realization/roles.md#when-everyone-sends-first) | `koto link -repeat -fifo network.json` |
| Check whether arrivals or departures can change a peer | `koto link -discover policy.json pair.json` |
| Check every prefix of a recorded handoff | `koto link -discover policy.json -applied log.json pair.json` |

### Generate code

Run `koto compile dungeon.koto` to check the [dungeon gate](realization/roles.md#check-a-service) and write `dungeon_koto.go` and its Lean proof beside the source. To generate the same role in TypeScript, pass the language to `compile -target`. Then pass the generated filename to `check -target`.

```sh
koto compile -target ts dungeon.koto
koto check -target dungeon_koto.ts dungeon.koto
```

The second command regenerates the endpoint and its proof in memory and compares both with the saved files. To choose your own filename, run `koto compile -o gate.ts dungeon.koto`. This writes `gate.ts` and `gate.ts.proof.lean`. Recheck them with `koto check -target gate.ts dungeon.koto`.

When you omit `-target`, `compile` infers the language from the output extension. The pairs are `go` (`.go`), `cpp` (`.hpp`), `cs` (`.cs`), `ts` (`.ts`) and `wasm` (`.wasm`). Koto rejects an unsupported extension before reading the program, including from standard input. For TypeScript, keep `.d.` out of the filename. TypeScript treats names like `gate.d.ts` and `gate.d.client.ts` as declaration files and skips JavaScript generation.

For Go output, a trailing [Go block](compiler.md#embedding-go) selects the package containing the source and its `host.json`. The [gate](examples/framed/README.md#compile-and-run-the-gate) uses this form. Supply `-binding` and `-host` together to select a Go host explicitly. The default output then goes inside that package. Use the same selection for `check -target`. For a standalone Go endpoint from a source with embedded Go, pass `-portable` to both `compile` and `check -target`. Without a binding or a Go block, the generated Go endpoint exposes operations to a caller's event loop. For a role that must recognize its peers, give `link` the manifest and select the role.

After editing the source, run the same `compile` command to refresh the target and its proof. If only one file remains, restore its companion or select a destination explicitly with `-o`. If a default path names a directory or symbolic link, choose a different path.

A portable endpoint needs only the target and proof. A Go machine bound to a host also has a verification record, such as `gate_koto.go.json` for `gate_koto.go`. At a default output path, Koto checks the existing Go file and proof against the recorded digests. If either file has changed, Koto leaves the build untouched. If the Go file still has Koto’s host machine header but the record is missing, even `-portable` stops.

To resume normal builds, restore the matching files from the same compilation. To replace a host build deliberately, first back up your edits outside the package. Then pass the original Go filename to `-o`. A second Go file in the same package can declare the same types and methods twice. For example, from the [gate directory](examples/framed/gate) you can regenerate and check the machine with these commands.

```sh
koto compile -o gate_koto.go gate.koto
koto check -target gate_koto.go gate.koto
```

Portable endpoints, linked services and handoff monitors leave host records untouched. If the destination already has a record, choose a separate path with `-o` for an endpoint or service, or `-monitor` for a monitor.

To rebuild a Go host from standard input, pass both `-binding` and `-host`. Without them, `koto compile -o gate_koto.go -` rejects an existing `gate_koto.go.json` before reading the program.

| Task | Command |
| --- | --- |
| Export a portable graph and its Lean proof | `koto ir -o endpoint.kir source.koto` |
| Compile a revision under the original laws | `koto compile -against original.koto revised.koto` |
| Replay the saved code and proof under those laws | `koto check -against original.koto -target revised_koto.go revised.koto` |
| Add or refresh the proof without rewriting an [existing image](realization/endpoint-ir.md#export-and-replay) | `koto ir -o endpoint.kir endpoint.kir` |
| Check an image using its embedded source, without reading a saved proof | `koto check -json endpoint.kir` |
| Verify the saved graph and proof against the exact source file | `koto ir -check -o endpoint.kir source.koto` |
| Also require the [installed instruction layout](realization/endpoint-ir.md#check-an-installed-layout) | `koto ir -check -o endpoint.kir installed.kir` |
| Compile endpoint source or a portable image for a host event loop | `koto compile -o endpoint.wasm endpoint.koto`. Use a `.kir` file for a specific layout, or `-` to read either format from standard input. |
| [Check a generated endpoint and its certificate](realization/endpoint-ir.md#project-to-a-host-driven-target) | `koto check -target endpoint.wasm endpoint.koto`. Use the same source or graph you supplied when generating the endpoint. |
| [Generate a linked endpoint](#compile-a-linked-role) | `koto link -protocol -role north -o north.ts network.json` |
| [Use a custom Go transport](realization/ports.md#bind-a-custom-transport) | `koto link -protocol -role table -package award -o table.go network.json` |
| [Generate an importable Go service](#compile-a-linked-role) | `koto link -protocol -role table -transport stream -package award -o table.go network.json` |
| Compile for a concrete Go host | `koto compile -binding host.json -host directory -o target.go source.koto` |
| Recheck a Go machine, its proof and its host record | `koto check -binding host.json -host directory -target target.go source.koto` |

### Replay and hand off work

Use `trace` for a finite recording of one participant. A recording can span several turns of a recurring role. For multiple participants, choose the replay command that matches the recording.

- **Completed rooms** (`koto/calls/1`). Use `link -calls` to [check the recorded calls and returns](realization/linking.md#checking-observed-calls). Add `-emit-lean` to [check further recordings](examples/lobby/README.md#checking-a-recorded-room) against the same manifest and sources.
- **A running protocol** (`koto/port-calls/1`). Use `link -protocol -calls` to inspect outstanding work before switching workers. The [poll history](realization/ports.md#record-and-replay-calls) can include the exchange number observed by each peer.
- **Recurring roles** (`koto/role-calls/1`). Use `link -repeat -calls` to [combine one recording per role](realization/roles.md#combine-independent-recordings). If a send and receive cannot meet, the diagnostic numbers each role’s wire actions from 1 across turns. Each committed bit counts once. Retries leave the number unchanged.

For running protocols and recurring roles, Koto and Lean match JSON field names without regard to case. Use each field once and keep its underscores. Participant names are case-sensitive, including the keys inside `traces`. Save the original files for replay. Even a change in capitalization changes the recorded bytes.

| Task | Command |
| --- | --- |
| Check a reported execution | `koto trace -events trace.json source.koto` |
| [Check a continuation](#check-a-continuation) after the recorded events | `koto trace -events trace.json -edit body.koto source.koto` |
| Identify [loans from an earlier turn](examples/execution/README.md#a-loan-across-rounds) | `koto trace -events examples/execution/round.json examples/execution/round.koto` |
| Check an [issuer change](realization/admission.md#deriving-routes-from-a-go-issuer) while a write is outstanding | `koto trace -events events.json -issuer issuer.go -next-issuer revised.go release.koto`. The original issuer’s grants still count during the overlap. |
| Check recorded host polls and returns against linked sources | `koto link -calls calls.json network.json` |
| Find the [bits still in flight](examples/penalty-kick/README.md#which-messages-are-still-in-flight) and the minimum queue capacity for the recordings | `koto link -repeat -fifo -calls cut.json series.json` |
| Derive the [parallel calls possible with outstanding loans](realization/ports.md#how-far-can-play-continue) | `koto link -protocol -max-noncommitting 2 -calls examples/ports/calls.json examples/ports/pair.json` |
| Check [delivery, retries and old owners](realization/ports.md#change-routes-with-a-reply-in-flight) | `koto link -protocol -max-noncommitting 2 -calls examples/ports/routes.json examples/ports/pair.json` |
| Plan a new route at a running cut | Include `transport` in the history and read [`execution.transport.continuation`](realization/ports.md#plan-a-route-change) for the proposed events and their minimum peak loan count. |
| Check a successor's retry policy at a recorded handoff | `koto trace -events trace.json -retry-policy policy.json source.koto` |
| Derive [handoff tables and delivery requirements](realization/ports.md#derive-a-handoff-table) | `koto trace -events score-events.json -updates score-updates.json score.koto` |
| Determine the [minimum message between workers](examples/ports/handoff.md) from retained views and any [delayed traffic](examples/ports/handoff.md#which-replies-can-still-arrive) | `koto handoff -proof Joint.lean handoff.json` |
| Generate a [Go monitor for later retirement reports](examples/ports/handoff.md#follow-replies-after-the-cut) from `traffic.reports` | `koto handoff -proof Pending.lean -monitor monitor.go live.json` |

### Replace a running program

For a recurring service, `check -against` verifies the revised rule from its initial state. Use `relocate -against` to check where it can take over during a request. In the [prize round](realization/roles.md#check-the-contract-and-the-live-position), both versions satisfy the same laws, but a pending reply can still prevent a move.

| Task | Command |
| --- | --- |
| Find every queue size that preserves behavior from a running cut | `koto link -resize cut.json network.json` |
| Check disclosed inputs or derive [clauses](realization/role-guards.md) or [branches](realization/role-branches.md) for a role change | `koto link -replace change.json network.json` |
| Derive a resume destination or refusal for every old address | `koto relocate -o resume.json old.koto new.koto`. Either endpoint can also be a `.kir` image. Use `-` for one input on standard input. |
| Compose a [sequence of finite revisions](realization/endpoint-ir.md#moving-through-several-revisions) into one table | `koto relocate -via middle.kir -o resume.json old.kir new.kir`. Repeat `-via` in order. A refusal at any step leaves the original worker in place. |
| Change future decisions under a [fixed service contract](realization/roles.md#change-a-rule-during-a-request) | `koto relocate -against original.koto -o resume.json old.koto new.koto` |
| Track the exact destination for [finite endpoints](realization/endpoint-ir.md#recover-the-exact-destination) or [recurring roles](realization/roles.md#move-to-the-state-reached-by-this-match) | `koto relocate -history -o history.json old.koto new.kir`. Keep the tag from the first poll. Add `-check` to verify the table and proof. |
| Recheck an installed resume table and companion in place | `koto relocate -check -o resume.json old.koto new.koto` |
| Compare the certified table with a Go host's embedded input | `koto relocate -check -host-report target.go.json -o resume.json old.kir new.kir` |
| Check a live address in an installed image against a revised client source | `koto relocate -pc 2 -o change.lean old.kir new.koto` |

### Specialize a utility

For an [identity utility](examples/pure.md#specialize-an-identity-function), `koto specialize` checks types and ownership, then applies the function symbolically. The example needs three source steps to return its argument. If `-fuel` allows fewer steps, specialization fails and termination remains undecided. Use [`-profile`](examples/pure.md#reusing-a-callback) to count function calls separately at setup and on each use.

Use [`-budget`](examples/pure.md#a-budget-for-every-callback) to check a `koto/pure/1` body before choosing its inputs. Koto treats every leading `lam` argument as an already evaluated value. Here `-fuel` allows one worker tick per reduction and one to return the result.

**Both budget verdicts exit successfully.** Read `status` in the JSON printed to standard output and saved with `-o`. A `fits` report gives the exact `ticks` for every typed input. An `exceeded` report proves that at least one input accepted by the ownership checker exceeds the allowance. A type error, an ownership error or a failed replay exits with an error and prints no verdict.

For a role body, `-prefix` reports the calls reached so far and the next request, if one is ready. The `-growth` mode reads a [recognized recurrence](examples/pure.md#when-rounds-grow) directly, so it can derive the schedule even with `-fuel 0`.

Use `specialize -check` with the same compiler, input bytes and options to compare both the report and its `.proof.lean` companion byte for byte. To [replay a saved proof in Lean](examples/pure.md#specialize-an-identity-function), use the matching proof library.

| Task | Command |
| --- | --- |
| Replace the identity function with a direct read | `koto specialize -fuel 3 -o result.json examples/identity.kir` |
| Check a two-tick budget before selecting a callback | `koto specialize -budget -fuel 2 -o budget.json examples/callback-budget.kir` |
| Count setup and per-use calls | `koto specialize -profile -fuel 3 -o costs.json examples/identity-setup.kir` |
| Inspect the next callback in a utility supplied on standard input | `koto specialize -prefix -fuel 2 -o prefix.json - < examples/roles.kir`. [Read the result](examples/pure.md#callable-roles) |
| Compile a role body to native calls | `koto compile -fuel 3 -o utility.go examples/roles.kir` |
| Derive an initial sequence and a repeating sequence | `koto specialize -cycle -fuel 4 -o reviews.json examples/lobby/referee/reviews.kir`. [Recurring calls](examples/pure.md#recurring-calls) |
| Find the fewest distinct reports for growing rounds | `koto specialize -growth -o schedule.json examples/lobby/referee/growing.kir`. [Handoff decision](examples/pure.md#when-rounds-grow) |
| Decide what to retain before changing role bindings | `koto specialize -growth -from old.kir -o change.json new.kir`. [Sharing a report](examples/pure.md#changing-role-bindings) |
| Compile one round for both installations | `koto compile -block round -from old.kir -o shared.wasm new.kir`. [Callback order](examples/pure.md#compile-once-for-both-bindings) |
| Compile one round with a repetition count | `koto compile -block round -o review.go examples/lobby/referee/growing.kir`. [Invocation and bindings](examples/pure.md#run-one-round) |
| Resume a growing review at any reply | `koto compile -block resume -from old.kir -o review.wasm new.kir`. Omit `-from` for one binding. [Example](examples/pure.md#resume-after-any-reply) |
| Keep a review ready for successive moves | `koto specialize -growth -routes routes.json -o retention.json review.kir`. Use the same `-routes` with `koto compile -block resume`. [Policy and phases](examples/pure.md#keeping-a-review-ready-for-another-move) |
| Check a deployed module at every reachable phase | `koto compile -block resume -routes routes.json -bind review.wasm -o installation.json review.kir`. The [installation report](examples/pure.md#can-the-installed-module-stay) gives import offsets and per-site role schedules. |
| Change the route policy | `koto specialize -growth -from-routes old.json -routes new.json -o transfer.json review.kir`. The [transfer report](examples/pure.md#changing-the-policy-mid-review) gives the minimum rank to keep at each old site before switching. |
| Install the current phase | `koto compile -block resume -bind review.wasm -phase 1 -o imports.json new.kir`. The phase defaults to zero. |
| Compile a repeating sequence for the host | `koto compile -block period -fuel 4 -o review.go examples/lobby/referee/reviews.kir`. Select `-block stem` for the initial sequence. |
| Recheck a utility and its proof | `koto check -fuel 3 -target utility.go examples/roles.kir`. Keep the flags used to generate the artifact, including `-block`, `-routes` or `-bind` when applicable. |
| Bind an existing WebAssembly module to a utility | `koto compile -bind utility.wasm -o bindings.json program.kir`. [Example and replay](examples/pure.md#binding-an-existing-module) |

### Check an implementation

| Task | Command |
| --- | --- |
| Check a WebSocket masking operation and save the proof | `koto refine -o mask.lean websocket examples/protocol/mask.go` |
| Check WebSocket text continuation and frame admission | `koto refine -o text.lean websocket-text examples/protocol/text.go` |
| Derive the minimum exclusions for a resource across issuer versions | `koto refine -layout ranges.json -o proof.lean issuer original.go revised.go` |
| Check distribution formatting and documentation | `koto-validate -static -root directory` |
| Replay the Lean audit and standalone examples | `koto-validate -proofs -root directory` |
| Validate a source distribution | `koto-validate -root directory` |

### Inputs and outputs

A `.kir` image fixes the instruction addresses used by `compile`, `check -target`, `trace` and the linker. You can [replay the image independently](realization/endpoint-ir.md#export-and-replay) with its Lean companion. Use `link -repeat` for a network of recurring roles.

`check`, `ir`, `compile` and `trace` accept `-` to read one endpoint from standard input. For example, `koto ir -o referee.kir - < referee.koto` exports a checked graph, and `koto check -json - < referee.kir` checks the supplied instruction addresses. The JSON report names the input `-` and hashes the exact bytes it received.

For a [sequence of revisions](realization/endpoint-ir.md#moving-through-several-revisions), `relocate` can read any one version from standard input. For example, `koto relocate -via - -o resume.json old.koto new.koto < middle.koto` supplies the intermediate version. Koto checks every named endpoint for a `.koto` or `.kir` extension before reading the first version.

In JSON bindings, manifests, traces and saved reports, give each field one value per object. For example, two completions can each report `more`. If one completion reports it twice, Koto rejects the trace. The path `/events/7/more` points to the eighth event. Escaping a character in a field name still selects the same field.

`refine` accepts single-file `iox`, HTTP/2, WebSocket and QUIC operations. For a WebSocket text receiver, pass any additional Go files that define its continuation opcode after the receiver file. The `urex` mode follows the completion flag through stream publication and retirement across four Linux build inputs. An optional fifth file checks when the backend hands back a completed context with outstanding control references. [Operation inputs](refs/protocols.md#supported-go-operations) · [Stream and custody inputs](refs/lifetimes.md#stream-completion-refinement)

Use `koto help` for the CLI and `koto-validate -h` for the distribution validator. Both print to standard output and exit successfully without inspecting sources or starting tools. The validator takes flags only. Pass `-root` to select the source directory.

Koto requires a nonempty path for each file flag you supply. For example, `koto link -calls "$log" network.json` fails before reading the manifest if `$log` is empty. Omit `-calls` to link the room without checking a recording.

Keep reports and proofs separate from the files needed to replay them. For example, use `-routes routes.json -o installation.json` when binding a module. When compiling to `server.go`, reserve `server.go.proof.lean` and `server.go.json` for the proof and receipt.

Before writing artifacts, Koto checks each destination against the input files, including redirected standard input and files named in a manifest. In a manifest, `-` names a file. When you [export an image in place](realization/endpoint-ir.md#export-and-replay), Koto writes only the proof and requires the entire saved image to match the checked bytes.

Koto publishes artifacts by renaming temporary files into place. If a target or companion path points to a named pipe, socket, device or directory, Koto rejects the entire set before replacing any file. You can still pipe source into a command or send its report through a pipe.

When replaying a saved certificate with `lake env lean --run`, choose a new path for any report or target it writes. Replay refuses an existing file or link, which protects inputs named indirectly by a manifest. To [compare a generated target](realization/endpoint-ir.md#project-to-a-host-driven-target), write the replay to a temporary directory and run `cmp` against the original.

Commands write reports to standard output. Errors produce a diagnostic on standard error and exit with status 1. This includes errors writing a report. Files already written remain in place. For example, `relocate -pc` saves its proof before printing the resume address. You can still verify that proof with `-check` if printing fails.

`koto doctor -json` also writes a report on a failed tool check. [Compiler and host contract](compiler.md)

## Formatting

`fmt` emits one statement per line, normalizes whitespace and preserves comment contents and token order. It needs a complete parse. You can format a [finite protocol](realization/ports.md) while a message type is unresolved or a buffer still needs a release. In a [recurring role](realization/roles.md#source-forms), you can format a turn before its sends and receives match the session declaration. Run `check` to validate the types, session order, resource obligations and Lean certificate.

The default writes only standard output. `-w` replaces a regular file after formatting succeeds, preserves its permission bits, and rejects symlinks. `-check` writes nothing and fails when a change is needed. These modes are mutually exclusive; `-w` cannot consume standard input. Syntax errors leave the source unchanged. Formatting changes source bytes, so previously compiled evidence must be regenerated even when meaning is preserved.

## Machine-Readable Results

For endpoint reports, read the top-level `format` before decoding the result. The same endpoint can produce different reports depending on whether you supplied source or a saved graph. For `koto compile`, read the evidence in the `.go.json` file beside the generated Go code. A [pure utility budget](#specialize-a-utility) uses `status` to distinguish its two outcomes.

| Input | `koto check -json` | Go evidence | `koto trace` |
| --- | --- | --- | --- |
| Finite sequence (`F_seq` source) | `koto/check/1` | `koto/F_seq/1` | `koto/execution/1` by default, `koto/execution/2` with [`-edit`](#check-a-continuation) |
| Finite branching (`F_branch` source) | `koto/check/2` | `koto/F_branch/3` | `koto/execution/2` |
| Sequence or branching graph (`koto/ir/1` image) | `koto/check/2` | `koto/ir-go/1` | `koto/execution/2` |
| Finite protocol (source or image) | `koto/protocol/1` | `koto/protocol-go/1` | `koto/protocol-trace/1` |
| Recurring role (source or image) | `koto/check-role/1` | `koto/role-go/1` | `koto/role-trace/1` |

For example, the [exchange](examples/compiler/exchange.koto) has four actions. Export it and check the image to see how the same work appears as five graph instructions. The fifth instruction returns the result.

```sh
out=$(mktemp -d)
koto check -json examples/compiler/exchange.koto
koto ir -o "$out/exchange.kir" examples/compiler/exchange.koto
koto check -json - < "$out/exchange.kir"
```

### Reading a check report

A [service](realization/roles.md#check-a-service) adds `service` to the role report. It names the state, input and reply types, the laws and the number of state/input pairs. `reductions` contains the checked Koto expressions or functions. When comparing implementations, `against` identifies the reference file, its digest and the imported contract. The comparison starts at the same initial state. An in-flight change needs a separate [relocation check](#replace-a-running-program).

`check -json` writes a success record only after the frontend and Lean checks pass. Each check uses a fresh workspace and runs the proof library’s axiom audit. Lake can reuse compiled modules from its local artifact cache. The command saves no artifacts. Each format identifies the input (`source`, `source_sha256`), proof inputs and certificate (`proof`), checked claims and assumptions. For an image, the input digest covers the entire `.kir` file.

Use `required_bindings` to see which operations the endpoint needs. For each key, `go_signatures` gives the function type that [`koto compile`](compiler.md#concrete-host-contract) expects at the call site. For example, the exchange requires `func(bool) (uint64, error)` for `send.bool`. The signature omits the receiver and parameter names. You can read it before choosing a host or writing a binding file.

- `koto/check/1` gives the action count in `actions` and the constant return value in `result`. Read `result.Bool` only when `result.Type` is `Bool`.
- `koto/check/2` gives `fragment: F_branch`, `graph_nodes` including returns, and `result_type` (`Unit` or `Bool`). The result may depend on replies. The `checked` list distinguishes a [minimum instruction count](realization/endpoint-ir.md#instruction-count) for this specialized program from a minimum across all finite endpoints with the same behavior. The conditional poll bound uses the maximum path length and assumes a bound on noncommitting replies. [Branching](realization/branching.md)
- `koto/protocol/1` gives the normalized `interface`, the number of host actions in `actions` and the declared `result_type`. Each binding key appears once in sorted order. For example, the [court](examples/ports/court.koto) sends a move using a buffer, so the host must bind `send.Move.packet`. The final return is local.
- `koto/check-role/1` gives the role name, `reachable_entries`, `graph_nodes` and `retained_resources`. `max_silent_steps` is the greatest number of consecutive internal reductions, including startup. Read `wire_fields` for the message layout and `wire_actions_per_turn` for its bit count. The [Beacon referee](examples/beacon/referee.koto) receives one three-bit event and sends one two-bit reply, so each turn has five wire actions. [Recurring roles](realization/roles.md#checking-a-cycle)

Finite endpoints report outstanding obligations in `residual`. Each entry in `Resources` has a `Kind`, `Name` and declaration-order `ID`. Each entry in `Session` has a `Send` direction and a `Type`. An empty list may encode as `null`. If no messages remain, `HasSession` distinguishes an owned `end` endpoint from a closed or absent session. A finite protocol must close and account for every slot before returning, so its terminal residual is empty.

If `choose` reports a missing view, add a row for that tag. If it reports [incompatible cases](realization/ports.md#when-the-player-knows-too-little), each listed location names an answer the other listed rows allow. Check whether the participant needs another observation to tell those cases apart.

### Reading a trace

For `koto/execution/1` and `koto/execution/2`, read `execution.source_done` to see whether the endpoint returned and `execution.requests_drained` to see whether all admitted requests finished.

For `koto/execution/2`, `execution.position` identifies the next instruction. Add `-proof Prefix.lean` to inspect the [remaining source and its local bindings](realization/specialization.md#recover-a-local-context). Use [`-edit`](#check-a-continuation) to check a change at that instruction.

For [`koto/role-trace/1`](realization/execution.md#recurring-roles), read `execution.next_offer` for the action at the current address. At a release, `blocked_by` identifies the requests that must finish first. Read `source_done` and `live_requests` separately.

For `koto/protocol-trace/1`, read the top-level fields. The presence of `returned` means the endpoint returned, even when the rank is zero. Check `live_requests` separately for outstanding I/O. An empty list or `null` means no requests remain. With [`-updates`](realization/ports.md#derive-a-handoff-table), the same report also includes `updates` and `updates_sha256`.

[`minimum_events`](realization/ports.md#what-can-one-role-finish-on-its-own) counts the fewest further events needed to return and settle all live requests. It is zero when both are done. If the history specifies `max_noncommitting`, `remaining_bound` gives the maximum number of further poll attempts.

Read each rank in the type of its message or result. In the [exit example](realization/ports.md#choose-from-one-observation), rank 1 means `true` on receive and `North` on send. If a committed value disagrees with the program, replay reports the expected and recorded ranks. For Booleans and enumerations it also names the values. A [linked replay](realization/ports.md#check-a-running-game) checks the peer and the complete message, including any payload.

The [trace checker](realization/execution.md#acceptance-and-output) checks only the reported prefix, its loans and any supplied polling budget. The host supplies the events and remains responsible for future I/O.

### Check a continuation

For a finite endpoint, `koto trace -events trace.json -edit body.koto source.koto` checks whether a new body can [reuse the recorded instruction](realization/specialization.md#check-a-source-edit). You can also supply the installed `.kir` image in place of `source.koto`. The command leaves the worker unchanged.

Write only the remaining statements through `return` in `body.koto`. Use the declared resource names and the scalar bindings still available at this point. You can use `let`, `if`, `send`, `recv`, `close`, `release` and `return`. For resource moves, argument joins, control blocks or embedded Go, check the whole source.

A syntax error stops the command. After a successful replay, read **`edit.accepted`** in the `koto/execution/2` report. If it is `false`, use `edit.reason` to identify what changed.

| Reason | What to check |
| --- | --- |
| `invalid` | The body fails the local type check. Check names and types in both arms of every `if`, even if the saved value selects only one arm. |
| `contract` | Compare `edit.original` and `edit.proposed` for a change in return type, remaining session or owned resources. |
| `behavior` | The contract agrees, but the next action or return value can differ. Compare `edit.original` and `edit.proposed` after the events in `edit.events`. An empty list means the difference is already visible. |

The [echo example](examples/branching/README.md#inspect-the-remaining-source) shows how Koto finds the shortest such history. It counts polls and host events, including any terminal completions needed to release a buffer. These events are hypothetical. The host still needs actual completion evidence.

The report identifies the exact proposal bytes by `edit_sha256`. If the history records both `cutover` and `max_noncommitting`, you can also supply `-retry-policy`. Check [both decisions](examples/execution/README.md#check-the-code-and-the-policy-together) at the same checkpoint. Even when `edit.accepted` is true, `retry_policy.fits` can be false because the previous worker already spent the credit.

Add `-proof Prefix.lean` to save the decision. Koto checks that the proof destination is separate from every input, including the proposed body. To [replay the decision](examples/branching/README.md#replay-the-saved-edit), run `lake env lean --run Prefix.lean` with the `.kir` image if used, then the body file, then the retry policy if supplied.

Lean prints the decision by default. To save just the JSON, supply a new file path as the last argument. Replay refuses an existing path, even if it points to the same file through a link. To repeat a comparison, omit the output path or choose another filename.

### Checking the toolchain

`doctor -json` prints one `koto/doctor/1` object on both availability success and failure. `ready` is true only when Go 1.27+ and the pinned Lean and Lake version queries succeed. `checks` reports each result; the report also identifies the binary's Go compiler and embedded proof inputs. Failure still exits with status 1. `-timeout` bounds the combined queries (default `10s`), with up to one additional second for subprocess pipe cleanup per query. See [timeout behavior](#timeouts).

Diagnosis runs the installed Go command with automatic toolchain selection disabled, and checks the exact Lean pin without installing it. A successful diagnosis establishes tool availability. Use [standalone acceptance](validation.md) to check the distribution, proof library, and saved examples. Concrete host behavior, physical I/O, timing, and general cost guarantees need their own evidence.

## Timeouts

Commands that check proofs default to `-timeout 30m` to allow for the first build of the embedded Lean library. To reuse compiled modules, run `export LAKE_ARTIFACT_CACHE=true` before the first check. Once the cache is populated, you can set a shorter deadline for repeat checks, for example `koto check -timeout 2m -json examples/ports/player.koto`. The `doctor` command allows 10 seconds for tool inspection by default.

Go and Lean subprocesses share the command's deadline. After a subprocess exits or the deadline expires, Koto allows one second for captured output pipes to close. If cleanup fails, Koto rejects the check even if it captured the expected output.

Cancellation targets the immediate subprocess. Descendants may continue running. In-process parsing, type checking and filesystem work can also continue past the deadline, so a command may take longer than its `-timeout` value.
