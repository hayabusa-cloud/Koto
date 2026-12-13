# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Benchmarks](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Go coverage reports](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![CLI reference](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**English** | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Koto is a systems language for multiplayer interactions. Each participant has a small program, called an *endpoint*, that describes the messages it exchanges and the resources it owns.

Take a penalty kick. The referee decides whether the shot goes in. Both players should see the same verdict, even if one is still waiting for a reply when you update the game.

Check the referee on its own, then link it with the striker and keeper to see what reaches each player. Koto saves checked programs as portable instruction graphs, its intermediate representation (IR). The same graphs can become a referee for a Go server on the `code.hybscloud.com` runtime and a player for the browser.

[Play a round](#a-two-player-penalty-kick) · [Work with a coding agent](#work-with-a-coding-agent) · [Play a series](#play-a-series-of-kicks)

## Installation

Use Go 1.27 or newer and [elan](https://lean-lang.org/install/). Put Go’s executable directory on `PATH` (`GOBIN`, or `$(go env GOPATH)/bin` by default).

**From source.** To run the examples in this checkout, install the matching Lean toolchain, compiler, and validator from the repository root.

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

**Published CLI.** You can also try Koto without a checkout. Start in an empty directory to keep the tool in its own Go module.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
go install code.hybscloud.com/koto/cmd/koto
koto guide
```

The guide gives the `elan` command for the installed compiler. Run it, then use `koto doctor` to check your setup.

If you check several drafts, `export LAKE_ARTIFACT_CACHE=true` lets Lake reuse the compiled proof library between runs. Lean checks the certificate for each draft.

## A two-player penalty kick

From the repository root, run the [sample round](examples/penalty-kick/round.json). The striker shoots left, the keeper dives right, and both players receive `true` for a goal.

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

To build the same round yourself, start in an empty directory. Save the [referee](examples/penalty-kick/referee.koto) as `referee.koto`. A shot scores if the keeper dives the other way. The referee compares the two directions once and sends the same `goal` to both players.

```text
session ?Bool.?Bool.!Bool.!Bool.end;
recv Bool as shotLeft;
recv Bool as diveLeft;
let goal = shotLeft != diveLeft;
send goal;
send goal;
close;
return goal;
```

Read the first line from the referee’s point of view. Each `?Bool` receives a Boolean, each `!Bool` sends one, and `end` allows the session to close.

### Check one role

You can check the referee before writing either player. The final `-` reads the draft from standard input. Use `-json` for a [machine-readable report](tooling.md#machine-readable-results).

```sh
koto check -timeout 30m -json - < referee.koto
```

The report gives `Bool` for `result_type` and `false` for `residual.HasSession`. The referee returns a verdict with its session closed. The server will supply the three operations listed under `required_bindings` (`recv.bool`, `send.bool`, and `close`).

### Play a goal and a save

Both players send a direction and wait for a verdict. Save this player as `left.koto`. A direction of `true` means left and `false` means right.

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

Export the referee and striker as `.kir` graphs. Keep each graph with its `.proof.lean` file. For the keeper, copy the player and change the direction.

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

Save this lineup as `round.json`. It links the referee and striker graphs with the keeper’s source.

```json
{
  "format": "koto/link/1",
  "roles": [
    {"name": "referee", "source": "referee.kir", "peers": ["striker", null, "striker", null]},
    {"name": "striker", "source": "striker.kir"},
    {"name": "keeper", "source": "right.koto"}
  ]
}
```

The referee receives from the striker first and replies to the striker first. Each player sends and receives once, so Koto fills both `null` slots with the keeper. [How peer inference works](realization/linking.md#which-peers-follow-from-the-declarations) · [Try an ambiguous lineup](examples/penalty-kick/README.md)

Play twice. Change only the keeper’s dive for the second kick.

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

Read the last two entries of `messages` for the verdicts and `participants` for the values the three programs return.

| Lineup | Shot | Dive | Both replies | All three returns |
| --- | --- | --- | --- | --- |
| `round.json` | Left | Right | `true` | `true` |
| `save.json` | Left | Left | `false` | `false` |

The session specifies that the referee sends two Booleans. The two plays test what those Booleans mean. The [scoring test](examples/penalty-kick/round_test.go) covers all four combinations of shot and dive.

## Work with a coding agent

> I shoot left. If the keeper dives left, we should both see a save. If the keeper dives right, we should both see a goal. Check both plays before generating the Go referee and the browser player.

Give the agent the rule, the two expected outcomes, and the output of `koto guide`. The [bundled guide](AGENTS.md) contains the three files above and the commands to check them. In an existing project, keep its instructions and have the agent read both. In a new, empty directory you can save the guide directly.

```sh
koto guide > AGENTS.md
```

Suppose an edit changes the scoring rule to `let goal = true;`. The referee still passes `koto check`, but `save.json` now shows a goal once the agent exports the revised graph. The agent can fix `referee.koto` alone, recheck it, and replay both lineups with the corrected graph. The players stay unchanged.

## Generate server and client code

Once both plays match the rule, check the saved graphs and their proofs against the two sources. Then generate each side from the graph named in the round.

```sh
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
```

In the generated Go package `endpoint`, `KotoOffer` tells the server which operation comes next. The host attempts it and passes the outcome to `KotoNext`. If I/O would block, `committed = 0` keeps the operation pending. A Go server can also bind operations directly to the native stack, as the framed TCP sender does with `urex.Framed.TrySend`. [Host calls](realization/endpoint-ir.md#project-to-a-host-driven-target) · [Go binding](examples/framed/host.go)

In the browser, load `striker.wasm` or import the JavaScript built from `striker.ts`. When the referee’s reply arrives, give it to the player and display the verdict it returns. For a native client, `.cs` emits C# and `.hpp` a C++17 header. [Client targets](examples/penalty-kick/README.md#compile-the-striker-for-a-client)

For a live Go server, add `code.hybscloud.com/urex` to the server module. It runs on Linux 6.18 or newer with `io_uring` enabled. Standard Go works. Atomix Go is optional. [Install the host runtime](AGENTS.md#install-the-host-runtime) · [Go I/O packages](https://code.hybscloud.com/)

Run the remaining examples from the root of a Koto checkout with its matching CLI. [Tooling guide](tooling.md)

## Play a series of kicks

In a series, the [keeper](examples/penalty-kick/series/keeper.koto) starts on the right and changes sides after a goal. The [striker](examples/penalty-kick/series/striker.koto) changes sides after a save.

```text
role Keeper {
  session !Bool.?Bool.repeat;
  start Dive(false);
  state Dive(left: Bool) {
    send left;
    recv Bool as goal;
    become Dive(select(goal, !left, left));
  }
}
```

`repeat` gives each turn the same sequence of messages. `become` carries the next direction into the following turn. Check the formatting, check the keeper’s program, then link the three roles.

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

The keeper needs just four instructions (`graph_nodes`). For each side, it can be about to send its dive or waiting for the verdict. In the link report, `period` shows a goal, a save, another goal, and another save. All three roles return to their starting instructions, so [the schedule can repeat](realization/roles.md#carry-a-decision-into-the-next-turn).

After four kicks the keeper faces right again, but two goals have been scored. A [replacement that tracks goals modulo four](realization/roles.md#move-to-the-state-reached-by-this-match) needs to distinguish that moment from kickoff. For this pair of programs, `koto relocate -history` derives a table the host can follow from kickoff using one extra bit alongside the instruction address.

In [Beacon](examples/beacon/README.md), the referee sends `Award` to the first eligible claimant and remembers the winner until the round expires. If the winner tries again, the reply is `Receipt`. The other player gets `Refused`.

## Change a player during a round

Back in the single-kick game, suppose the striker gets a practice mode. It sends the same shot and receives the same verdict, then always returns `true`. If a kick is underway, when can this version take over and still return what the original striker promised? `koto relocate` checks each instruction in the old program.

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

```text
[null,null,2,3,null,null]
```

Read the table using the old program’s instruction address. From the striker’s program alone, either verdict is possible at address 1. After a goal it can switch at address 2, close, and return `true`. After a save, address 4 contains `null` because the original striker still owes its caller `false`. [Play through the change](examples/penalty-kick/README.md#change-a-player-during-a-round) · [What a resume entry proves](realization/endpoint-ir.md#resume-in-another-layout)

The referee replies to the striker first and the keeper second. If the striker is still waiting when the keeper receives its reply, the host knows the striker’s verdict is queued. Whether it can switch the striker at address 1 also depends on the value in that queue. Run the three WebAssembly participants with Node.js. [Run the queued-verdict example](examples/penalty-kick/README.md#switch-with-a-queued-verdict)

```sh
node examples/penalty-kick/queued-verdict.mjs
```

The last three lines show which striker finished each kick and what it returned.

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

The first two runs play the same goal. Reporting the queued `true` lets the host switch. With the value undisclosed, the striker must still handle either verdict. A reported `false` requires the original striker because the practice version would return `true` for a save.

## Link a multiplayer lobby

The same linking step works for a room of eight players voting on whether to start a game. Six tables combine the votes in pairs, and the referee sends the decision back down the tree. The room description names some peers and leaves the rest for Koto to infer. Run one room and compare its actual messages and returns with the linker’s prediction. [Room description](examples/lobby/inferred.json) · [Referee](examples/lobby/referee/role.koto)

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

One player voted `false`, so every participant returns `false`. Each of the six tables hands its running endpoint to another Go worker.

The same room can use bounded `sess` queues. When a queue is full, the adapter keeps the `kont` suspension produced by `takt.Step` and retries the same send when space opens. The host tracks session progress and ballot release with `tempo`. Before releasing the ballot, it uses `cove` to check that the session is closed and it still holds the ballot. [Bounded session transport](examples/lobby/README.md#bounded-session-transport) · [Ballot lifetime](examples/lobby/wire/port.go)

For a finite room, `koto link -fifo` finds the smallest common queue capacity that lets everyone finish. Use `-placements` for different capacities per route. In the [recurring relay](realization/roles.md#when-everyone-sends-first), three equal queues need two slots each. A 2–1–1 split also works. [Queue placement](realization/linking.md#buffered-delivery)

### When players join and leave

The lobby has a fixed roster. In the [gallery](realization/discovery.md), Pip wants to keep the same guide while Aya and Bo leave and Cy joins. Both the initial and final rosters guarantee Pip a guide from Grove. If Cy joins first, Pip could be paired with Lantern in the meantime.

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto puts Aya’s departure in `handoff.wait_for` and Cy’s arrival in `handoff.hold`. Under this plan, Cy can join as soon as Aya leaves. Bo can leave at any time. [Replay the changes](realization/discovery.md#did-the-host-follow-the-plan) with `-applied` and read `applied.enabled` to see what the host can do next.

## Connect an endpoint to its host

A player can leave while the server still has a send in progress. Even after the peer reads the message, the runtime may still be using the sender’s buffer. How does the host know when it can release that buffer?

### Check a program

This endpoint sends `true`, waits for an acknowledgment, closes its session, and releases its buffer. [Exchange source](examples/compiler/exchange.koto)

```text
resource buffer payload;
session !Bool.?Unit.end;
send true;
recv Unit;
close;
release payload;
return true;
```

Read `!Bool.?Unit.end` from left to right. `!Bool` means send a Boolean, `?Unit` means receive an acknowledgment with no payload, and `end` allows the session to close. The worker still owns `payload` after `close`, so it releases the buffer before returning.

Check the exchange before choosing a host. Koto reports how many actions it checked and what the endpoint still owns on return.

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions; 0 residual resources; session present: false
```

To see what the session declaration checks, copy the file and change `send true;` to `send ();`. Run `koto check` on the copy. It points to the changed line and reports `expected send Bool`. Here `()` is a value of type `Unit`.

### Compile a program

Once the exchange checks locally, give each of its four actions a Go method. The binding names the methods, and the in-memory host implements them. Compile the endpoint, verify the saved Go file against the same source and host, then run it. [Binding](examples/compiler/host.json) · [Go host](examples/compiler/exchange/host.go)

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

The Go test checks the output `true [1 2 3 4]`. The Boolean is the return value. The four numbers are the host’s record of send, receive, close, and release, in order. Alongside the Go file, `koto compile` writes a Lean certificate and a JSON record of the inputs used to check it. [Runnable Go example](examples/compiler/exchange/exchange_test.go) · [Compiler and host contract](compiler.md)

On this in-memory host, the generated `Step` and its handwritten counterpart compile to identical instruction bytes and relocations with the tested Go toolchain. The generated machine completes all four actions with zero heap allocations. [Reproduce the Go comparison](examples/compiler/README.md#reproduce-cost-checks)

### Check an execution trace

The in-memory host answers each operation immediately. On a socket, a receive can take several polls. The echo example comes with its `.koto` source, a portable `.kir` instruction graph, and a recording of the replies the host supplied. Check the graph and replay those replies to see which value the endpoint sends back. [Echo source](examples/branching/echo.koto) · [Portable IR](examples/branching/echo.kir) · [Recorded events](examples/branching/trace.json)

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

The first receive reports `wouldBlock` with a placeholder value of `true`. The next receive succeeds with `false`, so the endpoint echoes and returns `false`. Its buffer stays on loan until the matching request’s terminal completion. In the JSON report, `execution.source_done` tells you whether the endpoint returned and `execution.requests_drained` whether all outstanding I/O requests have finished.

Try changing the last completion’s `"more": false` to `"more": true` in a copy of the trace. Koto rejects `release payload` because the request still holds the buffer. On a live connection, `urex` gives the framed sender a receipt when it accepts the frame. Even after the peer reads the last byte, `Receipt.Return` can report `ErrWouldBlock`. It succeeds only after the send is done and the runtime has released the storage. [Trace format and loan checks](realization/execution.md) · [Framed TCP sender](examples/framed/README.md)

## Read the specification

For finite endpoints, Lean checks that the source and its compiled graph offer the same actions and return the same values given the same replies. For [recurring roles](realization/roles.md#checking-a-cycle), it checks agreement through any finite sequence of polls. The host drives I/O, schedules the participants, and keeps track of outstanding loans. [Language overview](KOTO.md) · [Kernel](kernel.md) · [Notation](notation.md) · [Proofs and assumptions](correspondence.md)

A host can resume a revised endpoint at a checked position while keeping outstanding I/O with its original owner. For a fixed event sequence on each execution lane, Koto can also derive how far each lane must advance before a shared buffer may be released. [Handoff and I/O custody](realization/execution.md#worker-retries-at-a-surviving-custodian) · [Release order](realization/retirement.md) · [Receipt checks](realization/causality.md)

For a terminating utility, Koto can also emit direct calls to host functions. [Portable targets](realization/endpoint-ir.md) · [Utility example](examples/pure.md#native-calls)

Run `koto-validate` from the source tree to replay the standalone checks. The architecture and metatheory describe the wider language and its proof obligations. Polling bounds depend on the host’s retry budget, and physical deadlines require their own evidence. [Validation](validation.md) · [Polling bounds](realization/progress.md) · [Architecture](architecture.md) · [Proof obligations](metatheory/properties.md) · [Repository index](INDEX.md)

## License

[MIT](LICENSE). © 2026 Robin He and [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
