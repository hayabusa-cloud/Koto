# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-5B5B8A.svg)](lean-toolchain)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**English** | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

A creator on a user-generated content platform asks an AI coding agent to add a penalty kick to a shared world. A shot scores when the keeper dives the other way. To play that one-line rule online, two clients must each send a choice to a referee and receive the same verdict.

Koto is a systems language for writing multiplayer rules one participant at a time. Each participant’s program, called an *endpoint*, declares which messages it exchanges, in what order, and which resources it owns. An agent can change the referee and check it locally. Linking the three roles lets the creator inspect the whole round before choosing a transport. Koto infers who sends each message to whom and names the candidates when a peer is ambiguous.

Koto compiles each endpoint to a checked intermediate representation (IR). A Go server can bind the generated endpoint to Koto’s native `code.hybscloud.com` I/O stack. From the same IR, Koto generates C# source or C++17 headers for game clients, and TypeScript or WebAssembly for browsers.

## A two-player penalty kick

Which way did the striker shoot, and which way did the keeper dive? The referee receives both choices, computes `goal` once, and sends that value to each player. [Referee source](examples/penalty-kick/referee.koto)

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

The first line is the referee’s local contract. Each `?Bool` means receive a Boolean and each `!Bool` means send one. From the source tree, check the referee, then link it with the striker and keeper. [Installation](#installation) · [Round definition](examples/penalty-kick/round.json)

```sh
koto check examples/penalty-kick/referee.koto
koto link examples/penalty-kick/round.json
```

The linker reports four messages for a shot to the left and a dive to the right.

| Message | Value | On the field |
| --- | --- | --- |
| striker → referee | `true` | Shot left |
| keeper → referee | `false` | Dived right |
| referee → striker | `true` | Goal |
| referee → keeper | `true` | Goal |

The round lists the referee’s peers as `["striker", null, "striker", null]`. The referee reads the striker’s choice first and replies to the striker first. Clear the first entry and either player could send first. Koto names both candidates. [Try a save and an ambiguous round](examples/penalty-kick/README.md)

The table shows one legal playthrough. To fill the blanks, Koto pairs sends with receives of the same type at a different participant, using each send and receive once. Lean verifies that every such pairing consistent with the two named connections puts the keeper in both blanks. [How Koto infers peers](realization/linking.md#which-peers-follow-from-the-declarations)

A referee with `let goal = true;` also passes its session check and produces the four messages above. A dive to the left exposes the scoring error. The keeper saves the shot, so both replies and all three return values should be `false`. Run the scoring test for all four combinations of shot and dive. [Scoring test](examples/penalty-kick/round_test.go)

```sh
GOWORK=off go test -count=1 -v ./examples/penalty-kick
```

## Installation

Use Go 1.27 or newer and elan. Add the directory where `go install` puts executables to `PATH` (`GOBIN`, or `$(go env GOPATH)/bin` by default). From a Koto checkout, install the pinned Lean toolchain and both commands at the repository root. [Install elan](https://lean-lang.org/install/)

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
```

For a published module, install both commands with Go. Then follow the bundled guide to install the matching Lean toolchain.

```sh
go install code.hybscloud.com/koto/cmd/koto@latest code.hybscloud.com/koto/cmd/koto-validate@latest
koto guide
```

### Build the referee from one file

Save the referee shown above as `referee.koto` in an empty directory. The installed CLI includes its proof sources, so you can check the referee and build it there.

```sh
koto doctor
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -check -o referee.kir referee.koto
koto target -o referee.go referee.kir
go build referee.go
```

`ir -check` verifies the portable graph `referee.kir` and its proof `referee.kir.proof.lean` against the source. Change the scoring rule and it rejects the old graph. The generated Go package tells its host which action comes next, and the host supplies the reply. [Portable IR and host calls](realization/endpoint-ir.md)

To play the round in this directory, add the two player files and `round.json` shown in `koto guide`. Run `koto link round.json` to see the messages and each participant’s result. [Link a round](AGENTS.md#link-a-round)

When your Go server needs live TCP, the guide shows how to add `code.hybscloud.com/urex` to its module. Run the remaining examples and `koto-validate` from the matching Koto source tree. [Framed TCP sender](examples/framed/README.md) · [Runtime packages](https://code.hybscloud.com/) · [Tooling guide](tooling.md)

## Check a program

Suppose a worker sends `true`, waits for an acknowledgment, then releases a buffer. Here is the complete [exchange program](examples/compiler/exchange.koto).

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

## Compile a program

For a Go backend, `koto compile` binds each operation to a concrete host method. The example’s [binding](examples/compiler/host.json) maps the four actions to its [in-memory host](examples/compiler/exchange/host.go). Compile the exchange, verify the saved Go file against that source and host, then run the example.

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

The Go example checks `true [1 2 3 4]`. `true` is the returned value. The four numbers record send, receive, close, and release in that order. `compile` also writes a Lean certificate and a JSON record of its inputs. [Runnable Go example](examples/compiler/exchange/exchange_test.go) · [Compiler and host contract](compiler.md)

For a browser client, compile the striker to a WebAssembly module. The client sends the shot and passes the referee’s reply back to the generated endpoint. [Build the striker for your client](examples/penalty-kick/README.md#compile-the-striker-for-a-client)

```sh
koto target -o /tmp/striker.wasm examples/penalty-kick/left.koto
```

## Check an execution trace

The in-memory exchange completes each action immediately. The [echo endpoint](examples/branching/echo.koto) shows what happens when a receive has to wait. Its `.koto` file is the source. Its [`.kir` file](examples/branching/echo.kir) is a portable graph that Koto can check independently. Replay the [recorded host events](examples/branching/trace.json) against the graph.

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

The first receive reports `wouldBlock` with a placeholder value of `true`. The next receive succeeds with `false`, so the endpoint echoes and returns `false`. Its buffer stays on loan until the matching request’s terminal completion. In the JSON report, `source_done` tells you whether the endpoint returned and `requests_drained` whether all outstanding I/O requests have finished.

Try changing the last completion’s `"more": false` to `"more": true` in a copy of the trace. Koto now rejects `release payload` because the request still holds the buffer. The same distinction matters on a real `urex` socket. The peer can receive the last byte while the sender still has to keep its buffer. [Trace format and loan checks](realization/execution.md) · [Framed TCP sender](examples/framed/README.md)

## Link a multiplayer lobby

Eight players vote on whether to start. Six tables combine the votes in pairs, and the [referee](examples/lobby/referee/role.koto) sends the final decision back down the tree. `koto link` infers the peers left unspecified in the [room description](examples/lobby/inferred.json). Run one room and compare its messages and return values with that prediction.

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

One player voted `false`, so every participant returns `false`. Each of the six tables hands its running endpoint to another Go worker. The same room can run over bounded `sess` queues, with `kont` and `takt` handling suspended work and `cove` and `tempo` checking session and ballot state. [Transports and worker handoff](examples/lobby/README.md)

For bounded queues, `koto link -fifo` finds the smallest common capacity that lets a finite room finish. Use `-placements` to find minimal allocations when the queues can have different capacities. [Queue placement](realization/linking.md#buffered-delivery)

## Change a player during a round

A worker handoff continues the same program. Now give the striker a practice version that always returns `true` to its caller. It still sends the same shot and receives the referee’s verdict. When can a player already on the field switch versions and still return the promised result? `koto relocate` checks the two programs together.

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

The referee replies to the striker first. If the keeper has received a goal and the striker is still waiting, that goal must already be in the striker’s queue. Koto can approve the switch at address 1, and the new striker still receives the reply. [Run the queued-verdict example](examples/penalty-kick/README.md#switch-with-a-queued-verdict)

## Read the specification

The compiler checks finite sequences and branches on received values. Lean checks that the encoded source and the lowered machine agree on the actions and returned values for the same replies. The host supplies the actual I/O events and identifies the resources on loan. [Language overview](KOTO.md) · [Kernel](kernel.md) · [Notation](notation.md) · [Proofs and assumptions](correspondence.md)

`koto target` also accepts a checked graph with a chosen instruction layout. For a terminating utility, it can emit direct calls to host functions. [Portable targets](realization/endpoint-ir.md) · [Utility example](examples/pure.md#native-calls)

At a checked position, an endpoint can resume in a revised program that preserves its remaining actions, return value, and resource obligations. The host keeps any I/O already in flight. Given a fixed sequence of events on each execution lane, Koto can also derive how far each lane must advance before a shared buffer may be released. [Live replacement](realization/endpoint-ir.md#resume-in-another-layout) · [Release order](realization/retirement.md) · [Receipt checks](realization/causality.md)

The [architecture](architecture.md) describes the wider systems contracts and their [proof obligations](metatheory/properties.md). Polling bounds depend on the host’s retry budget. Physical deadlines and cost require separate evidence. Run `koto-validate` from the source tree to replay standalone acceptance. [Polling bounds](realization/progress.md) · [Direct Go cost comparison](examples/compiler/README.md#reproduce-cost-checks) · [Validation](validation.md) · [Repository index](INDEX.md)

## License

[MIT](LICENSE). © 2026 Robin He at [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
