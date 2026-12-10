# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-5B5B8A.svg)](lean-toolchain)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**English** | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Koto is a systems language for user-created worlds and multiplayer games. A coding agent describes the messages each participant exchanges and the resources it owns. Koto checks whether the participants can finish a round together and compiles each local program for its host.

Koto’s native server runtime is the `code.hybscloud.com` stack. The compiler generates Go for that backend, C# source or C++17 headers for game clients, and TypeScript or WebAssembly for browsers.

## A two-player penalty kick

The referee waits for the striker and the keeper to choose a side. It awards a goal if their choices differ and sends the verdict to both players. [Referee source](examples/penalty-kick/referee.koto)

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

Read the session from left to right. Each `?Bool` receives a choice and each `!Bool` sends the verdict. The round names the referee’s peers. Koto infers who each player talks to and checks all four messages. [Round definition](examples/penalty-kick/round.json)

```sh
koto link examples/penalty-kick/round.json
```

In the supplied round, the striker shoots left (`true`) and the keeper dives right (`false`). Both players receive `true`. Change the keeper’s dive to the left to see a save. [Try both outcomes](examples/penalty-kick/README.md)

## Installation

Install Go 1.27 or newer and elan. Put Go’s binary directory on `PATH` (`GOBIN`, or `$(go env GOPATH)/bin` by default). From the source tree, install the pinned Lean toolchain and both Koto commands. [Install elan](https://lean-lang.org/install/)

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto guide
koto doctor
```

To install the tools from a published module, let Go select the latest version. Run the examples and the validator from the matching source tree.

```sh
go install code.hybscloud.com/koto/cmd/koto@latest code.hybscloud.com/koto/cmd/koto-validate@latest
```

Follow `koto guide` to install `code.hybscloud.com/urex` in your Go server’s module. The framed TCP sender uses it for network I/O. The exchange below runs in memory so you can try the protocol without opening a socket. [Framed sender](examples/framed/README.md) · [Runtime packages](https://code.hybscloud.com/) · [Tooling guide](tooling.md)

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

## Read the specification

The compiler checks finite sequences and branches on received values. Lean checks that the encoded source and the lowered machine agree on the actions and returned values for the same replies. The host supplies the actual I/O events and identifies the resources on loan. [Language overview](KOTO.md) · [Kernel](kernel.md) · [Notation](notation.md) · [Proofs and assumptions](correspondence.md)

`koto target` also accepts a checked graph with a chosen instruction layout. For a terminating utility, it can emit direct calls to host functions. [Portable targets](realization/endpoint-ir.md) · [Utility example](examples/pure.md#native-calls)

At a checked position, an endpoint can resume in a revised program that preserves its remaining actions, return value, and resource obligations. The host keeps any I/O already in flight. Given a fixed sequence of events on each execution lane, Koto can also derive how far each lane must advance before a shared buffer may be released. [Live replacement](realization/endpoint-ir.md#resume-in-another-layout) · [Release order](realization/retirement.md) · [Receipt checks](realization/causality.md)

The [architecture](architecture.md) describes the wider systems contracts and their [proof obligations](metatheory/properties.md). Polling bounds depend on the host’s retry budget. Physical deadlines and cost require separate evidence. Run `koto-validate` from the source tree to replay standalone acceptance. [Polling bounds](realization/progress.md) · [Direct Go cost comparison](examples/compiler/README.md#reproduce-cost-checks) · [Validation](validation.md) · [Repository index](INDEX.md)

## License

[MIT](LICENSE). © 2026 Robin He at [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
