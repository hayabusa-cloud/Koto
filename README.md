# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-5B5B8A.svg)](lean-toolchain)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**English** | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Koto is a systems language for coding agents building multiplayer games and shared worlds. An agent can write and check one participant using the messages it exchanges and the resources it owns. Koto can then link the participants and compile each endpoint to Go for a host built on the `code.hybscloud.com` I/O stack.

## A two-player penalty kick

The striker chooses where to shoot. The keeper chooses where to dive. The [referee](examples/penalty-kick/referee.koto) receives both choices and awards a goal when they differ.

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

In the session declaration, `?Bool` means receive a Boolean and `!Bool` means send one. In this [round](examples/penalty-kick/round.json), the striker shoots left (`true`) and the keeper dives right (`false`). The referee sends `true` to both players.

```sh
koto link examples/penalty-kick/round.json
```

After installation, try the [same round with a different dive](examples/penalty-kick/README.md) to see a save.

## Installation

Install Go 1.27 or newer and [elan](https://lean-lang.org/install/). From the repository root, install the Lean version in [lean-toolchain](lean-toolchain) and build both commands. For `koto doctor` to be on `PATH`, include the directory where Go installs binaries (`GOBIN`, or `$(go env GOPATH)/bin` by default).

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto guide
koto doctor
```

To install a published version, set `version` to its tag. Use the full source archive for that tag to run the validator and multiplayer examples.

```sh
go install "code.hybscloud.com/koto/cmd/koto@$version" "code.hybscloud.com/koto/cmd/koto-validate@$version"
```

The host in the compilation example runs in memory and uses the Go standard library. For network I/O, add the packages your host uses to its Go module, for example `go get code.hybscloud.com/iox` for nonblocking outcomes. Generated Go needs only the dependencies of the chosen host. [Runtime package catalog](https://code.hybscloud.com/) · [Tooling guide](tooling.md)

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

To run the checked program, give each operation a Go implementation. The example’s [binding](examples/compiler/host.json) maps the four actions to methods on its [in-memory host](examples/compiler/exchange/host.go). Compile the exchange, verify the saved Go file against that source and host, then run the example.

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

The Go example checks `true [1 2 3 4]`. `true` is the returned value. The four numbers record send, receive, close, and release in that order. `compile` also writes a Lean certificate and a JSON record of its inputs. [Runnable Go example](examples/compiler/exchange/exchange_test.go) · [Compiler and host contract](compiler.md)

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

`koto target` projects a checked image to Go, C++17, C#, TypeScript, or WebAssembly for a host-owned event loop. It can also compile a terminating utility to direct calls to host callbacks. [Portable targets](realization/endpoint-ir.md) · [Utility example](examples/pure.md#native-calls)

At a checked position, an endpoint can resume in a revised program that preserves its remaining actions, return value, and resource obligations. The host keeps any I/O already in flight. Given a fixed sequence of events on each execution lane, Koto can also derive how far each lane must advance before a shared buffer may be released. [Live replacement](realization/endpoint-ir.md#resume-in-another-layout) · [Release order](realization/retirement.md) · [Receipt checks](realization/causality.md)

The [architecture](architecture.md) describes the wider systems contracts and their [proof obligations](metatheory/properties.md). Polling bounds depend on the host’s retry budget. Physical deadlines and cost require separate evidence. Run `koto-validate` from the source tree to replay standalone acceptance. [Polling bounds](realization/progress.md) · [Direct Go cost comparison](examples/compiler/README.md#reproduce-cost-checks) · [Validation](validation.md) · [Repository index](INDEX.md)

## License

[MIT](LICENSE). © 2026 Robin He at [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
